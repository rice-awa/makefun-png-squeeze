// Pure-JavaScript, dependency-free, deterministic zlib (deflate) encoder.
// Strategy: zopfli-style iterative optimal LZ77 parsing over a bounded
// match set, dynamic Huffman blocks with length-limited codes, and entropy-based
// block splitting. No randomness, no clock: same input -> same bytes.
'use strict';

// ---------------------------------------------------------------------------
// RFC 1951 tables
// ---------------------------------------------------------------------------

const LEN_BASE = Uint16Array.from([3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258]);
const LEN_EXTRA = Uint8Array.from([0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]);
const DIST_BASE = Uint16Array.from([1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]);
const DIST_EXTRA = Uint8Array.from([0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]);

const CODE_LEN_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
const CL_EXTRA = new Uint8Array(19);
CL_EXTRA[16] = 2; CL_EXTRA[17] = 3; CL_EXTRA[18] = 7;

// length -> (code index, extra bits, extra value); index 0..28 maps to symbol 257..285
const lenSym = new Uint8Array(259);
const lenExtraBits = new Uint8Array(259);
const lenExtraVal = new Uint16Array(259);
for (let c = 0; c < 29; c++) {
  const base = LEN_BASE[c], eb = LEN_EXTRA[c];
  const hi = c === 28 ? 258 : base + ((1 << eb) - 1);
  for (let l = base; l <= hi && l <= 258; l++) {
    lenSym[l] = c; lenExtraBits[l] = eb; lenExtraVal[l] = l - base;
  }
}

// distance -> (code index, extra bits, extra value); index 0..29
const distSym = new Uint8Array(32769);
const distExtraBits = new Uint8Array(32769);
const distExtraVal = new Uint16Array(32769);
for (let c = 0; c < 30; c++) {
  const base = DIST_BASE[c], eb = DIST_EXTRA[c];
  const hi = c === 29 ? 32768 : base + ((1 << eb) - 1);
  for (let d = base; d <= hi && d <= 32768; d++) {
    distSym[d] = c; distExtraBits[d] = eb; distExtraVal[d] = d - base;
  }
}

// Fixed Huffman trees (RFC 1951 3.2.6)
const FIXED_LL_LENS = new Uint8Array(288);
for (let s = 0; s < 288; s++) {
  FIXED_LL_LENS[s] = s < 144 ? 8 : s < 256 ? 9 : s < 280 ? 7 : 8;
}
const FIXED_D_LENS = new Uint8Array(32).fill(5);
const FIXED_LL_CODES = canonicalCodes(FIXED_LL_LENS, 288);
const FIXED_D_CODES = canonicalCodes(FIXED_D_LENS, 32);

// ---------------------------------------------------------------------------
// Tunables (deterministic constants; no clock, no randomness)
// ---------------------------------------------------------------------------

const DEFAULT_CONFIG = {
  iterations: 5,          // optimal-parse iterations after the greedy pass
  maxChain: 48,           // hash-chain probes per position
  niceLen: 192,           // stop probing a chain once a match this long is found
  seed: false,            // approximate seeding (off: preserves exact checkpoints)
  lengthMode: 'fast',     // 'fast' candidate lengths, or 'full' exhaustive
};
const K = 4;                 // sublen "checkpoints" cached per position
const LAZY_LIMIT = 258;      // greedy lazy step threshold
const MAX_MATCH = 258;
const MIN_MATCH = 3;
const WINDOW = 32768;
const HASH_BITS = 16;
const HASH_SIZE = 1 << HASH_BITS;
const HASH_MASK = HASH_SIZE - 1;
const BLOCK_SPLIT_MIN_TOKENS = 4096;
const SPLIT_CANDIDATES = 96;  // roughly how many candidate split points to consider
const BLOCK_PENALTY_BITS = 420;

// Code-range endpoints for lengths > 32; the fast parse relaxes only these,
// plus per-position distance-checkpoint lengths and the full match length.
const BIG_LENS = Uint16Array.from([
  33, 34, 35, 42, 43, 50, 51, 58, 59, 66, 67, 82, 83, 98, 99, 114, 115,
  130, 131, 162, 163, 194, 195, 226, 227, 257, 258,
]);

// ---------------------------------------------------------------------------
// Huffman construction
// ---------------------------------------------------------------------------

// Reverse the low `n` bits of v (deflate writes Huffman codes MSB-first; our
// bit writer is LSB-first).
function reverseBits(v, n) {
  let r = 0;
  for (let i = 0; i < n; i++) { r = (r << 1) | (v & 1); v >>>= 1; }
  return r;
}

// Build canonical Huffman codes for symbol lengths `lens` (already assigned).
// Returns Uint16Array of bit-reversed codes; unused symbols get 0.
function canonicalCodes(lens, n) {
  const blCount = new Uint16Array(16);
  for (let s = 0; s < n; s++) { const l = lens[s]; if (l) blCount[l]++; }
  const nextCode = new Uint16Array(16);
  let code = 0;
  for (let b = 1; b < 16; b++) { code = (code + blCount[b - 1]) << 1; nextCode[b] = code; }
  const codes = new Uint16Array(n);
  for (let s = 0; s < n; s++) {
    const l = lens[s];
    if (l) codes[s] = reverseBits(nextCode[l]++, l);
  }
  return codes;
}

// Length-limited Huffman code lengths for `freq` over `n` symbols.
// Port of zlib's gen_bitlen overflow repair, with canonical (frequency-sorted)
// length assignment. Always produces a complete code with at least two codes.
function huffmanLengths(freq, n, maxBits) {
  const lens = new Uint8Array(n);
  const used = [];
  for (let s = 0; s < n; s++) if (freq[s] > 0) used.push(s);
  if (used.length === 0) {
    // no symbols at all: two dummy codes so the tree is complete and decodable
    lens[0] = 1; lens[1] = 1;
    return lens;
  }
  if (used.length === 1) {
    lens[used[0]] = 1;
    lens[used[0] === 0 ? 1 : 0] = 1;
    return lens;
  }
  const m = used.length;
  // ascending frequency, ties by symbol (deterministic)
  used.sort((a, b) => (freq[a] - freq[b]) || (a - b));

  // two-queue Huffman
  const total = 2 * m - 1;
  const nf = new Float64Array(total);
  const nl = new Int32Array(total);
  const nr = new Int32Array(total);
  for (let k = 0; k < m; k++) nf[k] = freq[used[k]];
  let h1 = 0, h2 = m, t2 = m;
  function pick() {
    if (h1 < m && (h2 >= t2 || nf[h1] <= nf[h2])) return h1++;
    return h2++;
  }
  for (let k = m; k < total; k++) {
    const a = pick(), b = pick();
    nf[k] = nf[a] + nf[b];
    nl[k] = a; nr[k] = b;
    t2 = k + 1;
  }
  const root = total - 1;

  // depths (internal node indices are >= m; leaves are 0..m-1)
  const depth = new Uint16Array(total);
  const stack = new Int32Array(total);
  let sp = 0;
  stack[sp++] = root; depth[root] = 0;
  while (sp > 0) {
    const x = stack[--sp];
    if (x >= m) {
      const d = depth[x] + 1;
      const a = nl[x], b = nr[x];
      depth[a] = d; depth[b] = d;
      stack[sp++] = a; stack[sp++] = b;
    }
  }

  const blCount = new Uint16Array(maxBits + 1);
  let units = 0;
  for (let k = 0; k < m; k++) {
    const d = Math.min(depth[k], maxBits);
    blCount[d]++;
    units += 1 << (maxBits - d);
  }
  // Split a shallower leaf and remove one deepest leaf: one Kraft unit less.
  for (let excess = units - (1 << maxBits); excess > 0; excess--) {
    let b = maxBits - 1;
    while (blCount[b] === 0) b--;
    blCount[b]--;
    blCount[b + 1] += 2;
    blCount[maxBits]--;
  }
  // assign longest codes to least frequent symbols
  let si = 0;
  for (let b = maxBits; b >= 1; b--) {
    let c = blCount[b];
    while (c > 0) { lens[used[si++]] = b; c--; }
  }
  return lens;
}

// ---------------------------------------------------------------------------
// Bit writer (LSB-first)
// ---------------------------------------------------------------------------

class BitWriter {
  constructor(cap) {
    this.b = new Uint8Array(cap);
    this.p = 0;
    this.bb = 0;
    this.bc = 0;
  }
  write(v, n) {
    let bb = this.bb | (v << this.bc);
    let bc = this.bc + n;
    while (bc >= 8) {
      this.b[this.p++] = bb & 255;
      bb >>>= 8;
      bc -= 8;
    }
    this.bb = bb;
    this.bc = bc;
  }
  flush() {
    if (this.bc > 0) {
      this.b[this.p++] = this.bb & 255;
      this.bb = 0;
      this.bc = 0;
    }
  }
  bytes() {
    this.flush();
    return this.b.subarray(0, this.p);
  }
}

// ---------------------------------------------------------------------------
// LZ77 match finder: single pass, hash chains, cached checkpoint distances
// ---------------------------------------------------------------------------

function findAllMatches(raw, n, cfg) {
  const maxChain = cfg.maxChain;
  const niceLen = cfg.niceLen;
  const useSeed = cfg.seed;
  const prev = new Int32Array(n).fill(-1);
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const mlen = new Uint16Array(n);
  const mcnt = new Uint8Array(n);
  const cacheLen = new Uint16Array(n * K);
  const cacheDist = new Uint16Array(n * K);
  const lim = n - 2;
  for (let i = 0; i < lim; i++) {
    const a = raw[i], b = raw[i + 1], c = raw[i + 2];
    const h = (Math.imul((a << 16) | (b << 8) | c, 2654435761) >>> 16) & HASH_MASK;
    let cur = head[h];
    head[h] = i;
    prev[i] = cur;

    const maxL = n - i < MAX_MATCH ? n - i : MAX_MATCH;
    const base = i * K;
    let best = 0;
    let cnt = 0;

    // Previous position's best match, used either to seed (approximate) or
    // just to skip re-comparing a known prefix (exact).
    let pLen = 0, pDist = -1;
    if (i > 0) {
      const pml = mlen[i - 1];
      if (pml >= MIN_MATCH && mcnt[i - 1] > 0) {
        pLen = pml;
        pDist = cacheDist[(i - 1) * K + mcnt[i - 1] - 1];
      }
    }

    if (useSeed && pLen > MIN_MATCH && pDist <= i) {
      const sl = pLen - 1 < maxL ? pLen - 1 : maxL;
      if (sl >= MIN_MATCH) {
        best = sl;
        cacheLen[base] = sl;
        cacheDist[base] = pDist;
        cnt = 1;
      }
    }

    let chain = 0;
    if (best < maxL) {
      const seedDist = best >= MIN_MATCH ? cacheDist[base] : -1;
      const seedLen = best;
      while (cur >= 0 && chain < maxChain) {
        const d = i - cur;
        if (d > WINDOW) break;
        if (best < maxL && raw[cur + best] === raw[i + best]) {
          // For the seeded distance only seedLen bytes are known to match; for
          // the previous position's distance, pLen-1 bytes are known to match;
          // for other distances nothing is known yet.
          let l;
          if (d === seedDist) l = seedLen;
          else if (d === pDist) l = pLen - 1 < maxL ? pLen - 1 : maxL;
          else l = 0;
          while (l < maxL && raw[cur + l] === raw[i + l]) l++;
          if (l > best) {
            if (l >= MIN_MATCH) {
              if (cnt < K) {
                cacheLen[base + cnt] = l;
                cacheDist[base + cnt] = d;
                cnt++;
              } else {
                cacheLen[base + K - 1] = l;
                cacheDist[base + K - 1] = d;
              }
            }
            best = l;
            if (l >= niceLen || l >= maxL) break;
          }
        }
        cur = prev[cur];
        chain++;
      }
    }
    mlen[i] = best;
    mcnt[i] = cnt;
  }
  return { mlen, mcnt, cacheLen, cacheDist, prev };
}

// ---------------------------------------------------------------------------
// Token buffers
// ---------------------------------------------------------------------------

function tokenBuf(n) {
  return {
    len: new Uint16Array(n),
    dist: new Uint16Array(n),
    lit: new Uint8Array(n),
    start: 0,
    count: 0,
  };
}

function copyTokens(dst, src) {
  const c = src.count;
  dst.len.set(src.len.subarray(src.start, src.start + c), 0);
  dst.dist.set(src.dist.subarray(src.start, src.start + c), 0);
  dst.lit.set(src.lit.subarray(src.start, src.start + c), 0);
  dst.start = 0;
  dst.count = c;
}

// ---------------------------------------------------------------------------
// Greedy lazy parse (initial statistics only)
// ---------------------------------------------------------------------------

function greedyParse(raw, n, mlen, mcnt, cacheLen, cacheDist) {
  const out = tokenBuf(n);
  let i = 0;
  let t = 0;
  const len = out.len, dist = out.dist, lit = out.lit;
  while (i < n) {
    const L = mlen[i];
    if (L >= MIN_MATCH) {
      const base = i * K;
      const d = cacheDist[base + mcnt[i] - 1];
      if (L < LAZY_LIMIT && i + 1 < n) {
        const L2 = mlen[i + 1];
        if (L2 > L) {
          lit[t] = raw[i]; len[t] = 0; dist[t] = 0; t++;
          i++;
          continue;
        }
      }
      len[t] = L; dist[t] = d; lit[t] = 0; t++;
      i += L;
    } else {
      lit[t] = raw[i]; len[t] = 0; dist[t] = 0; t++;
      i++;
    }
  }
  out.start = 0;
  out.count = t;
  return out;
}

// ---------------------------------------------------------------------------
// Statistics, costs, entropy
// ---------------------------------------------------------------------------

function computeStats(set, n) {
  const freqLL = new Uint32Array(286);
  const freqD = new Uint32Array(30);
  const len = set.len, dist = set.dist, lit = set.lit;
  const start = set.start, end = start + set.count;
  let extraBits = 0;
  for (let k = start; k < end; k++) {
    const l = len[k];
    if (l === 0) {
      freqLL[lit[k]]++;
    } else {
      freqLL[257 + lenSym[l]]++;
      const d = dist[k];
      freqD[distSym[d]]++;
      extraBits += lenExtraBits[l] + distExtraBits[d];
    }
  }
  freqLL[256]++; // end-of-block
  return { freqLL, freqD, extraBits };
}

function buildCosts(freqLL, freqD, scale = 0) {
  const CostArray = scale ? Uint16Array : Float64Array;
  const litCost = new CostArray(256);
  const lenCost = new CostArray(259);
  const distCost = new CostArray(32769);
  let totalLL = 0;
  for (let s = 0; s < 286; s++) totalLL += freqLL[s];
  if (totalLL === 0) totalLL = 1;
  const logTLL = Math.log2(totalLL);
  const llc = new Float64Array(286);
  for (let s = 0; s < 286; s++) {
    const f = freqLL[s];
    llc[s] = logTLL + (f > 0 ? -Math.log2(f) : 8);
  }
  for (let b = 0; b < 256; b++) litCost[b] = scale ? Math.round(llc[b] * scale) : llc[b];
  for (let l = MIN_MATCH; l <= MAX_MATCH; l++) {
    const bits = llc[257 + lenSym[l]] + lenExtraBits[l];
    lenCost[l] = scale ? Math.round(bits * scale) : bits;
  }
  let totalD = 0;
  for (let s = 0; s < 30; s++) totalD += freqD[s];
  const logTD = totalD > 0 ? Math.log2(totalD) : 0;
  const dc = new Float64Array(30);
  for (let s = 0; s < 30; s++) {
    const f = freqD[s];
    dc[s] = logTD + (f > 0 ? -Math.log2(f) : 8);
  }
  for (let s = 0; s < 30; s++) {
    const lo = DIST_BASE[s], hi = s === 29 ? WINDOW + 1 : DIST_BASE[s + 1];
    const bits = dc[s] + DIST_EXTRA[s];
    distCost.fill(scale ? Math.round(bits * scale) : bits, lo, hi);
  }
  return { litCost, lenCost, distCost };
}

// ---------------------------------------------------------------------------
// Optimal parse: shortest path over positions with the current cost model
// ---------------------------------------------------------------------------

function optimalParse(raw, n, mlen, mcnt, cacheLen, cacheDist, costs, dp, cfg) {
  const { litCost, lenCost, distCost } = costs;
  const cost = dp.cost, pos = dp.pos, plen = dp.plen, pdist = dp.pdist;
  const fast = cfg.lengthMode === 'fast';
  cost.fill(Infinity, 0, n + 1);
  cost[0] = 0;
  for (let i = 0; i < n; i++) {
    const c = cost[i];
    const lit = raw[i];
    let nc = c + litCost[lit];
    if (nc < cost[i + 1]) {
      cost[i + 1] = nc;
      pos[i + 1] = i;
      plen[i + 1] = 0;
    }
    const L = mlen[i];
    if (L < MIN_MATCH) continue;
    const base = i * K;
    const cnt = mcnt[i];
    if (!fast) {
      if (cnt === 1) {
        const d = cacheDist[base];
        const dcst = distCost[d];
        for (let l = MIN_MATCH; l <= L; l++) {
          const j = i + l;
          const v = c + lenCost[l] + dcst;
          if (v < cost[j]) {
            cost[j] = v;
            pos[j] = i; plen[j] = l; pdist[j] = d;
          }
        }
      } else {
        let slot = 0;
        let slotEnd = cacheLen[base];
        let d = cacheDist[base];
        for (let l = MIN_MATCH; l <= L; l++) {
          if (l > slotEnd) {
            while (slot < cnt - 1 && l > cacheLen[base + slot]) slot++;
            slotEnd = cacheLen[base + slot];
            d = cacheDist[base + slot];
          }
          const j = i + l;
          const v = c + lenCost[l] + distCost[d];
          if (v < cost[j]) {
            cost[j] = v;
            pos[j] = i; plen[j] = l; pdist[j] = d;
          }
        }
      }
    } else {
      // fast mode: every length <= 32, then code-range boundaries, distance
      // checkpoints and the full match length
      const small = L < 33 ? L : 32;
      let slot = 0;
      let slotEnd = cacheLen[base];
      let d = cacheDist[base];
      for (let l = MIN_MATCH; l <= small; l++) {
        if (l > slotEnd) {
          while (slot < cnt - 1 && l > cacheLen[base + slot]) slot++;
          slotEnd = cacheLen[base + slot];
          d = cacheDist[base + slot];
        }
        const j = i + l;
        const v = c + lenCost[l] + distCost[d];
        if (v < cost[j]) {
          cost[j] = v;
          pos[j] = i; plen[j] = l; pdist[j] = d;
        }
      }
      if (L > 32) {
        for (let bi = 0; bi < BIG_LENS.length; bi++) {
          const l = BIG_LENS[bi];
          if (l > L) break;
          let s2 = 0;
          while (s2 < cnt - 1 && l > cacheLen[base + s2]) s2++;
          const dd = cacheDist[base + s2];
          const j = i + l;
          const v = c + lenCost[l] + distCost[dd];
          if (v < cost[j]) {
            cost[j] = v;
            pos[j] = i; plen[j] = l; pdist[j] = dd;
          }
        }
        for (let s = 0; s < cnt; s++) {
          const l = cacheLen[base + s];
          if (l > 32 && l <= L) {
            const dd = cacheDist[base + s];
            const j = i + l;
            const v = c + lenCost[l] + distCost[dd];
            if (v < cost[j]) {
              cost[j] = v;
              pos[j] = i; plen[j] = l; pdist[j] = dd;
            }
          }
        }
        // the longest match itself (its distance is the last checkpoint)
        {
          const l = L;
          const dd = cacheDist[base + cnt - 1];
          const j = i + l;
          const v = c + lenCost[l] + distCost[dd];
          if (v < cost[j]) {
            cost[j] = v;
            pos[j] = i; plen[j] = l; pdist[j] = dd;
          }
        }
      }
    }
  }
  // backtrack into the token buffer from the end
  const out = dp.out;
  let idx = n;
  let j = n;
  while (j > 0) {
    idx--;
    const p = pos[j];
    const l = plen[j];
    if (l === 0) {
      out.len[idx] = 0;
      out.dist[idx] = 0;
      out.lit[idx] = raw[p];
    } else {
      out.len[idx] = l;
      out.dist[idx] = pdist[j];
      out.lit[idx] = 0;
    }
    j = p;
  }
  out.start = idx;
  out.count = n - idx;
  return out;
}

// ---------------------------------------------------------------------------
// Dynamic block preparation (trees + code-length RLE header)
// ---------------------------------------------------------------------------

function rleCodeLengths(all, symOut, extOut) {
  let n = 0;
  const L = all.length;
  let i = 0;
  while (i < L) {
    const v = all[i];
    let run = 1;
    while (i + run < L && all[i + run] === v) run++;
    i += run;
    if (v === 0) {
      while (run >= 11) {
        const r = run > 138 ? 138 : run;
        symOut[n] = 18; extOut[n] = r - 11; n++; run -= r;
      }
      if (run >= 3) { symOut[n] = 17; extOut[n] = run - 3; n++; run = 0; }
      while (run > 0) { symOut[n] = 0; extOut[n] = 0; n++; run--; }
    } else {
      symOut[n] = v; extOut[n] = 0; n++; run--;
      while (run >= 3) {
        const r = run > 6 ? 6 : run;
        symOut[n] = 16; extOut[n] = r - 3; n++; run -= r;
      }
      while (run > 0) { symOut[n] = v; extOut[n] = 0; n++; run--; }
    }
  }
  return n;
}

function prepareDynamic(freqLL, freqD) {
  const llLens = huffmanLengths(freqLL, 286, 15);
  const dLens = huffmanLengths(freqD, 30, 15);
  let hlit = 286;
  while (hlit > 257 && llLens[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && dLens[hdist - 1] === 0) hdist--;

  const totalLens = hlit + hdist;
  const all = new Uint8Array(totalLens);
  all.set(llLens.subarray(0, hlit), 0);
  all.set(dLens.subarray(0, hdist), hlit);
  const symOut = new Uint8Array(totalLens + 2);
  const extOut = new Uint8Array(totalLens + 2);
  const rleN = rleCodeLengths(all, symOut, extOut);

  const freqCL = new Uint32Array(19);
  for (let k = 0; k < rleN; k++) freqCL[symOut[k]]++;
  const clLens = huffmanLengths(freqCL, 19, 7);
  const clCodes = canonicalCodes(clLens, 19);

  let hclen = 19;
  while (hclen > 4 && clLens[CODE_LEN_ORDER[hclen - 1]] === 0) hclen--;

  let bits = 3 + 5 + 5 + 4 + 3 * hclen;
  for (let k = 0; k < rleN; k++) {
    const s = symOut[k];
    bits += clLens[s] + CL_EXTRA[s];
  }
  let symBits = 0;
  for (let s = 0; s < hlit; s++) symBits += freqLL[s] * llLens[s];
  for (let s = 0; s < hdist; s++) symBits += freqD[s] * dLens[s];
  bits += symBits;

  const llCodes = canonicalCodes(llLens, 286);
  const dCodes = canonicalCodes(dLens, 30);
  return {
    llLens, llCodes, dLens, dCodes, clLens, clCodes,
    rleSym: symOut, rleExt: extOut, rleN,
    hlit, hdist, hclen, bits,
  };
}

function fixedBits(freqLL, freqD) {
  let bits = 3;
  for (let s = 0; s < 286; s++) bits += freqLL[s] * FIXED_LL_LENS[s];
  for (let s = 0; s < 30; s++) bits += freqD[s] * FIXED_D_LENS[s];
  return bits;
}

function blockStats(set, a, b) {
  const freqLL = new Uint32Array(286);
  const freqD = new Uint32Array(30);
  const len = set.len, dist = set.dist, lit = set.lit;
  for (let k = a; k < b; k++) {
    const l = len[k];
    if (l === 0) freqLL[lit[k]]++;
    else {
      freqLL[257 + lenSym[l]]++;
      freqD[distSym[dist[k]]]++;
    }
  }
  freqLL[256]++;
  return { freqLL, freqD };
}

// ---------------------------------------------------------------------------
// Block writing
// ---------------------------------------------------------------------------

function writeDynamicBlock(w, prep, set, a, b, final) {
  const { llLens, llCodes, dLens, dCodes, clLens, clCodes, rleSym, rleExt, rleN, hlit, hdist, hclen } = prep;
  w.write(final ? 1 : 0, 1);
  w.write(2, 2); // BTYPE = dynamic
  w.write(hlit - 257, 5);
  w.write(hdist - 1, 5);
  w.write(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) w.write(clLens[CODE_LEN_ORDER[i]], 3);
  for (let k = 0; k < rleN; k++) {
    const s = rleSym[k];
    w.write(clCodes[s], clLens[s]);
    if (s === 16) w.write(rleExt[k], 2);
    else if (s === 17) w.write(rleExt[k], 3);
    else if (s === 18) w.write(rleExt[k], 7);
  }
  const len = set.len, dist = set.dist, lit = set.lit;
  for (let k = a; k < b; k++) {
    const l = len[k];
    if (l === 0) {
      const s = lit[k];
      w.write(llCodes[s], llLens[s]);
    } else {
      const ls = 257 + lenSym[l];
      w.write(llCodes[ls], llLens[ls]);
      const leb = lenExtraBits[l];
      if (leb) w.write(lenExtraVal[l], leb);
      const d = dist[k];
      const ds = distSym[d];
      w.write(dCodes[ds], dLens[ds]);
      const deb = distExtraBits[d];
      if (deb) w.write(distExtraVal[d], deb);
    }
  }
  w.write(llCodes[256], llLens[256]);
}

function writeFixedBlock(w, set, a, b, final) {
  w.write(final ? 1 : 0, 1);
  w.write(1, 2); // BTYPE = fixed
  const len = set.len, dist = set.dist, lit = set.lit;
  for (let k = a; k < b; k++) {
    const l = len[k];
    if (l === 0) {
      const s = lit[k];
      w.write(FIXED_LL_CODES[s], FIXED_LL_LENS[s]);
    } else {
      const ls = 257 + lenSym[l];
      w.write(FIXED_LL_CODES[ls], FIXED_LL_LENS[ls]);
      const leb = lenExtraBits[l];
      if (leb) w.write(lenExtraVal[l], leb);
      const d = dist[k];
      const ds = distSym[d];
      w.write(FIXED_D_CODES[ds], FIXED_D_LENS[ds]);
      const deb = distExtraBits[d];
      if (deb) w.write(distExtraVal[d], deb);
    }
  }
  w.write(FIXED_LL_CODES[256], FIXED_LL_LENS[256]);
}

function writeEmptyFinalBlock(w) {
  w.write(1, 1);      // BFINAL
  w.write(1, 2);      // fixed Huffman
  w.write(FIXED_LL_CODES[256], FIXED_LL_LENS[256]);
}

// Encode one partition of the token stream into a complete deflate body.
function encodeBody(raw, n, set, bounds) {
  const cap = n + (1 << 20);
  const w = new BitWriter(cap);
  const nb = bounds.length - 1;
  const off = set.start;
  for (let bi = 0; bi < nb; bi++) {
    const la = bounds[bi], lb = bounds[bi + 1];
    const final = bi === nb - 1;
    if (la === lb) {
      // empty block: emit a fixed block carrying only EOB
      if (final) { w.write(1, 1); w.write(1, 2); w.write(FIXED_LL_CODES[256], FIXED_LL_LENS[256]); }
      else { w.write(0, 1); w.write(1, 2); w.write(FIXED_LL_CODES[256], FIXED_LL_LENS[256]); }
      continue;
    }
    const a = off + la, b = off + lb;
    const { freqLL, freqD } = blockStats(set, a, b);
    const prep = prepareDynamic(freqLL, freqD);
    const dynBits = prep.bits;
    const fixBits = fixedBits(freqLL, freqD);
    if (dynBits <= fixBits) writeDynamicBlock(w, prep, set, a, b, final);
    else writeFixedBlock(w, set, a, b, final);
  }
  return w.bytes();
}

// ---------------------------------------------------------------------------
// Block splitting: DP over candidate boundaries with an entropy cost model
// ---------------------------------------------------------------------------

function splitBlocks(set) {
  const T = set.count;
  if (T < BLOCK_SPLIT_MIN_TOKENS) return [0, T];
  const step = Math.max(256, Math.ceil(T / SPLIT_CANDIDATES));
  const cand = [0];
  for (let x = step; x < T; x += step) cand.push(x);
  if (cand[cand.length - 1] !== T) cand.push(T);
  const C = cand.length;

  // prefix histograms at each candidate boundary
  const cumLL = new Array(C);
  const cumD = new Array(C);
  const runLL = new Uint32Array(286);
  const runD = new Uint32Array(30);
  const off = set.start;
  for (let c = 0; c < C; c++) {
    if (c > 0) {
      const len = set.len, dist = set.dist, lit = set.lit;
      for (let k = off + cand[c - 1]; k < off + cand[c]; k++) {
        const l = len[k];
        if (l === 0) runLL[lit[k]]++;
        else { runLL[257 + lenSym[l]]++; runD[distSym[dist[k]]]++; }
      }
    }
    cumLL[c] = runLL.slice();
    cumD[c] = runD.slice();
  }

  const best = new Float64Array(C).fill(Infinity);
  const from = new Int32Array(C).fill(-1);
  best[0] = 0;
  const fLog = new Float64Array(T + 2);
  for (let f = 2; f < fLog.length; f++) fLog[f] = f * Math.log2(f);
  for (let i = 0; i < C - 1; i++) {
    if (best[i] === Infinity) continue;
    const baseLL = cumLL[i], baseD = cumD[i];
    for (let j = i + 1; j < C; j++) {
      const hiLL = cumLL[j], hiD = cumD[j];
      let sum = 0, totalD = 0;
      // EOB contributes a frequency of 1, whose fLog term is zero.
      for (let s = 0; s < 286; s++) sum += fLog[hiLL[s] - baseLL[s]];
      for (let s = 0; s < 30; s++) {
        const f = hiD[s] - baseD[s];
        totalD += f;
        sum += fLog[f];
      }
      const c = best[i] + fLog[cand[j] - cand[i] + 1] + fLog[totalD] - sum + BLOCK_PENALTY_BITS;
      if (c < best[j]) { best[j] = c; from[j] = i; }
    }
  }
  const bounds = [T];
  let j = C - 1;
  if (from[j] < 0) return [0, T];
  while (j > 0) {
    bounds.push(cand[from[j]]);
    j = from[j];
  }
  bounds.reverse();
  return bounds;
}

// ---------------------------------------------------------------------------
// Adler-32
// ---------------------------------------------------------------------------

function adler32(buf) {
  const MOD = 65521;
  let a = 1, b = 0;
  const n = buf.length;
  let i = 0;
  while (i < n) {
    const end = i + 5552 < n ? i + 5552 : n;
    for (; i < end; i++) { a += buf[i]; b += a; }
    a %= MOD; b %= MOD;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------------------
// Compact parser
// ---------------------------------------------------------------------------

// The compact parser shares a binary suffix dictionary between cost-model tiles.
const SLOTS = 8;
const PARSE_TILE = 262144;
const COST_SCALE = 64;

function sparseIndex(raw) {
  const n = raw.length;
  const words = new Uint32Array(n + 8), run = new Uint32Array(n + 8);
  let w = 0, r3 = 0, r4 = 0;
  for (let i = n - 1; i >= 0; --i) {
    w = (w << 8) | raw[i];
    words[i] = w;
    r3 = raw[i] === raw[i + 3] ? r3 + 1 : 3;
    r4 = raw[i] === raw[i + 4] ? r4 + 1 : 4;
    // A maximal period-4 run also has period 1 or 2 when its first word does.
    const p = r3 > r4 ? 3 : (w & 65535) !== (w >>> 16) ? 4
      : (w & 255) !== ((w >>> 8) & 255) ? 2 : 1;
    run[i] = (Math.max(r3, r4) << 3) | p;
  }
  return {
    words, run,
    tree: new Int32Array(2 * WINDOW).fill(-1),
    near3: new Int32Array(65536).fill(-1),
    near5: new Int32Array(262144).fill(-1),
    roots: new Int32Array(262144).fill(-1),
  };
}

function prefix3(w) {
  return Math.imul(w & 0xffffff, 0x9e3779b1) >>> 16;
}

function prefix5(words, i) {
  return Math.imul(words[i] ^ Math.imul(words[i + 4] & 255, 0x85ebca6b), 0x9e3779b1) >>> 14;
}

// At most four distinct 258-byte keys occur in a periodic interval.
// Once every phase is rooted, inserting its last occurrence represents
// all intervening inserts of that same key.
function advancePeriodic(idx, i, jump, p, children) {
  const { words, near3, near5, roots, tree } = idx;
  for (let q = 0; q < p; q++) {
    const a = i - p + q;
    if (roots[prefix5(words, a)] !== a) return false;
    const slot = (a & (WINDOW - 1)) * 2;
    children[q * 2] = tree[slot];
    children[q * 2 + 1] = tree[slot + 1];
  }
  for (let q = 0; q < p; q++) {
    const b = i + jump - p + q;
    const slot = (b & (WINDOW - 1)) * 2, key = prefix5(words, b);
    near3[prefix3(words[b])] = b;
    near5[key] = roots[key] = b;
    tree[slot] = children[q * 2];
    tree[slot + 1] = children[q * 2 + 1];
  }
  return true;
}

function matchLength(raw, words, run, i, j, l, limit, r) {
  if (r > l && r >= 8 && limit >= 8 &&
      (l >= 8 || (words[j] === words[i] && words[j + 4] === words[i + 4]))) {
    // Equal first eight bytes imply either the same period, or constant
    // bytes (when periods 3 and 4 differ). Unequal run lengths then break
    // at the shorter run's first nonperiodic byte.
    const other = run[j] >>> 3;
    const common = Math.min(r, other, limit);
    if (r !== other) return common;
    l = Math.max(l, common);
  }
  while (l + 4 <= limit && words[i + l] === words[j + l]) l += 4;
  while (l < limit && raw[i + l] === raw[j + l]) ++l;
  return l;
}

// Tree walks keep the prefix lengths known at the two comparison fronts.
function btMatches(raw, idx, off, end, buf, depth) {
  const { words, run, near3, near5, roots, tree } = idx;
  const { count, edges, period, children } = buf;
  const n = end - off;
  count.fill(0, 0, n);
  period.fill(0, 0, n);
  let oldD = 0, oldL = 0;
  for (let i = off, stop = Math.min(end, raw.length - 2); i < stop; i++) {
    const w = words[i], facts = run[i], r = facts >>> 3, p = facts & 7;
    const remain = end - i, at = i - off;
    const covered = Math.min(r, remain) - 257;
    if (covered >= 16 && i >= p && words[i - p] === w) {
      const jump = covered - covered % p;
      if (advancePeriodic(idx, i, jump, p, children)) {
        period.fill(p, at, at + jump);
        oldD = p;
        oldL = MAX_MATCH;
        i += jump - 1;
        continue;
      }
    }
    const k3 = prefix3(w), k5 = prefix5(words, i);
    // Prefix-5 gives a cheap short match. For a run that ends within
    // 258 bytes, tree keys distinguish the run length and the exit byte.
    const key = r >= 8 && r < MAX_MATCH
      ? k5 ^ (Math.imul((r << 8) | raw[i + r], 0x9e3779b1) >>> 14) : k5;
    const base = at * SLOTS, limit = Math.min(MAX_MATCH, raw.length - i);
    const ring = (i & (WINDOW - 1)) * 2, low = Math.max(0, i - WINDOW + 1);
    let left = ring, right = ring + 1, lc = 0, rc = 0, j = roots[key];
    let best = 2, stored = 2, k = 0, d = 0;
    const a = near3[k3], b = near5[k5];
    near3[k3] = near5[k5] = roots[key] = i;
    if (a >= low && a !== j && ((words[a] ^ w) & 0xffffff) === 0) {
      let l = 3;
      while (l < Math.min(limit, 5) && raw[i + l] === raw[a + l]) ++l;
      stored = Math.min(l, remain);
      if (stored >= 3) edges[base + k++] = ((i - a) << 9) | stored;
    }
    if (key !== k5 && b >= low && b !== j && words[b] === w) {
      best = matchLength(raw, words, run, i, b, Math.min(4, limit), limit, r);
      d = i - b;
      const clipped = Math.min(best, remain);
      if (clipped > stored) {
        stored = clipped;
        edges[base + k++] = (d << 9) | stored;
      }
    }
    let t = depth;
    while (j >= low && t-- > 0) {
      const jr = (j & (WINDOW - 1)) * 2, delta = i - j;
      const floor = delta === oldD ? Math.max(oldL - 1, Math.min(lc, rc)) : Math.min(lc, rc);
      const l = matchLength(raw, words, run, i, j, floor, limit, r);
      if (l > best) {
        best = l;
        d = delta;
        const clipped = Math.min(l, remain);
        if (clipped > stored) {
          stored = clipped;
          edges[base + Math.min(k, SLOTS - 1)] = (d << 9) | stored;
          if (k < SLOTS) ++k;
        }
      }
      if (l === limit) {
        tree[left] = tree[jr];
        tree[right] = tree[jr + 1];
        break;
      }
      if (raw[j + l] < raw[i + l]) {
        tree[left] = j;
        left = jr + 1;
        j = tree[left];
        lc = l;
      } else {
        tree[right] = j;
        right = jr;
        j = tree[right];
        rc = l;
      }
    }
    if (j < low || t < 0) {
      tree[left] = -1;
      tree[right] = -1;
    }
    oldD = d;
    oldL = best;
    count[at] = k;
  }
}

function sparseGreedy(raw, off, n, buf, out) {
  const { count, edges, period } = buf;
  let t = 0;
  for (let i = 0; i < n; t++) {
    const k = count[i];
    const e = period[i] ? (period[i] << 9) | MAX_MATCH : k ? edges[i * SLOTS + k - 1] : 0;
    const l = e & 511;
    const kNext = i + 1 < n ? count[i + 1] : 0;
    const nextLen = i + 1 < n && period[i + 1] ? MAX_MATCH
      : kNext ? edges[(i + 1) * SLOTS + kNext - 1] & 511 : 0;
    if (l && nextLen <= l + 1) {
      out.len[t] = l;
      out.dist[t] = e >>> 9;
      i += l;
    } else {
      out.len[t] = 0;
      out.lit[t] = raw[off + i++];
    }
  }
  out.start = 0;
  out.count = t;
}

// Between distance checkpoints, try short copies, DEFLATE length-code
// endpoints and neighbors of the longest match. Precompute each interval.
const ENDPOINTS = [18, 22, 26, 30, 32, 34, 42, 50, 58, 66, 82, 98, 114, 130, 162, 194, 226, 258];
const LENGTHS_BY_MAX = new Array(259);
const FIRST_LENGTH = new Uint8Array(259 * 259);
for (let hi = 3; hi <= MAX_MATCH; hi++) {
  const list = [];
  for (let l = 3; l <= hi; l++) {
    if (l <= 16 || l >= hi - 5 || ENDPOINTS.includes(l)) list.push(l);
  }
  for (let l = 3, k = 0; l <= hi; l++) {
    while (list[k] < l) k++;
    FIRST_LENGTH[hi * 259 + l] = k;
  }
  LENGTHS_BY_MAX[hi] = Uint16Array.from(list);
}

function sparseParse(raw, off, n, buf, costs, out, fastFull) {
  const { count, edges, period, cost, choice } = buf;
  const { litCost, lenCost, distCost } = costs;
  cost[n] = 0;
  for (let i = n - 1; i >= 0; --i) {
    let v = cost[i + 1] + litCost[raw[off + i]], win = 0;
    const base = i * SLOTS, k = count[i], p = period[i];
    if (p) {
      const x = cost[i + MAX_MATCH] + lenCost[MAX_MATCH] + distCost[p];
      if (x < v) { v = x; win = (p << 9) | MAX_MATCH; }
    } else {
      let lo = 3;
      for (let s = 0; s < k; s++) {
        const e = edges[base + s], d = e >>> 9, hi = e & 511, dc = distCost[d];
        if (hi === MAX_MATCH && (k === 1 || fastFull)) {
          const x = cost[i + MAX_MATCH] + lenCost[MAX_MATCH] + dc;
          if (x < v) { v = x; win = e; }
          break;
        }
        const lengths = LENGTHS_BY_MAX[hi];
        let min = v - dc, pick = 0;
        for (let j = FIRST_LENGTH[hi * 259 + lo]; j < lengths.length; j++) {
          const l = lengths[j], x = cost[i + l] + lenCost[l];
          if (x < min) { min = x; pick = l; }
        }
        if (pick) { v = min + dc; win = (d << 9) | pick; }
        lo = hi + 1;
      }
    }
    cost[i] = v;
    choice[i] = win;
  }
  let t = 0;
  for (let i = 0; i < n; t++) {
    const e = choice[i], l = e & 511;
    out.len[t] = l;
    if (e) {
      out.dist[t] = e >>> 9;
      i += l;
    } else {
      out.lit[t] = raw[off + i++];
    }
  }
  out.start = 0;
  out.count = t;
}

function sparseBody(raw, cfg) {
  const n = raw.length, tile = Math.min(n, cfg.tile ?? PARSE_TILE);
  const idx = sparseIndex(raw);
  const buf = {
    count: new Uint8Array(tile),
    edges: new Uint32Array(tile * SLOTS),
    period: new Uint8Array(tile),
    children: new Int32Array(8),
    cost: new Int32Array(tile + 1),
    choice: new Uint32Array(tile),
  };
  const tmp = tokenBuf(tile), best = tokenBuf(tile), all = tokenBuf(n);
  for (let off = 0; off < n; off += tile) {
    const size = Math.min(tile, n - off);
    btMatches(raw, idx, off, off + size, buf, cfg.maxChain);
    sparseGreedy(raw, off, size, buf, tmp);
    let bestBits = Infinity;
    for (let it = 0; ; it++) {
      const { freqLL, freqD, extraBits } = computeStats(tmp, size);
      const bits = Math.min(prepareDynamic(freqLL, freqD).bits, fixedBits(freqLL, freqD)) + extraBits;
      if (bits < bestBits) {
        bestBits = bits;
        copyTokens(best, tmp);
      }
      if (it >= cfg.iterations) break;
      sparseParse(raw, off, size, buf, buildCosts(freqLL, freqD, COST_SCALE), tmp, cfg.fastFull);
    }
    const c = best.count, t = all.count;
    all.len.set(best.len.subarray(0, c), t);
    all.dist.set(best.dist.subarray(0, c), t);
    all.lit.set(best.lit.subarray(0, c), t);
    all.count += c;
  }
  return encodeBestBody(raw, n, all);
}

function encodeBestBody(raw, n, set) {
  const whole = encodeBody(raw, n, set, [0, set.count]);
  const bounds = splitBlocks(set);
  if (bounds.length === 2) return whole;
  const split = encodeBody(raw, n, set, bounds);
  return split.length < whole.length ? split : whole;
}

export const _debug = {
  findAllMatches, greedyParse, computeStats, buildCosts, optimalParse,
  prepareDynamic, encodeBody, splitBlocks, tokenBuf, copyTokens, fixedBits,
  huffmanLengths, canonicalCodes, adler32,
};

export function deflateZlib(raw, config) {
  if (!(raw instanceof Uint8Array)) raw = new Uint8Array(raw);
  const cfg = config ? Object.assign({}, DEFAULT_CONFIG, config) : DEFAULT_CONFIG;
  const n = raw.length;

  if (n === 0) {
    const w = new BitWriter(64);
    writeEmptyFinalBlock(w);
    const body = w.bytes();
    const out = new Uint8Array(2 + body.length + 4);
    out[0] = 0x78; out[1] = 0x9c;
    out.set(body, 2);
    const ad = adler32(raw);
    out[out.length - 4] = ad >>> 24;
    out[out.length - 3] = (ad >>> 16) & 255;
    out[out.length - 2] = (ad >>> 8) & 255;
    out[out.length - 1] = ad & 255;
    return out;
  }

  if (cfg.parser === 'sparse') return wrapZlib(raw, sparseBody(raw, cfg));

  const { mlen, mcnt, cacheLen, cacheDist } = findAllMatches(raw, n, cfg);

  // initial statistics from a greedy lazy parse
  let cur = greedyParse(raw, n, mlen, mcnt, cacheLen, cacheDist);
  let stats = computeStats(cur, n);
  let bestSet = tokenBuf(n);
  copyTokens(bestSet, cur);
  let bestStats = stats;
  let bestBits = Math.min(prepareDynamic(stats.freqLL, stats.freqD).bits,
                          fixedBits(stats.freqLL, stats.freqD)) + stats.extraBits;

  const dp = {
    cost: new Float64Array(n + 1),
    pos: new Int32Array(n + 1),
    plen: new Uint16Array(n + 1),
    pdist: new Uint16Array(n + 1),
    out: tokenBuf(n),
  };

  let stale = 0;
  for (let it = 0; it < cfg.iterations; it++) {
    const costs = buildCosts(stats.freqLL, stats.freqD);
    cur = optimalParse(raw, n, mlen, mcnt, cacheLen, cacheDist, costs, dp, cfg);
    stats = computeStats(cur, n);
    const bits = Math.min(prepareDynamic(stats.freqLL, stats.freqD).bits,
                          fixedBits(stats.freqLL, stats.freqD)) + stats.extraBits;
    if (bits < bestBits) {
      bestBits = bits;
      bestStats = stats;
      copyTokens(bestSet, cur);
      stale = 0;
    } else {
      stale++;
    }
    // deterministic early exit once the parse has stopped improving
    if (stale >= 2 && it >= 2) break;
  }

  return wrapZlib(raw, encodeBestBody(raw, n, bestSet));
}

function wrapZlib(raw, body) {
  const out = new Uint8Array(2 + body.length + 4);
  out[0] = 0x78; out[1] = 0x9c;
  out.set(body, 2);
  const ad = adler32(raw);
  out[out.length - 4] = ad >>> 24;
  out[out.length - 3] = (ad >>> 16) & 255;
  out[out.length - 2] = (ad >>> 8) & 255;
  out[out.length - 1] = ad & 255;
  return out;
}
