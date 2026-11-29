// Lossless PNG encoder tuned for the make.fun png-squeeze-01 screenshots.
// encodeBest(rgba, width, height) -> { bytes, meta }
//
// Only writes IHDR, PLTE, tRNS, IDAT, IEND; colour type 0/2/3/4/6, bit depth 8,
// non-interlaced, a single zlib stream (level 9, memLevel 9).

import { constants, deflateSync } from 'node:zlib';
import { deflateZlib } from './zopfli.mjs';

const BPP = Object.freeze({ 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 });

/* ------------------------------------------------------------------ PNG core */

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);

function pngOf(chunks) {
  let size = SIG.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

/* --------------------------------------------------------------- filtering */

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

export const FILTER_NAMES = Object.freeze({ 0: 'None', 1: 'Sub', 2: 'Up', 3: 'Avg', 4: 'Paeth' });

/**
 * Filtered scanline data. `choice` is 0..4 (fixed), 'minsum', 'pairs' or
 * 'brute' (per-row deflate with a 32 KiB dictionary at `level`).
 */
export function filtered(samples, width, height, bpp, choice, level = 6) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, (_, t) => new Uint8Array(stride + 1));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  const fixed = typeof choice === 'number';
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (fixed) {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let bt = 0;
    let bc = Infinity;
    for (let t = 0; t < 5; t++) {
      trial[t][0] = t;
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let c;
      if (choice === 'minsum') c = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') {
        const r = trial[t].subarray(1);
        let n = 0;
        const st = ++stamp;
        for (let i = 1; i < r.length; i++) {
          const p = (r[i - 1] << 8) | r[i];
          if (seen[p] !== st) { seen[p] = st; n++; }
        }
        c = n;
      } else {
        const before = raw.subarray(Math.max(0, at - 32768), at);
        c = deflateSync(trial[t], before.length
          ? { level, memLevel: 9, dictionary: before }
          : { level, memLevel: 9 }).length;
      }
      if (c < bc) { bc = c; bt = t; }
    }
    raw.set(trial[bt], at);
  }
  return raw;
}

/* --------------------------------------------------------------- analysis */

function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  const first = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const w = (rgba[d] << 24 | rgba[d + 1] << 16 | rgba[d + 2] << 8 | a) >>> 0;
      const k = counts.get(w);
      if (k === undefined) {
        if (counts.size === 256) { many = true; continue; }
        counts.set(w, 1);
        first.set(w, i);
      } else counts.set(w, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [];
    for (const [w, count] of counts) {
      colours.push({
        w,
        r: w >>> 24,
        g: (w >>> 16) & 255,
        b: (w >>> 8) & 255,
        a: w & 255,
        count,
        first: first.get(w),
      });
    }
  }
  return { opaque, grey, colours };
}

/** A single fully transparent grey/RGB value with no opaque pixel of that value, or null. */
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = BPP[ct];
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

/* --------------------------------------------------------------- palettes */

const lumOf = (c) => 299 * c.r + 587 * c.g + 114 * c.b;

function countOrder(colours) {
  return [...colours].sort((x, y) => y.count - x.count || x.w - y.w);
}
function luminanceOrder(colours) {
  return [...colours].sort((x, y) => lumOf(x) - lumOf(y) || x.w - y.w);
}
function firstOrder(colours) {
  return [...colours].sort((x, y) => x.first - y.first);
}

/**
 * Greedy path over the colour-adjacency graph: start from the `startRank`-th
 * most frequent colour, repeatedly append the unvisited neighbour with the
 * greatest shared-edge weight. `useUp` adds vertical edges. Transparent
 * colours (when any) are placed first in a stable order.
 */
function adjacencyOrder(colours, rgba, width, height, startRank, useUp) {
  const opaque = colours.filter((c) => c.a === 255);
  const clear = colours.filter((c) => c.a !== 255).sort((x, y) => x.a - y.a || y.count - x.count);
  if (opaque.length === 0) return clear;
  const n = opaque.length;
  const id = new Map(opaque.map((c, i) => [c.w, i]));
  const weights = Array.from({ length: n }, () => new Map());
  const add = (a, b) => { if (a === b) return; const m = weights[a]; m.set(b, (m.get(b) || 0) + 1); };
  const W = width;
  let prevRow = new Int32Array(W);
  let row = new Int32Array(W);
  for (let y = 0; y < height; y++) {
    let d = y * W * 4;
    for (let x = 0; x < W; x++, d += 4) {
      row[x] = id.get((rgba[d] << 24 | rgba[d + 1] << 16 | rgba[d + 2] << 8 | rgba[d + 3]) >>> 0);
      if (x > 0) add(row[x], row[x - 1]);
      if (useUp && y > 0) add(row[x], prevRow[x]);
    }
    const t = prevRow; prevRow = row; row = t;
  }
  const byCount = [...Array(n).keys()].sort((a, b) => opaque[b].count - opaque[a].count || a - b);
  const visited = new Uint8Array(n);
  const out = [];
  let cur = byCount[Math.min(startRank, n - 1)];
  while (out.length < n) {
    let best = -1;
    let bw = 0;
    for (const [c, w] of weights[cur]) {
      if (visited[c]) continue;
      if (w > bw || (w === bw && (best < 0 || opaque[c].count > opaque[best].count))) { bw = w; best = c; }
    }
    if (best < 0) for (const c of byCount) if (!visited[c]) { best = c; break; }
    visited[best] = 1;
    out.push(best);
    cur = best;
  }
  return [...clear, ...out.map((i) => opaque[i])];
}

function paletteForm(rgba, entries) {
  const index = new Map(entries.map((c, i) => [c.w, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  for (let i = 0; i < entries.length; i++) {
    plte[i * 3] = entries[i].r;
    plte[i * 3 + 1] = entries[i].g;
    plte[i * 3 + 2] = entries[i].b;
    if (entries[i].a !== 255) transparent = i + 1;
  }
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    indices[i] = index.get((rgba[d] << 24 | rgba[d + 1] << 16 | rgba[d + 2] << 8 | rgba[d + 3]) >>> 0);
  }
  return { ct: 3, bpp: 1, samples: indices, plte, trns };
}

/** Every ordering a palette form is tried in. */
export function paletteOrderings(rgba, width, height, colours, opts) {
  const out = [];
  for (const kind of opts.paletteOrders) {
    if (kind === 'count') out.push({ name: 'count', entries: countOrder(colours) });
    else if (kind === 'luminance') out.push({ name: 'luminance', entries: luminanceOrder(colours) });
    else if (kind === 'first') out.push({ name: 'first', entries: firstOrder(colours) });
    else if (kind.startsWith('adj')) {
      // adj<start><u|>
      const m = /^adj(\d+)(u?)$/.exec(kind);
      const start = Number(m[1]);
      const up = m[2] === 'u';
      out.push({
        name: kind,
        entries: adjacencyOrder(colours, rgba, width, height, start, up),
      });
    }
  }
  return out;
}

/* --------------------------------------------------------------- forms */

/**
 * Candidate forms for an image. Each: {key, ct, bpp, samples, plte, trns,
 * chunkBytes}. Palette forms are included when the image has at most 256
 * colours; channel forms per colour type.
 */
export function formsOf(rgba, width, height, opts = {}) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  const paletteOrders = opts.paletteOrders ?? ['count', 'luminance', 'first', 'adj1u'];
  if (colours !== null) {
    for (const { name, entries } of paletteOrderings(rgba, width, height, colours, { paletteOrders })) {
      const f = paletteForm(rgba, entries);
      forms.push({
        key: `p:${name}`,
        ct: 3,
        bpp: 1,
        samples: f.samples,
        plte: f.plte,
        trns: f.trns,
        chunkBytes: 12 + f.plte.length + (f.trns ? 12 + f.trns.length : 0),
      });
    }
  }
  if (grey) {
    const key = opaque ? null : transparentKey(rgba, true);
    if (key !== null) {
      forms.push({ key: 'g:0key', ct: 0, bpp: 1, samples: samplesOf(rgba, 0), plte: null, trns: Uint8Array.of(0, key), chunkBytes: 24 });
    }
    if (opaque) {
      forms.push({ key: 'g:0', ct: 0, bpp: 1, samples: samplesOf(rgba, 0), plte: null, trns: null, chunkBytes: 0 });
    } else {
      forms.push({ key: 'g:4', ct: 4, bpp: 2, samples: samplesOf(rgba, 4), plte: null, trns: null, chunkBytes: 0 });
    }
  } else {
    const key = opaque ? null : transparentKey(rgba, false);
    if (key !== null) {
      const trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
      forms.push({ key: 'c:2key', ct: 2, bpp: 3, samples: samplesOf(rgba, 2), plte: null, trns, chunkBytes: 24 });
    }
    if (opaque) {
      forms.push({ key: 'c:2', ct: 2, bpp: 3, samples: samplesOf(rgba, 2), plte: null, trns: null, chunkBytes: 0 });
    } else {
      forms.push({ key: 'c:6', ct: 6, bpp: 4, samples: rgba, plte: null, trns: null, chunkBytes: 0 });
    }
  }
  return forms;
}

/* --------------------------------------------------------------- deflate */

export const ZOPTS = Object.freeze({ level: 9 });

const STRATEGIES = Object.freeze({
  default: constants.Z_DEFAULT_STRATEGY,
  filtered: constants.Z_FILTERED,
  rle: constants.Z_RLE,
  fixed: constants.Z_FIXED,
});

export function deflateBytes(raw, strategy = 'default', memLevel = 8, windowBits = 15) {
  return deflateSync(raw, { level: 9, memLevel, windowBits, strategy: STRATEGIES[strategy] });
}

/* --------------------------------------------------------------- search */

const DEFAULT_OPTS = Object.freeze({
  paletteOrders: ['count', 'luminance'],
  screenFilters: [0, 1, 2, 4, 'minsum', 'pairs'],
  screenLevel: 6,
  screenMem: 8,
  shortlist: 2,
  brute: true,
  bruteLevel: 6,
  bruteForms: 1,
  memLevels: [5, 6, 7],
  pickMemLevels: [5, 6, 7],
  gridRaws: 4,
  gridMemLevels: [5, 6, 7],
  extraWindowMemLevels: [6],
  extraWindowBits: 14,
});

/**
 * Full search, returns every evaluated candidate plus the winner.
 * Exposed for experiments; encodeBest is the deliverable entry point.
 */
export function search(rgba, width, height, options = {}) {
  const opts = { ...DEFAULT_OPTS, ...options };
  const forms = formsOf(rgba, width, height, opts);

  // Stage A: cheap level-6 screen of every (form, filter) pair.
  const screened = [];
  for (const form of forms) {
    for (const choice of opts.screenFilters) {
      const raw = filtered(form.samples, width, height, form.bpp, choice, opts.screenLevel);
      const z = deflateSync(raw, { level: opts.screenLevel, memLevel: opts.screenMem, windowBits: 15 });
      screened.push({ form, choice, raw, score: z.length + form.chunkBytes });
    }
  }
  screened.sort((a, b) => a.score - b.score);

  // Stage B: per-row brute filtering on the best form, when unfiltered data
  // does not already dominate the level-6 screen.
  const raws = screened.slice(0, opts.shortlist).map((c) => ({ form: c.form, choice: c.choice, raw: c.raw }));
  const top = screened[0];
  const bestNonZero = screened.find((c) => c.choice !== 0);
  const bruteHelps = top.choice !== 0 || bestNonZero === undefined || top.score > 0.985 * bestNonZero.score;
  if (opts.brute && (bruteHelps || opts.bruteAlways)) {
    const raw = filtered(top.form.samples, width, height, top.form.bpp, 'brute', opts.bruteLevel);
    raws.push({ form: top.form, choice: `brute${opts.bruteLevel}`, raw });
  }

  // Stage C: level-9 grid. First every raw at memLevel x windowBits 15 with
  // the default strategy; then the best raw with Z_FILTERED at windowBits
  // 15 and 14.
  const considered = [];
  const evaluate = (entry, memLevel, windowBits, strategy) => {
    const z = deflateSync(entry.raw, { level: 9, memLevel, windowBits, strategy: STRATEGIES[strategy] });
    considered.push({
      form: entry.form,
      choice: entry.choice,
      memLevel,
      windowBits,
      strategy,
      zlib: z,
      score: z.length + entry.form.chunkBytes,
    });
  };
  const gridRaws = opts.gridRaws ?? raws.length;
  const pickMems = opts.pickMemLevels ?? [opts.pickMem ?? 6];
  for (const entry of raws.slice(0, gridRaws)) {
    for (const memLevel of pickMems) evaluate(entry, memLevel, 15, 'default');
  }
  let bestSoFar = considered[0];
  for (const c of considered) if (c.score < bestSoFar.score) bestSoFar = c;
  const bestEntry = raws.find((r) => r.form.key === bestSoFar.form.key && r.choice === bestSoFar.choice);
  for (const memLevel of opts.gridMemLevels ?? opts.memLevels) evaluate(bestEntry, memLevel, 15, 'default');
  for (const memLevel of opts.gridMemLevels ?? opts.memLevels) evaluate(bestEntry, memLevel, 15, 'filtered');
  for (const memLevel of opts.extraWindowMemLevels ?? [6, 7]) evaluate(bestEntry, memLevel, opts.extraWindowBits, 'filtered');

  considered.sort((a, b) => a.score - b.score || a.zlib.length - b.zlib.length);
  const best = considered[0];

  const chunks = [['IHDR', ihdrOf(width, height, best.form.ct)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', best.zlib]);
  chunks.push(['IEND', new Uint8Array(0)]);
  const bytes = pngOf(chunks);

  return {
    bytes,
    raw: bestEntry && bestEntry.raw ? bestEntry.raw : null,
    form: best.form,
    meta: {
      colourType: best.form.ct,
      form: best.form.key,
      filter: best.choice,
      memLevel: best.memLevel,
      windowBits: best.windowBits,
      strategy: best.strategy,
      idat: best.zlib.length,
      chunks: best.form.chunkBytes,
      total: bytes.length,
      considered: considered.map((c) => ({ form: c.form.key, choice: c.choice, memLevel: c.memLevel, windowBits: c.windowBits, strategy: c.strategy, score: c.score })),
      screened: screened.map((c) => ({ form: c.form.key, choice: c.choice, score: c.score })),
    },
  };
}

/** Build a PNG from a form and its IDAT stream. */
export function buildPng(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.ct)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// Zopfli config table, chosen by raw stream length only (deterministic).
export const ZCFG_TABLE = Object.freeze([
  Object.freeze({ max: 3145728, cfg: Object.freeze({ parser: 'sparse', iterations: 3, maxChain: 32 }) }),
  Object.freeze({ max: Infinity, cfg: Object.freeze({ parser: 'sparse', iterations: 1, maxChain: 12 }) }),
]);
export function zcfgFor(n) {
  for (const row of ZCFG_TABLE) if (n <= row.max) return row.cfg;
  return ZCFG_TABLE[ZCFG_TABLE.length - 1].cfg;
}

/**
 * Full pipeline: filter/form search, then an optimal-parse deflate of the
 * winner's filtered stream; the smaller of the two is written.
 */
export function encodeBest(rgba, width, height, options = {}) {
  const r = search(rgba, width, height, options);
  let best = r.bytes;
  let how = 'zlib';
  if (r.raw !== null && r.form !== null) {
    const cfg = options.zcfg ?? zcfgFor(r.raw.length);
    const z = deflateZlib(r.raw, cfg);
    const out = buildPng(width, height, r.form, z);
    if (out.length < best.length) { best = out; how = 'zopfli'; }
  }
  r.bytes = best;
  r.how = how;
  return r;
}

export default encodeBest;
