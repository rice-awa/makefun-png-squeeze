// png-squeeze entry: losslessly re-encode each /input/<id>/image.png as the smallest PNG we can find.
// Plain JavaScript in a .ts file: Node 22 runs it as it is (no type syntax used).
import { deflateSync, inflateSync, constants } from 'node:zlib';
import { mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { encodeBest } from './png-search.mjs';

const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CRC = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(b, s = 0, e = b.length) {
  let c = -1;
  for (let i = s; i < e; i++) c = CRC[(c ^ b[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function adler32(b) {
  let a = 1, c = 0;
  for (let i = 0; i < b.length; ) {
    const end = Math.min(b.length, i + 5552);
    for (; i < end; i++) { a += b[i]; c += a; }
    a %= 65521; c %= 65521;
  }
  return ((c << 16) | a) >>> 0;
}
function paeth(a, b, c) {
  const p = a + b - c, pa = p > a ? p - a : a - p, pb = p > b ? p - b : b - p, pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
function pngOf(chunks) {
  let size = SIG.length;
  for (const [, d] of chunks) size += 12 + d.length;
  const out = new Uint8Array(size), v = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = SIG.length;
  for (const [type, d] of chunks) {
    v.setUint32(at, d.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
    out.set(d, at + 8);
    v.setUint32(at + 8 + d.length, crc32(out, at + 4, at + 8 + d.length));
    at += 12 + d.length;
  }
  return out;
}
function ihdr(w, h, ct) {
  const d = new Uint8Array(13), v = new DataView(d.buffer);
  v.setUint32(0, w); v.setUint32(4, h); d[8] = 8; d[9] = ct;
  return d;
}

const CH = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

// Decode the contest's PNGs (8-bit, non-interlaced, types 0/2/3/4/6) to RGBA.
function decodePng(bytes) {
  if (bytes.length < 8) throw new Error('short');
  for (let i = 0; i < 8; i++) if (bytes[i] !== SIG[i]) throw new Error('signature');
  const v = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, hdr = null, plte = null, trns = null;
  const idat = [];
  while (at + 12 <= bytes.length) {
    const len = v.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (type === 'IHDR') {
      hdr = { w: v.getUint32(at + 8), h: v.getUint32(at + 12), depth: bytes[at + 16], ct: bytes[at + 17], il: bytes[at + 20] };
    } else if (type === 'PLTE') plte = bytes.subarray(at + 8, at + 8 + len);
    else if (type === 'tRNS') trns = bytes.subarray(at + 8, at + 8 + len);
    else if (type === 'IDAT') idat.push(bytes.subarray(at + 8, at + 8 + len));
    at += 12 + len;
  }
  if (!hdr || hdr.depth !== 8 || !CH[hdr.ct]) throw new Error('unsupported');
  const { w, h, ct } = hdr;
  const bpp = CH[ct], stride = w * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const samples = new Uint8Array(h * stride);
  for (let y = 0; y < h; y++) {
    const ft = raw[y * (stride + 1)], src = y * (stride + 1) + 1, o = y * stride, p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? samples[o + i - bpp] : 0;
      const b = y > 0 ? samples[p + i] : 0;
      const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
      const pred = ft === 1 ? a : ft === 2 ? b : ft === 3 ? ((a + b) >> 1) : paeth(a, b, c);
      samples[o + i] = raw[src + i] + pred;
    }
  }
  const n = w * h, rgba = new Uint8Array(n * 4);
  if (ct === 6) rgba.set(samples);
  else if (ct === 2) {
    const key = trns ? (trns[1] << 16) | (trns[3] << 8) | trns[5] : -1;
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (ct === 0) {
    const key = trns ? trns[1] : -1;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g; rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (ct === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s]; rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = plte.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = plte[e * 3]; lut[e * 4 + 1] = plte[e * 3 + 1]; lut[e * 4 + 2] = plte[e * 3 + 2];
      lut[e * 4 + 3] = trns && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { w, h, rgba };
}

function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const key = (rgba[d] << 24 | rgba[d + 1] << 16 | rgba[d + 2] << 8 | rgba[d + 3]) >>> 0;
      const c = counts.get(key);
      if (c === undefined) { if (counts.size === 256) many = true; else counts.set(key, 1); }
      else counts.set(key, c + 1);
    }
  }
  const colours = many ? null : [...counts.entries()].map(([word, count]) => ({
    word, count,
    r: (word >>> 24) & 255, g: (word >>> 16) & 255, b: (word >>> 8) & 255, a: word & 255,
  }));
  return { opaque, grey, colours };
}

function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v; else if (key !== v) return null;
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
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

function filterRow(t, cur, prev, bpp, out) {
  const n = cur.length;
  if (t === 0) out.set(cur);
  else if (t === 1) for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  else if (t === 2) for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  else if (t === 3) for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  else for (let i = 0; i < n; i++) out[i] = cur[i] - paeth(i >= bpp ? cur[i - bpp] : 0, prev === null ? 0 : prev[i], prev !== null && i >= bpp ? prev[i - bpp] : 0);
}

function filtered(samples, w, h, bpp, choice) {
  const stride = w * bpp;
  const raw = new Uint8Array(h * (stride + 1));
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < h; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    let type = 0;
    if (typeof choice === 'number') type = choice;
    else {
      let best = Infinity;
      for (let t = 0; t < 5; t++) {
        filterRow(t, cur, prev, bpp, trial[t]);
        let cost;
        if (choice === 'minsum') {
          cost = 0;
          for (let i = 0; i < stride; i++) { const v = trial[t][i]; cost += v < 128 ? v : 256 - v; }
        } else {
          stamp++;
          cost = 0;
          const seenArr = seen;
          for (let i = 1; i < stride; i++) {
            const pair = (trial[t][i - 1] << 8) | trial[t][i];
            if (seenArr[pair] !== stamp) { seenArr[pair] = stamp; cost++; }
          }
        }
        if (cost < best) { best = cost; type = t; }
      }
    }
    raw[at] = type;
    if (typeof choice === 'number') filterRow(type, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
    else raw.set(trial[type], at + 1);
  }
  return raw;
}

function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  const sorted = [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0, tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    if (order === 'first') return 0;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map();
  sorted.forEach((c, i) => index.set(c.word, i));
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const word = (rgba[d] << 24 | rgba[d + 1] << 16 | rgba[d + 2] << 8 | rgba[d + 3]) >>> 0;
    indices[i] = index.get(word);
  }
  const plte = new Uint8Array(sorted.length * 3);
  let lastAlpha = -1;
  sorted.forEach((c, i) => { plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b; if (c.a !== 255) lastAlpha = i; });
  let trns = null;
  if (lastAlpha >= 0) {
    trns = new Uint8Array(lastAlpha + 1);
    for (let i = 0; i <= lastAlpha; i++) trns[i] = sorted[i].a;
  }
  return { ct: 3, bpp: 1, samples: indices, plte, trns };
}

function channelForm(rgba, a, grey) {
  const key = a.opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = a.opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = a.opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 255, 0, key & 255);
  }
  return { ct, bpp: CH[ct], samples: samplesOf(rgba, ct), plte: null, trns };
}

const DEF = { strategy: constants.Z_DEFAULT_STRATEGY, memLevel: 9 };
const DEF8 = { strategy: constants.Z_DEFAULT_STRATEGY, memLevel: 8 };
const FILT = { strategy: constants.Z_FILTERED, memLevel: 9 };
const RLE = { strategy: constants.Z_RLE, memLevel: 9 };
const FIXED = { strategy: constants.Z_FIXED, memLevel: 8 };
const DEF7 = { strategy: constants.Z_DEFAULT_STRATEGY, memLevel: 7 };
const DEF6 = { strategy: constants.Z_DEFAULT_STRATEGY, memLevel: 6 };
const DEF5 = { strategy: constants.Z_DEFAULT_STRATEGY, memLevel: 5 };
const FILTERSET = [0, 1, 2, 4, 'minsum', 'pairs'];
const PALFILTERS = [0, 'minsum'];

function bestPng(rgba, w, h) {
  const a = analyse(rgba);
  const forms = [];
  if (a.colours !== null) {
    forms.push({ name: 'pal-count', form: paletteForm(rgba, a.colours, 'count'), filters: PALFILTERS, strategies: [DEF, DEF8, DEF7, DEF6, DEF5] });
    forms.push({ name: 'pal-first', form: paletteForm(rgba, a.colours, 'first'), filters: PALFILTERS, strategies: [DEF, DEF8, DEF7, DEF6, DEF5] });
    forms.push({ name: 'pal-lum', form: paletteForm(rgba, a.colours, 'luminance'), filters: PALFILTERS, strategies: [DEF, DEF8, DEF7, DEF6, DEF5] });
  }
  const ch = channelForm(rgba, a, a.grey);
  forms.push({ name: 'channels', form: ch, filters: FILTERSET, strategies: [DEF, DEF8, DEF7, DEF6, DEF5, FILT] });

  let best = null;
  const consider = (bytes, form, z, name, choice, strategy) => {
    if (best === null || bytes < best.bytes) best = { bytes, form, z: new Uint8Array(z.buffer, z.byteOffset, z.length), name, choice, strategy };
  };
  for (const { name, form, filters, strategies } of forms) {
    const overhead = 12 + 13 + 12 + 4 + (form.plte ? 12 + form.plte.length : 0) + (form.trns ? 12 + form.trns.length : 0);
    // Screen every filter with the default configuration, then refine the two best.
    const screened = [];
    for (const choice of filters) {
      const data = filtered(form.samples, w, h, form.bpp, choice);
      const z = deflateSync(data, { level: 9, ...DEF });
      screened.push({ choice, data, z, n: z.length });
    }
    screened.sort((x, y) => x.n - y.n);
    for (const cand of screened.slice(0, 2)) {
      consider(cand.n + overhead, form, cand.z, name, cand.choice, DEF);
      for (const cfg of strategies) {
        if (cfg === DEF) continue;
        const z = deflateSync(cand.data, { level: 9, ...cfg });
        consider(z.length + overhead, form, z, name, cand.choice, cfg);
      }
    }
  }
  const chunks = [['IHDR', ihdr(w, h, best.form.ct)]];
  if (best.form.plte) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', best.z], ['IEND', new Uint8Array(0)]);
  return { out: pngOf(chunks), meta: { name: best.name, choice: best.choice, bytes: best.bytes, strategy: best.strategy } };
}

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(IN).sort()) {
  const src = join(IN, id, 'image.png');
  mkdirSync(join(OUT, id), { recursive: true });
  try {
    const { w, h, rgba } = decodePng(readFileSync(src));
    const { bytes: out, meta } = encodeBest(rgba, w, h);
    writeFileSync(join(OUT, id, 'image.png'), out);
    console.error(`${id} ${w}x${h} ${meta.total} bytes via ${meta.form}/${meta.filter}/m${meta.memLevel}/w${meta.windowBits}/${meta.strategy}`);
  } catch (err) {
    // Never leave an instance unanswered: the input is always a PNG the checker reads, so copy it.
    writeFileSync(join(OUT, id, 'image.png'), readFileSync(src));
    console.error(`${id} fallback: ${err && err.message}`);
  }
}
