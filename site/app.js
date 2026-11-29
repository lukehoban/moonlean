const $ = s => document.querySelector(s);
const assetUrl = p => new URL(p, import.meta.url);

// Resolve tutorial link automatically across local repo (/site/ -> ../tutorial/web/),
// GitHub Pages bundle (/moonlean/ -> ./leankernel/), and top-level lukehoban.com/leankernel/.
const setTutorialHref = href => {
  for (const id of ['#tutorialLink', '#tutorialBannerBtn', '#footerTutorialLink']) {
    const el = $(id);
    if (el) el.href = href;
  }
};
if (location.pathname.includes('/site/')) {
  setTutorialHref('../tutorial/web/');
} else {
  setTutorialHref('./leankernel/');
  if (location.hostname.endsWith('lukehoban.com')) {
    fetch('/leankernel/', { method: 'HEAD' })
      .then(r => { if (r.ok) setTutorialHref('/leankernel/'); })
      .catch(() => {});
  }
}

const PRESETS = {
  rh: {
    label: 'Riemann Hypothesis Proof Spine (rh.ndjson.gz)',
    urls: ['./rh.ndjson.gz', '../tutorial/web/rh.ndjson.gz'],
    highlights: ['riemannHypothesis', 'New.zeta_zeros_on_line', 'New.grh', 'eventually_primeError_le_rpow', 'star_inequality'],
    defaultQuery: `#anatomy riemannHypothesis\n#print axioms riemannHypothesis\n#anatomy star_inequality`,
  },
  strdecide: {
    label: 'String Literals & Structure η (strdecide.ndjson.gz)',
    urls: ['./samples/strdecide.ndjson.gz', '../tests/lean/strdecide.ndjson'],
    highlights: ['ab_c', 'etaCheck'],
    defaultQuery: `#print axioms ab_c\n#anatomy ab_c`,
  },
  nested: {
    label: 'Nested & Mutual Inductives (nested.ndjson.gz)',
    urls: ['./samples/nested.ndjson.gz', '../tests/lean/nested.ndjson'],
    highlights: ['Tree', 'Rose', 'Syntax'],
    defaultQuery: `#check Tree.rec\n#print Tree`,
  },
  probes: {
    label: 'RH Kernel Probes — 2 ^ 70000 & Bignum Nat (probes.ndjson.gz)',
    urls: ['./samples/probes.ndjson.gz', '../tests/lean/probes.ndjson'],
    highlights: [],
    defaultQuery: ``,
  },
  soundness: {
    label: 'Lean 4 Kernel Soundness Exploit Suite (soundness.ndjson.gz)',
    urls: ['./samples/soundness.ndjson.gz', '../tests/lean/reject/soundness.ndjson'],
    highlights: [],
    defaultQuery: ``,
  },
};

let pg = null;
let backend = 'wasm-gc';
let busy = false;

async function loadEngine() {
  const badge = $('#engineBadge');
  const force = new URLSearchParams(location.search).get('backend');
  if (force !== 'js') {
    try {
      const res = await fetch(assetUrl('./playground.wasm'));
      if (!res.ok) throw new Error('missing playground.wasm');
      const bytes = await res.arrayBuffer();
      const { instance } = await WebAssembly.instantiate(
        bytes,
        { spectest: { print_char() {} } },
        { builtins: ['js-string'], importedStringConstants: '_' }
      );
      instance.exports._start?.();
      pg = instance.exports;
      backend = 'wasm-gc';
    } catch (e) {
      if (force === 'wasm') throw e;
      pg = await import('./playground.js');
      backend = 'js';
    }
  } else {
    pg = await import('./playground.js');
    backend = 'js';
  }
  pg.reset(500);
  badge.textContent = `engine ready · ${backend}`;
  badge.className = 'pill status-ok';
}

function fmtBytes(n) {
  if (!n) return '';
  if (n < 1024) return `${n} B`;
  if (n < 1024 * 1024) return `${(n / 1024).toFixed(1)} KB`;
  return `${(n / (1024 * 1024)).toFixed(2)} MB`;
}

// Stream any ReadableStream<Uint8Array> (optionally gzipped) into MoonLean's
// incremental NDJSON tokenizer & kernel checker.
async function verifyByteStream(byteStream, { label, totalBytes = 0, highlights = [], defaultQuery = '' } = {}) {
  if (!pg || busy) return;
  busy = true;

  const report = $('#verifyReport');
  const banner = $('#reportBanner');
  const progress = $('#reportProgress');
  const metrics = $('#reportMetrics');
  const triage = $('#reportTriage');
  const inspector = $('#inspector');

  report.hidden = false;
  triage.hidden = true;
  inspector.hidden = true;
  metrics.innerHTML = '';

  banner.className = 'report-banner running';
  banner.textContent = `Verifying ${label}…`;
  progress.hidden = false;
  if (totalBytes > 0) {
    progress.max = totalBytes;
    progress.value = 0;
  } else {
    progress.removeAttribute('value');
  }

  // Fresh clean environment for every verification run.
  pg.select('verifier');
  pg.reset(500);

  let readBytes = 0;
  const counted = byteStream.pipeThrough(new TransformStream({
    transform(chunk, ctl) {
      readBytes += chunk.length;
      ctl.enqueue(chunk);
    },
  }));

  // Peek magic bytes for gzip (1f 8b) or zstd (28 b5 2f fd).
  const [probe, body] = counted.tee();
  const first = await probe.getReader().read();
  if (!first.done && first.value.length >= 4 &&
      first.value[0] === 0x28 && first.value[1] === 0xb5 &&
      first.value[2] === 0x2f && first.value[3] === 0xfd) {
    banner.className = 'report-banner fail';
    banner.textContent = `✗ Zstandard (.zst) detected in "${label}" — browsers natively decompress .gz; decompress with \`zstd -d\` or \`gzip\` (or run native \`moonlean -k ${label}\`).`;
    progress.hidden = true;
    busy = false;
    return;
  }

  const decompressed = !first.done && first.value[0] === 0x1f && first.value[1] === 0x8b
    ? body.pipeThrough(new DecompressionStream('gzip'))
    : body;

  const reader = decompressed.pipeThrough(new TextDecoderStream()).getReader();
  const t0 = performance.now();
  let started = false;
  let head = '';
  let meta = null;
  let liveAdded = 0;
  let liveFailed = 0;

  try {
    for (;;) {
      const { done, value } = await reader.read();
      if (done) break;
      let chunk = value;
      if (!started) {
        head += chunk;
        const nl = head.indexOf('\n');
        if (nl < 0) continue;
        try {
          const firstJson = JSON.parse(head.slice(0, nl));
          meta = firstJson.meta || null;
        } catch {}
        pg.stream_begin((meta?.moonlean?.trusted ?? []).join('\n'));
        started = true;
        chunk = head;
        head = '';
      }
      const status = pg.stream_feed_stats ? pg.stream_feed_stats(chunk) : pg.stream_feed(chunk);
      if (status.startsWith('err:')) throw new Error(status.slice(4));
      if (status.startsWith('ok:')) {
        const parts = status.split(':');
        liveAdded = Number(parts[1]) || 0;
        liveFailed = Number(parts[2]) || 0;
      } else if (status) {
        throw new Error(status);
      }

      if (totalBytes > 0) progress.value = Math.min(readBytes, totalBytes);
      const elapsed = ((performance.now() - t0) / 1000).toFixed(1);
      banner.textContent = `Checking ${label}: ${liveAdded.toLocaleString()} declarations verified${liveFailed ? `, ${liveFailed} rejected` : ''} (${elapsed} s)…`;
      await new Promise(r => setTimeout(r, 0));
    }

    if (!started) {
      pg.stream_begin('');
      if (head.trim()) {
        const st = pg.stream_feed(head);
        if (st) throw new Error(st);
      }
    }

    const res = JSON.parse(pg.stream_end());
    if (res.error) throw new Error(res.error);
    const ms = Math.max(1, Math.round(performance.now() - t0));
    const sec = (ms / 1000).toFixed(2);
    const rate = Math.round(((res.added + (res.failed || 0)) * 1000) / ms);

    progress.hidden = true;
    const summary = JSON.parse(pg.env_summary());

    const failed = res.failed || res.errors?.length || 0;
    const unsupCount = res.unsupported?.length || 0;

    if (failed === 0 && unsupCount === 0) {
      banner.className = 'report-banner pass';
      banner.innerHTML = `<span>✓ Verified <strong>${res.added.toLocaleString()}</strong> declarations in <strong>${sec} s</strong> (${backend}) — 0 kernel errors</span>`;
    } else {
      banner.className = 'report-banner fail';
      const roots = res.rootCauses?.length ?? failed;
      const casc = res.cascades ?? 0;
      banner.innerHTML = `<span>✗ Kernel rejected <strong>${failed}</strong> declaration${failed === 1 ? '' : 's'} (${roots} root cause${roots === 1 ? '' : 's'}, ${casc} cascade${casc === 1 ? '' : 's'})${unsupCount ? `, ${unsupCount} unsupported` : ''} · ${res.added.toLocaleString()} passed in ${sec} s</span>`;
    }

    // Metrics strip
    const pills = [
      ['Checked OK', res.added.toLocaleString()],
      ['Throughput', `${rate.toLocaleString()} decls/s`],
      ['Time', `${sec} s`],
      readBytes ? ['Input Size', fmtBytes(readBytes)] : null,
      summary.kinds?.theorem ? ['Proved Theorems', summary.kinds.theorem.toLocaleString()] : null,
      summary.kinds?.def ? ['Definitions', summary.kinds.def.toLocaleString()] : null,
      summary.kinds?.inductive ? ['Inductives', summary.kinds.inductive.toLocaleString()] : null,
      ['Foundational Axioms', (summary.axiomCount || 0).toLocaleString()],
      summary.unproved ? ['Statement-Only Lemmas', summary.unproved.toLocaleString()] : null,
    ].filter(Boolean);

    metrics.innerHTML = pills
      .map(([k, v]) => `<div class="rm-pill"><strong>${v}</strong>${k}</div>`)
      .join('');

    // Root-cause vs cascade triage report (-k style)
    if ((res.rootCauses && res.rootCauses.length) || unsupCount) {
      triage.hidden = false;
      const items = [];
      for (const r of res.rootCauses || []) {
        const cascBadge = r.cascades > 0 ? ` · <strong>${r.cascades} downstream cascade${r.cascades === 1 ? '' : 's'} suppressed</strong>` : '';
        items.push(`<div class="triage-item"><div><code>root cause: ${esc(r.name)}</code>${cascBadge}</div><pre>${esc(r.error)}</pre></div>`);
      }
      for (const u of res.unsupported || []) {
        const cascBadge = u.cascades > 0 ? ` · ${u.cascades} cascade${u.cascades === 1 ? '' : 's'}` : '';
        items.push(`<div class="triage-item"><div><code>unsupported: ${esc(u.name)}</code> (${esc(u.reason)})${cascBadge}</div></div>`);
      }
      triage.innerHTML = `<h4>Root-Cause Triage (<code>moonlean -k</code> mode)</h4>${items.join('')}`;
    }

    // Populate interactive inspector if declarations were added
    if (res.added > 0) {
      setupInspector(summary, res.recent || [], highlights, defaultQuery);
    }
  } catch (err) {
    progress.hidden = true;
    banner.className = 'report-banner fail';
    banner.textContent = `✗ Export verification failed: ${err.message || err}`;
  } finally {
    busy = false;
  }
}

function esc(s) {
  return String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
}

function setupInspector(summary, recent, highlights, defaultQuery) {
  const inspector = $('#inspector');
  const chipsEl = $('#quickChips');
  const qInput = $('#queryInput');
  inspector.hidden = false;

  // Choose interesting constants to surface as 1-click chips
  const chosen = [];
  const addChip = n => { if (n && !chosen.includes(n) && chosen.length < 10) chosen.push(n); };
  highlights.forEach(addChip);
  for (let i = recent.length - 1; i >= 0; i--) addChip(recent[i]);
  (summary.theorems || []).slice(0, 8).forEach(addChip);
  (summary.defs || []).slice(0, 6).forEach(addChip);

  chipsEl.innerHTML = '';
  for (const name of chosen) {
    const btn = document.createElement('button');
    btn.className = 'chip';
    btn.textContent = name;
    btn.onclick = () => {
      qInput.value = `#anatomy ${name}\n#print axioms ${name}`;
      runInspectorQuery();
    };
    chipsEl.append(btn);
  }

  if (defaultQuery) {
    qInput.value = defaultQuery;
  } else if (chosen[0]) {
    qInput.value = `#anatomy ${chosen[0]}\n#print axioms ${chosen[0]}`;
  } else {
    qInput.value = '';
  }

  if (qInput.value.trim()) runInspectorQuery();
}

function renderAnatomy(a) {
  const treeNum = Number(a.treeNodes);
  const treeFmt = !Number.isNaN(treeNum) && a.treeNodes.length <= 15
    ? treeNum.toLocaleString()
    : `~10^${a.treeNodes.length - 1}`;
  const kinds = Object.entries(a.kinds || {}).sort((x, y) => y[1] - x[1]);
  const div = document.createElement('div');
  div.innerHTML = `
    <div class="anat-grid">
      ${a.valueDag > 0 ? `<div class="anat-box"><b>${a.valueDag.toLocaleString()}</b>unique proof DAG nodes</div>` : ''}
      <div class="anat-box"><b>${a.typeDag.toLocaleString()}</b>statement DAG nodes</div>
      <div class="anat-box"><b>${esc(treeFmt)}</b>unshared tree nodes</div>
      ${a.aux?.length ? `<div class="anat-box"><b>${a.aux.length}</b>hoisted auxiliaries</div>` : ''}
    </div>
    ${kinds.length ? `<div class="anat-tags">${kinds.map(([k, n]) => `<span class="anat-tag">${esc(k)}: ${n.toLocaleString()}</span>`).join('')}</div>` : ''}
    ${a.provedDeps?.length ? `<div class="anat-deps"><strong>Calls verified theorems:</strong> ${a.provedDeps.map(d => `<code>${esc(d)}</code>`).join(' ')}</div>` : ''}
    ${a.trustedDeps?.length ? `<div class="anat-deps"><strong>External lemmas (${a.trustedDeps.length}):</strong> ${a.trustedDeps.slice(0, 8).map(d => `<code>${esc(d)}</code>`).join(' ')}${a.trustedDeps.length > 8 ? ` +${a.trustedDeps.length - 8} more` : ''}</div>` : ''}
  `;
  return div;
}

function runInspectorQuery() {
  if (!pg) return;
  pg.select('verifier');
  const src = $('#queryInput').value;
  const outEl = $('#queryOut');
  outEl.innerHTML = '';
  const results = JSON.parse(pg.run(src));
  for (const r of results) {
    const card = document.createElement('div');
    card.className = `q-res ${r.status}`;
    const head = document.createElement('div');
    head.className = 'q-head';
    head.textContent = `${r.status === 'ok' ? '✓' : r.status === 'error' ? '✗' : '·'} ${r.head}`;
    card.append(head);
    if (r.anatomy) {
      card.append(renderAnatomy(r.anatomy));
    } else if (r.out) {
      const pre = document.createElement('pre');
      pre.textContent = r.out;
      card.append(pre);
    }
    outEl.append(card);
  }
}

// Search verified declarations
$('#declSearch').addEventListener('input', e => {
  const q = e.target.value.trim();
  const dd = $('#searchDropdown');
  if (!pg || !q) {
    dd.hidden = true;
    return;
  }
  pg.select('verifier');
  const hits = JSON.parse(pg.search(q, 25));
  if (!hits.length) {
    dd.hidden = true;
    return;
  }
  dd.innerHTML = '';
  for (const hit of hits) {
    const name = typeof hit === 'string' ? hit : hit.name;
    const btn = document.createElement('button');
    btn.className = 'sd-item';
    btn.innerHTML = `<strong>${esc(name)}</strong><span>inspect →</span>`;
    btn.onclick = () => {
      dd.hidden = true;
      $('#declSearch').value = name;
      $('#queryInput').value = `#anatomy ${name}\n#print axioms ${name}\n#print ${name}`;
      runInspectorQuery();
    };
    dd.append(btn);
  }
  dd.hidden = false;
});

document.addEventListener('click', e => {
  if (!e.target.closest('.insp-search-wrap')) $('#searchDropdown').hidden = true;
});

$('#runQueryBtn').addEventListener('click', runInspectorQuery);
$('#queryInput').addEventListener('keydown', e => {
  if (e.key === 'Enter' && (e.metaKey || e.ctrlKey)) {
    e.preventDefault();
    runInspectorQuery();
  }
});

// Drag & Drop + File Picker
const dz = $('#dropzone');
const fileInput = $('#fileInput');

dz.addEventListener('click', () => fileInput.click());
dz.addEventListener('keydown', e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); fileInput.click(); } });
dz.addEventListener('dragover', e => { e.preventDefault(); dz.classList.add('dragover'); });
dz.addEventListener('dragleave', () => dz.classList.remove('dragover'));
dz.addEventListener('drop', e => {
  e.preventDefault();
  dz.classList.remove('dragover');
  const file = e.dataTransfer?.files?.[0];
  if (file) verifyByteStream(file.stream(), { label: file.name, totalBytes: file.size });
});
fileInput.addEventListener('change', () => {
  const file = fileInput.files?.[0];
  if (file) verifyByteStream(file.stream(), { label: file.name, totalBytes: file.size });
  fileInput.value = '';
});

// Preset buttons
document.querySelectorAll('.preset-btn').forEach(btn => {
  btn.addEventListener('click', async () => {
    const spec = PRESETS[btn.dataset.preset];
    if (!spec || busy) return;
    await readyPromise;
    let res = null;
    for (const u of spec.urls) {
      const r = await fetch(assetUrl(u)).catch(() => null);
      if (r && r.ok) { res = r; break; }
    }
    if (!res) {
      $('#verifyReport').hidden = false;
      $('#reportBanner').className = 'report-banner fail';
      $('#reportBanner').textContent = `Could not fetch preset (${spec.urls[0]}). Run ./tutorial/serve.sh --build-only first.`;
      return;
    }
    const totalBytes = Number(res.headers.get('content-length')) || 0;
    await verifyByteStream(res.body, {
      label: spec.label,
      totalBytes,
      highlights: spec.highlights,
      defaultQuery: spec.defaultQuery,
    });
  });
});

const readyPromise = loadEngine();
