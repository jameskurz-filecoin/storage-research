/* Interactive SVG exhibits for the Drop Guide. No dependencies. */
(function () {
  "use strict";

  var SVG_NS = "http://www.w3.org/2000/svg";
  var compactQuery = window.matchMedia("screen and (max-width: 768px)");
  var redraws = [];

  /* ---------- Fallback styles ----------
   * Zero-specificity rules placed first in <head>, so any page style wins. */

  function addFallbackStyles() {
    var style = document.createElement("style");
    style.textContent = [
      ":where(.exhibit .plot svg){display:block;width:100%;height:auto}",
      ":where(.exhibit svg text){font-size:13px;fill:currentColor}",
      ":where(.exhibit svg .digits){font-family:ui-monospace,Menlo,Consolas,monospace;font-variant-numeric:tabular-nums}",
      ":where(.exhibit svg .quiet){opacity:.72}",
      ":where(.exhibit svg .guide){stroke:currentColor;stroke-opacity:.15}",
      ":where(.exhibit svg .axis){stroke:currentColor;stroke-opacity:.55}",
      ":where(.exhibit svg .series){stroke:var(--accent,#2f7f86);stroke-width:2.5}",
      ":where(.exhibit svg .vector){stroke:var(--accent-2,#6f7fc4);stroke-width:2}",
      ":where(.exhibit svg .reference){stroke:currentColor;stroke-opacity:.6;stroke-width:1.5}",
      ":where(.exhibit svg .threshold){stroke:var(--rust,#b9572e);stroke-width:2}",
      ":where(.exhibit svg .point){fill:var(--accent,#2f7f86)}",
      ":where(.exhibit .choice){display:flex;flex-wrap:wrap;gap:.4rem;align-items:center}",
      ":where(.exhibit .slider){display:flex;flex-wrap:wrap;gap:.6rem;align-items:center}"
    ].join("\n");
    document.head.insertBefore(style, document.head.firstChild);
  }

  /* ---------- Small helpers ---------- */

  function el(tag, className, text) {
    var node = document.createElement(tag);
    if (className) { node.className = className; }
    if (text !== undefined) { node.textContent = text; }
    return node;
  }

  function svgNode(tag, attrs, style) {
    var node = document.createElementNS(SVG_NS, tag);
    Object.keys(attrs || {}).forEach(function (key) {
      node.setAttribute(key, attrs[key]);
    });
    Object.keys(style || {}).forEach(function (key) {
      node.style.setProperty(key, style[key]);
    });
    return node;
  }

  function fixed(value, digits) {
    return value.toLocaleString("en-US", {
      minimumFractionDigits: digits,
      maximumFractionDigits: digits
    });
  }

  function times(ratio) {
    return fixed(ratio, ratio >= 20 ? 0 : 1) + "x";
  }

  function clamp(value, low, high) {
    return Math.min(high, Math.max(low, value));
  }

  // Round tick values covering 0 to at least max.
  function niceTicks(max, target) {
    var raw = max / target;
    var power = Math.pow(10, Math.floor(Math.log10(raw)));
    var step = [1, 2, 2.5, 5, 10].map(function (m) { return m * power; })
      .filter(function (s) { return s >= raw * 0.999; })[0];
    var ticks = [];
    var count = Math.ceil(max / step - 1e-9);
    for (var i = 0; i <= count; i += 1) { ticks.push(i * step); }
    return ticks;
  }

  // Fills a readout. Strings become text, single-item arrays become bold text.
  function say(host, parts) {
    if (!host) { return; }
    host.textContent = "";
    parts.forEach(function (part) {
      host.appendChild(Array.isArray(part)
        ? el("strong", "", part[0])
        : document.createTextNode(part));
    });
  }

  /* ---------- Controls ---------- */

  function choice(host, label, options, initial, onChange) {
    var group = el("fieldset", "choice");
    group.appendChild(el("legend", "", label));
    var seg = el("div", "seg");
    seg.setAttribute("role", "group");
    seg.setAttribute("aria-label", label);
    var buttons = options.map(function (option) {
      var button = el("button", "", option.label);
      button.type = "button";
      button.setAttribute("aria-pressed", String(option.value === initial));
      button.addEventListener("click", function () {
        buttons.forEach(function (other) {
          other.setAttribute("aria-pressed", String(other === button));
        });
        onChange(option.value);
      });
      seg.appendChild(button);
      return button;
    });
    group.appendChild(seg);
    host.appendChild(group);
    return group;
  }

  function slider(host, label, config, onInput) {
    var wrap = el("label", "range");
    var input = el("input");
    var output = el("output", "digits");
    input.type = "range";
    input.min = config.min;
    input.max = config.max;
    input.step = config.step;
    input.value = config.value;

    function show() {
      var text = config.format(Number(input.value));
      output.textContent = text;
      input.setAttribute("aria-valuetext", text);
    }

    input.addEventListener("input", function () {
      show();
      onInput(Number(input.value));
    });
    wrap.appendChild(el("span", "label", label));
    wrap.appendChild(input);
    wrap.appendChild(output);
    host.appendChild(wrap);
    show();
    return wrap;
  }

  /* ---------- SVG stage ----------
   * Bars and shaded zones are thick strokes, so the stroke colors of the shared
   * classes apply to them. Text is queued and added last, above every line. */

  function createStage(width, height, label) {
    var svg = svgNode("svg", {
      viewBox: "0 0 " + width + " " + height,
      role: "img",
      "aria-label": label
    });
    var labels = [];

    function add(tag, attrs, style) {
      svg.appendChild(svgNode(tag, attrs, style));
    }

    return {
      line: function (x1, y1, x2, y2, className, style) {
        add("line", { x1: x1, y1: y1, x2: x2, y2: y2, "class": className }, style);
      },
      block: function (x, y, w, h, className, opacity) {
        add("line", {
          x1: x, y1: y + h / 2, x2: x + w, y2: y + h / 2, "class": className
        }, {
          "stroke-width": h + "px",
          "stroke-dasharray": "none",
          "stroke-linecap": "butt",
          "stroke-opacity": String(opacity === undefined ? 1 : opacity),
          "vector-effect": "none"
        });
      },
      path: function (points, className, style) {
        var d = points.map(function (p, i) {
          return (i ? "L" : "M") + p[0].toFixed(2) + " " + p[1].toFixed(2);
        }).join(" ");
        var merged = { fill: "none", "stroke-linejoin": "round" };
        Object.keys(style || {}).forEach(function (key) { merged[key] = style[key]; });
        add("path", { d: d, "class": className }, merged);
      },
      dot: function (x, y, r) {
        add("circle", { cx: x, cy: y, r: r, "class": "point" });
      },
      ring: function (x, y, r, className, strokeWidth) {
        add("circle", { cx: x, cy: y, r: r, "class": className }, {
          fill: "none",
          "stroke-width": strokeWidth + "px",
          "stroke-dasharray": "none",
          "stroke-opacity": "1"
        });
      },
      text: function (x, y, value, className, anchor) {
        var node = svgNode("text", {
          x: x, y: y, "class": className || "", "text-anchor": anchor || "start"
        });
        node.textContent = value;
        labels.push(node);
      },
      mount: function (host) {
        labels.forEach(function (node) { svg.appendChild(node); });
        host.textContent = "";
        host.appendChild(svg);
      }
    };
  }

  // Keeps labels that follow a moving line inside the plot.
  function edgeAnchor(x, left, right, reach) {
    if (x - reach < left) { return "start"; }
    if (x + reach > right) { return "end"; }
    return "middle";
  }

  function mountLab(selector, setup) {
    var figure = document.querySelector(selector);
    if (!figure) { return; }
    var controls = figure.querySelector(".controls");
    var plot = figure.querySelector(".plot");
    var readout = figure.querySelector(".readout");
    if (!controls || !plot) { return; }
    controls.textContent = "";
    if (readout && !readout.hasAttribute("aria-live")) {
      readout.setAttribute("aria-live", "polite");
    }
    var draw = setup(controls, plot, readout);
    redraws.push(draw);
    draw();
  }

  /* ---------- Shared horizontal bar chart (Labs 1 and 2) ----------
   * rows: { label, short, value, display, kind, note, opacity } */

  function drawBars(plot, config) {
    var compact = compactQuery.matches;
    var width = compact ? 340 : 1040;
    var top = config.marker ? (compact ? 34 : 40) : (compact ? 12 : 16);
    var rowHeight = compact ? (config.hasNotes ? 56 : 46) : (config.hasNotes ? 60 : 50);
    var bottom = top + config.rows.length * rowHeight;
    var height = bottom + 50;
    var x0 = compact ? 12 : 330;
    var x1 = compact ? 312 : 930;
    var stage = createStage(width, height, config.ariaLabel);
    var ticks = compact ? config.compactTicks : config.ticks;
    var max = ticks[ticks.length - 1];

    function x(value) { return x0 + (value / max) * (x1 - x0); }

    ticks.forEach(function (tick) {
      stage.line(x(tick), top, x(tick), bottom, "guide");
      stage.text(x(tick), bottom + 18, config.tickFormat(tick), "digits quiet", "middle");
    });

    config.rows.forEach(function (row, index) {
      var y = top + index * rowHeight;
      var barWidth = Math.max(2, x(row.value) - x0);
      if (compact) {
        stage.text(x0, y + 16, row.short || row.label, "");
        stage.text(328, y + 16, row.display, "digits", "end");
        stage.block(x0, y + 22, barWidth, 12, row.kind, row.opacity);
        if (row.note) { stage.text(x0, y + 48, row.note, "quiet"); }
      } else {
        stage.text(x0 - 14, y + 23, row.label, "", "end");
        stage.block(x0, y + 8, barWidth, 22, row.kind, row.opacity);
        stage.text(x0 + barWidth + 10, y + 24, row.display, "digits");
        if (row.note) { stage.text(x0 + 2, y + 47, row.note, "quiet"); }
      }
    });

    stage.line(x0, top, x0, bottom, "axis");
    if (config.marker) {
      stage.line(x(config.marker.value), top - 8, x(config.marker.value), bottom, "threshold",
        { "stroke-dasharray": "6 5" });
      stage.text(x(config.marker.value), top - 16,
        compact ? config.marker.short : config.marker.label, "", "middle");
    }
    stage.text(x0, bottom + 40, config.axisTitle, "quiet");
    stage.mount(plot);
  }

  /* ---------- Lab 1: repair time ---------- */

  var MEASURED_RTT = 104.6;

  // Latency is wire + rounds * RTT, fitted to the normalized HTTP/1.1 measurements at 104.6 ms RTT.
  var WAN_SCHEMES = [
    { id: "full", label: "Full-symbol 1-GET (64.0 MiB)", short: "Full-symbol 1-GET (64 MiB)", kind: "reference",
      c8: { wire: 308.8, rounds: 1 }, c1: { wire: 308.8, rounds: 1 } },
    { id: "rs", label: "Trace RS(20,16) 1-GET (42.5 MiB)", short: "Trace RS 1-GET (42.5 MiB)", kind: "series",
      c8: { wire: 207.6, rounds: 1 }, c1: { wire: 207.6, rounds: 1 } },
    { id: "norm", label: "Trace Norm-One 60b P1 1-GET (32.0 MiB)", short: "Norm-One P1 1-GET (32 MiB)", kind: "series",
      c8: { wire: 156.7, rounds: 1 }, c1: { wire: 156.7, rounds: 1 } },
    { id: "balanced", label: "Balanced Clay 17-GET (16.0 MiB, 3 batches)", short: "Balanced Clay 17-GET (16 MiB)", kind: "vector",
      c8: { wire: 4.6, rounds: 3 }, c1: { wire: 72.7, rounds: 17 } },
    { id: "clay64", label: "Lexicographic Clay 64-GET (16.0 MiB, 8 batches)", short: "Lex. Clay 64-GET (16 MiB)", kind: "reference",
      c8: { wire: 85.0, rounds: 8 }, c1: { wire: 39.6, rounds: 64 } },
    { id: "clay256", label: "Unoptimized Clay 256-GET (16.0 MiB)", short: "Unopt. Clay 256-GET (16 MiB)", kind: "reference",
      c8: { wire: 40.5, rounds: 32.5 }, c1: { wire: 60, rounds: 256 } }
  ];

  var LOCAL_SCHEMES = [
    { id: "balanced", label: "Balanced Clay 17-run (16 MiB)", kind: "vector", nvme: 3.57, hdd: 186 },
    { id: "norm", label: "Trace 1-seek full shard (64 MiB)", kind: "series", nvme: 6.79, hdd: 275 },
    { id: "clay64", label: "Lexicographic Clay 64-run (16 MiB)", short: "Lex. Clay 64-run (16 MiB)", kind: "reference", nvme: 7.15, hdd: 515 },
    { id: "clay256", label: "Unoptimized Clay 256-run (16 MiB)", short: "Unopt. Clay 256-run (16 MiB)", kind: "reference", nvme: 23.72, hdd: 1855 }
  ];

  mountLabWhenReady("#lab-1", function (controls, plot, readout) {
    var state = { mode: "c8", rtt: 104.6 };
    var rttControl;

    choice(controls, "Read path", [
      { value: "c8", label: "Live WAN HTTP (c=8)" },
      { value: "c1", label: "Live WAN HTTP (c=1)" },
      { value: "nvme", label: "Local NVMe QD=1" },
      { value: "hdd", label: "Local HDD Model" }
    ], state.mode, function (value) {
      state.mode = value;
      draw();
    });

    rttControl = slider(controls, "Cross-region RTT", {
      min: 20, max: 200, step: 0.2, value: state.rtt,
      format: function (v) { return fixed(v, 1) + " ms"; }
    }, function (value) {
      state.rtt = value;
      draw();
    });

    function draw() {
      var wan = state.mode === "c8" || state.mode === "c1";
      var digits = wan ? 1 : (state.mode === "nvme" ? 2 : 0);
      var byId = {};
      rttControl.hidden = !wan;
      rttControl.style.display = wan ? "" : "none";

      var rows = (wan ? WAN_SCHEMES : LOCAL_SCHEMES).map(function (scheme) {
        var model = scheme[state.mode];
        var value = wan ? model.wire + model.rounds * state.rtt : model;
        byId[scheme.id] = value;
        return {
          label: scheme.label,
          short: scheme.short,
          value: value,
          display: fixed(value, digits) + " ms",
          kind: scheme.kind,
          opacity: scheme.kind === "reference" ? 0.45 : 1
        };
      });
      var max = Math.max.apply(null, rows.map(function (row) { return row.value; }));

      drawBars(plot, {
        rows: rows,
        ticks: niceTicks(max, 5),
        compactTicks: niceTicks(max, 3),
        tickFormat: function (v) { return v.toLocaleString("en-US"); },
        axisTitle: "Repair time, 64 MiB shard (ms)",
        ariaLabel: "Repair time by scheme. " + rows.map(function (row) {
          return row.label + ": " + row.display;
        }).join("; ") + "."
      });

      if (wan) { sayWan(byId); } else { sayLocal(byId, digits); }
    }

    function sayWan(ms) {
      var rttFactor = state.rtt / MEASURED_RTT;
      var norm = WAN_SCHEMES[2].c8;
      var balanced = WAN_SCHEMES[3].c8;
      var crossover = (norm.wire - balanced.wire) / (balanced.rounds - norm.rounds);
      say(readout, [
        ["Norm-one trace repair: " + fixed(ms.norm, 1) + " ms"],
        ", " + times(ms.clay64 / ms.norm) + " faster than 64-GET Clay and " +
          times(ms.clay256 / ms.norm) + " faster than 256-GET Clay. ",
        ["Balanced 17-GET Clay: " + fixed(ms.balanced, 1) + " ms"],
        ", " + times(ms.clay64 / ms.balanced) + " and " + times(ms.clay256 / ms.balanced) + " faster. ",
        state.mode === "c8"
          ? "Balanced Clay leads below about " + fixed(crossover, 0) +
            " ms RTT because it reads half as much data. Above that, its extra rounds cost more than the bytes it saves. "
          : "With one request in flight, every GET pays a full round trip, so read count decides the result. ",
        "Bars are modeled as wire time plus rounds times RTT, fitted to live measurements at 104.6 ms (this setting is " +
          fixed(rttFactor, 2) + "x that link)."
      ]);
    }

    function sayLocal(ms, digits) {
      say(readout, [
        ["Balanced 17-run Clay: " + fixed(ms.balanced, digits) + " ms"],
        ", " + times(ms.clay64 / ms.balanced) + " faster than the 64-run layout and " +
          times(ms.clay256 / ms.balanced) + " faster than the 256-run layout, for the same 16 MiB. ",
        ["Trace repair: " + fixed(ms.norm, digits) + " ms"],
        " with one seek. It reads the full 64 MiB shard locally, so its advantage is on the network rather than on the drive.",
        state.mode === "hdd" ? " Hard-drive times are modeled." : ""
      ]);
    }

    return draw;
  });

  /* ---------- Lab 2: durability ---------- */

  var TEXTBOOK = { label: "Textbook i.i.d. RS(14,10)", value: 15.47, kind: "reference", note: "independent-failure baseline" };
  var TARGET = { label: "Common 11-Nine Benchmark", value: 11, kind: "reference" };

  var DURABILITY = {
    backblaze: {
      local: {
        rows: [
          { label: "Direct Telemetry ~95% Benchmark", value: 4.24, kind: "reference", note: "~4.24 nines (52,302 nominal stripe-years)" },
          { label: "Sturm-Certified Mixture (m=2)", value: 5.24, kind: "series", note: "local-pod pair dispersion" },
          { label: "5-Failure Virtual Placement", value: 5.97, kind: "vector", note: "same-pod RS(14,10) tail" },
          { label: "Monotone Extrapolation", value: 7.77, kind: "threshold", note: "+1.80 nines above 5-failure tail" },
          TEXTBOOK
        ],
        gap: 1.80,
        lead: "Inside a single pod on the public Backblaze Drive Stats dataset, monotone extrapolation projects 7.77 nines while virtual-placement 5-failure RS(14,10) tail durability is 5.97 nines (+1.80 nines difference)."
      },
      fleet: {
        rows: [
          { label: "Direct Telemetry ~95% Benchmark", value: 4.24, kind: "reference" },
          { label: "Sturm-Certified Mixture (m=2)", value: 6.06, kind: "series" },
          { label: "Sturm-Certified Mixture (m=3)", value: 9.78, kind: "series" },
          { label: "Cross-Pod Diverse m=4 Ceiling", value: 12.06, kind: "vector", note: "12.06 point-moment (11.93 bootstrap-conservative)" },
          TEXTBOOK
        ],
        gap: 3.41,
        lead: "Spreading RS(14,10) stripes across pods lifts Sturm-certified durability to 12.06 nines (above the 11.0-nine benchmark), compared with 15.47 nines under an independent-failure model."
      }
    },
    alibaba: {
      local: {
        rows: [
          { label: "Sturm-Certified Mixture (m=2)", value: 5.43, kind: "series", note: "public FAST '21 SSD dataset" },
          { label: "5-Failure Rack-Level Tail", value: 6.54, kind: "vector", note: "measured pair correlation" },
          { label: "Monotone Extrapolation", value: 8.07, kind: "threshold", note: "+1.53 nines above empirical tail" },
          TARGET,
          TEXTBOOK
        ],
        gap: 1.53,
        lead: "Within local racks on the public Alibaba FAST '21 enterprise SSD dataset, measured pair correlations are incompatible with standard gamma > 6 mixing classes, and monotone extrapolation overstates the RS(14,10) five-failure tail by 1.53 nines."
      },
      fleet: {
        rows: [
          { label: "Sturm-Certified Mixture (m=2)", value: 5.43, kind: "series" },
          { label: "Sturm-Certified Mixture (m=3)", value: 8.07, kind: "series" },
          { label: "Fleet Monotone Extrapolation", value: 9.6, kind: "threshold", note: "+1.53 nines above m=3 bound" },
          TARGET,
          TEXTBOOK
        ],
        gap: 1.53,
        lead: "Across the public FAST '21 SSD telemetry, monotone extrapolation projects 9.60 nines while exact rational Sturm mixtures certify 5.43 (m=2) to 8.07 (m=3) nines on the RS(14,10) model."
      }
    }
  };

  mountLabWhenReady("#lab-2", function (controls, plot, readout) {
    var state = { fleet: "backblaze", scope: "local" };

    choice(controls, "Public dataset", [
      { value: "backblaze", label: "Backblaze Drive Stats (267.4M drive-days)" },
      { value: "alibaba", label: "Alibaba FAST '21 SSDs (965,495 drives)" }
    ], state.fleet, function (value) {
      state.fleet = value;
      draw();
    });

    choice(controls, "Placement scope", [
      { value: "local", label: "Local Fault Domain (Pod / Rack)" },
      { value: "fleet", label: "Cross-Domain / Fleet-Wide" }
    ], state.scope, function (value) {
      state.scope = value;
      draw();
    });

    function draw() {
      var view = DURABILITY[state.fleet][state.scope];
      var rows = view.rows.map(function (row) {
        return {
          label: row.label,
          value: row.value,
          display: fixed(row.value, 2),
          kind: row.kind,
          note: row.note,
          opacity: row.kind === "reference" ? 0.45 : 1
        };
      });
      drawBars(plot, {
        rows: rows,
        hasNotes: true,
        ticks: [0, 2, 4, 6, 8, 10, 12, 14, 16],
        compactTicks: [0, 4, 8, 12, 16],
        tickFormat: String,
        axisTitle: "Annual durability in nines on RS(14,10) model (higher is more durable)",
        marker: {
          value: 11,
          label: "11.0-nine benchmark",
          short: "11.0 nines"
        },
        ariaLabel: "Durability in nines on RS(14,10) model against an 11.0-nine benchmark. " + rows.map(function (row) {
          return row.label + ": " + row.display;
        }).join("; ") + "."
      });

      say(readout, [
        [view.lead],
        " Measured local-domain pair correlations are incompatible with standard gamma > 6 mixing classes, " +
          "so every nine beyond direct observation depends on explicit structural assumptions and cross-domain placement."
      ]);
    }

    return draw;
  });

  /* ---------- Lab 3: prefix-cache collapse ---------- */

  var CACHE = { total: 288, perRequest: 5, k: 10, c: 0.16384, hitMax: 0.85 };

  function throughput(m, m0) {
    var hit = CACHE.hitMax * m / (m + m0);
    return 1 / (CACHE.k / (CACHE.total - m) + CACHE.c * (1 - hit));
  }

  // Bisection for throughput(m) = rate on an interval where throughput is monotone.
  function solveCache(rate, m0, low, high) {
    var rising = throughput(high, m0) > throughput(low, m0);
    for (var i = 0; i < 60; i += 1) {
      var mid = (low + high) / 2;
      if ((throughput(mid, m0) < rate) === rising) { low = mid; } else { high = mid; }
    }
    return (low + high) / 2;
  }

  // The peak has a closed form: setting the derivative of throughput to zero gives
  // (total - M) / (M + M0) = sqrt(K / (c * hitMax * M0)).
  function describePolicy(label, m0) {
    var r = Math.sqrt(CACHE.k / (CACHE.c * CACHE.hitMax * m0));
    var foldM = Math.max(0, (CACHE.total - r * m0) / (1 + r));
    var cap = Math.floor((CACHE.total - foldM) / CACHE.perRequest);
    var floor = CACHE.total - CACHE.perRequest * cap;
    return {
      label: label,
      m0: m0,
      foldM: foldM,
      foldRate: throughput(foldM, m0),
      cap: cap,
      floor: floor,
      capRate: throughput(floor, m0)
    };
  }

  var POLICIES = {
    lru: describePolicy("LRU", 72),
    lfu: describePolicy("LFU-Oracle", 36),
    belady: describePolicy("Belady", 24)
  };
  var LOW_RATE = throughput(0, 72);

  mountLabWhenReady("#lab-3", function (controls, plot, readout) {
    var state = { policy: "lru", capped: false, rate: 6.5 };

    choice(controls, "Eviction policy", [
      { value: "lru", label: "LRU (Baseline, M0=72 GB)" },
      { value: "lfu", label: "LFU-Oracle (M0=36 GB)" },
      { value: "belady", label: "Belady / MIN (M0=24 GB)" }
    ], state.policy, function (value) {
      state.policy = value;
      draw();
    });

    choice(controls, "Admission control", [
      { value: false, label: "Uncontrolled (No Cap)" },
      { value: true, label: "Static Concurrency Cap N*" }
    ], state.capped, function (value) {
      state.capped = value;
      draw();
    });

    slider(controls, "Arrival rate (req/s)", {
      min: 3.5, max: 10, step: 0.1, value: state.rate,
      format: function (v) { return fixed(v, 1) + " req/s"; }
    }, function (value) {
      state.rate = value;
      draw();
    });

    function draw() {
      var policy = POLICIES[state.policy];
      var compact = compactQuery.matches;
      var width = compact ? 340 : 1040;
      var height = compact ? 390 : 540;
      var left = compact ? 38 : 70;
      var right = width - (compact ? 12 : 30);
      var top = compact ? 62 : 72;
      var bottom = height - (compact ? 48 : 56);
      var minRate = 3;
      var maxRate = 10.5;
      var rate = state.rate;
      var healthyLimit = state.capped ? policy.capRate : policy.foldRate;
      var healthy = rate <= healthyLimit;
      var healthyM = healthy
        ? solveCache(rate, policy.m0, policy.foldM, CACHE.total - 0.1)
        : null;
      var canCollapse = !state.capped && rate > LOW_RATE;
      var stage = createStage(width, height,
        "Prefix cache size against arrival rate for " + policy.label +
        (state.capped ? " with a concurrency cap of " + policy.cap : " without a cap") +
        ", at " + fixed(rate, 1) + " requests per second.");

      function x(value) { return left + (value - minRate) / (maxRate - minRate) * (right - left); }
      function y(m) { return bottom - m / CACHE.total * (bottom - top); }
      function curve(from, to) {
        var points = [];
        for (var i = 0; i <= 120; i += 1) {
          var m = from + (to - from) * i / 120;
          points.push([x(throughput(m, policy.m0)), y(m)]);
        }
        return points;
      }

      // Shaded region: collapse zone, or the area the cap rules out.
      if (state.capped) {
        stage.block(left, y(policy.floor), right - left, bottom - y(policy.floor), "reference", 0.08);
      } else {
        stage.block(x(LOW_RATE), top, x(policy.foldRate) - x(LOW_RATE), bottom - top, "threshold", 0.12);
      }

      [0, 72, 144, 216, 288].forEach(function (m) {
        stage.line(left, y(m), right, y(m), "guide");
        stage.text(left - 8, y(m) + 4, String(m), "digits quiet", "end");
      });
      [3, 4, 5, 6, 7, 8, 9, 10].forEach(function (tick) {
        stage.line(x(tick), top, x(tick), bottom, "guide");
        stage.text(x(tick), bottom + 18, String(tick), "digits quiet", "middle");
      });
      stage.line(left, bottom, right, bottom, "axis");
      stage.line(left, top, left, bottom, "axis");
      stage.text(4, 14, compact ? "Prefix cache M (GB)" : "Resident prefix cache M (GB)", "quiet");
      stage.text(right, bottom + 38, "Arrival rate λ (req/s)", "quiet", "end");

      // Stable branch, ending at the fold or at the reserved floor.
      var topM = solveCache(minRate, policy.m0, policy.foldM, CACHE.total - 0.1);
      var endM = state.capped ? policy.floor : policy.foldM;
      stage.path(curve(topM, endM), "series", { "stroke-dasharray": "none" });
      var labelM = solveCache(3.2, policy.m0, policy.foldM, CACHE.total - 0.1);
      stage.text(x(3.2), y(labelM) + (compact ? 28 : 34), compact ? "Stable" : "Healthy branch (stable)", "");

      if (state.capped) {
        stage.line(left, y(policy.floor), right, y(policy.floor), "vector", { "stroke-dasharray": "none" });
        stage.text(left + 8, y(policy.floor) - 9, compact
          ? "Floor " + policy.floor + " GB, N* = " + policy.cap
          : "Reserved cache floor: " + policy.floor + " GB (N* = " + policy.cap + ")", "");
        stage.dot(x(policy.capRate), y(policy.floor), 4);
        stage.text(x(policy.capRate) - 6, y(policy.floor) + 20,
          "Cap limit " + fixed(policy.capRate, 2) + (compact ? "" : " req/s"), "digits", "end");
        stage.text(left + 8, y(policy.floor / 2) + 12,
          compact ? "Ruled out by the cap" : "Collapsed and unstable states ruled out by the cap", "quiet");
      } else {
        var midM = policy.foldM * 0.35;
        stage.path(curve(0, policy.foldM), "series", { "stroke-dasharray": "7 6" });
        stage.text(x(throughput(midM, policy.m0)) + 14, y(midM) + 4,
          compact ? "Unstable" : "Separatrix (unstable)", "");
        stage.line(x(LOW_RATE), y(0), x(maxRate), y(0), "threshold",
          { "stroke-width": "4px", "stroke-dasharray": "none" });
        stage.text(right - 4, y(0) - 9, compact ? "Collapsed" : "Collapsed state, M = 0", "", "end");
        stage.dot(x(policy.foldRate), y(policy.foldM), 4);
        stage.text(x(policy.foldRate) - 14, y(policy.foldM) + 4, compact
          ? "Fold " + fixed(policy.foldRate, 2)
          : "Fold: " + fixed(policy.foldRate, 2) + " req/s at " + fixed(policy.foldM, 1) + " GB",
        "digits", "end");
        stage.text((x(LOW_RATE) + x(policy.foldRate)) / 2, top - 28, compact
          ? "Bistable " + fixed(LOW_RATE, 2) + " to " + fixed(policy.foldRate, 2)
          : "Bistable collapse zone: " + fixed(LOW_RATE, 2) + " to " + fixed(policy.foldRate, 2) + " req/s",
        "", "middle");
      }

      // Selected arrival rate and its equilibria.
      stage.line(x(rate), top, x(rate), bottom, "axis", { "stroke-width": "1px" });
      stage.text(x(rate), top - 8, "λ = " + fixed(rate, 1), "digits",
        edgeAnchor(x(rate), left, right, 34));
      if (healthy) {
        stage.dot(x(rate), y(healthyM), 6);
      } else if (state.capped) {
        stage.dot(x(rate), y(policy.floor), 6);
      }
      if (canCollapse) {
        if (healthy) {
          stage.ring(x(rate), y(solveCache(rate, policy.m0, 0, policy.foldM)), 5, "reference", 2);
        }
        stage.ring(x(rate), y(0), 3, "threshold", 6);
      }
      stage.mount(plot);
      sayStatus(policy, healthy, healthyM);
    }

    function sayStatus(policy, healthy, healthyM) {
      var rate = fixed(state.rate, 1) + " req/s";
      var low = fixed(LOW_RATE, 2);
      var parts;

      if (state.capped && healthy) {
        parts = [["Cap-Protected."],
          " At " + rate + " the cache settles at " + fixed(healthyM, 0) + " GB. Capping active requests at " +
          policy.cap + " reserves " + policy.floor + " GB for the cache, so the collapsed state cannot occur (0/48 simulated cap trials collapsed, 0% shed, 0.060% analytical baseline cost). "];
      } else if (state.capped) {
        parts = [["Overloaded, but Cap-Protected."],
          " " + rate + " is above the " + fixed(policy.capRate, 2) + " req/s the capped server can sustain, so requests queue. " +
          "The cache holds at " + policy.floor + " GB and throughput does not collapse. "];
      } else if (state.rate <= LOW_RATE) {
        parts = [["Safe."],
          " At " + rate + " the cache settles at " + fixed(healthyM, 0) + " GB. Even an empty cache sustains " + low +
          " req/s, so the server recovers from any disturbance. "];
      } else if (healthy) {
        parts = [["Bistable: at risk of sudden collapse."],
          " At " + rate + " the server can run with " + fixed(healthyM, 0) + " GB of cache, but a burst that pushes the cache below the dashed line drops it to zero and throughput to " +
          low + " req/s. "];
      } else {
        parts = [["Overloaded."],
          " " + rate + " is past the fold at " + fixed(policy.foldRate, 2) + " req/s. No healthy state exists, so the cache empties and throughput falls to " +
          low + " req/s. "];
      }

      parts.push("Under " + policy.label + " the fold is at " + fixed(policy.foldRate, 2) + " req/s. ");
      parts.push(["Eviction Paradox: "]);
      parts.push("the bistable zone is " + ["lru", "lfu", "belady"].map(function (key) {
        return fixed(POLICIES[key].foldRate - LOW_RATE, 2) + " req/s wide under " + POLICIES[key].label;
      }).join(", ") + ". Better eviction raises the peak but not the collapsed rate, so there is further to fall.");
      say(readout, parts);
    }

    return draw;
  });

  /* ---------- Lab 4: FDP streams and write amplification ---------- */

  var KNOTS = [1, 2, 4, 8, 16];

  var WORKLOADS = {
    exp: {
      label: "Exponential(1)", critical: 2,
      noHint: { 7: 7.82, 14: 4.25, 28: 2.48 },
      table: {
        7: [1.6710, 1.5506, 1.4006, 1.2294, 1.0687],
        14: [1.5598, 1.4093, 1.2369, 1.0739, 1.0000],
        28: [1.4255, 1.2511, 1.0841, 1.0004, 1.0000]
      }
    },
    pareto2: {
      label: "Pareto(2.0)", critical: 2, noHint: null,
      table: {
        7: [1.4752, 1.3233, 1.1744, 1.0596, 1.0063],
        14: [1.3512, 1.1944, 1.0701, 1.0088, 1.0000],
        28: [1.2314, 1.0911, 1.0149, 1.0001, 1.0000]
      }
    },
    pareto15: {
      label: "Pareto(1.5)", critical: 4, noHint: null,
      table: {
        7: [1.4694, 1.3214, 1.1797, 1.0707, 1.0139],
        14: [1.3512, 1.2002, 1.0814, 1.0172, 1.0007],
        28: [1.2386, 1.1029, 1.0244, 1.0014, 1.0000]
      }
    }
  };

  // Monotone cubic interpolation in log2(S). It passes through every table value and
  // reaches 1.00 at the critical stream count when that lies beyond the table.
  function interpolator(values, critical) {
    var xs = KNOTS.map(function (s) { return Math.log2(s); });
    var ys = values.slice();
    if (critical > KNOTS[KNOTS.length - 1]) {
      xs.push(Math.log2(critical));
      ys.push(1);
    }
    var last = xs.length - 1;
    var h = [];
    var delta = [];
    var slope = [];
    var i;
    for (i = 0; i < last; i += 1) {
      h.push(xs[i + 1] - xs[i]);
      delta.push((ys[i + 1] - ys[i]) / h[i]);
    }
    slope[0] = delta[0];
    slope[last] = 0;
    for (i = 1; i < last; i += 1) {
      if (delta[i - 1] * delta[i] <= 0) {
        slope[i] = 0;
      } else {
        var w1 = 2 * h[i] + h[i - 1];
        var w2 = h[i] + 2 * h[i - 1];
        slope[i] = (w1 + w2) / (w1 / delta[i - 1] + w2 / delta[i]);
      }
    }
    return function (streams) {
      var p = Math.log2(streams);
      if (p >= xs[last]) { return ys[last]; }
      var j = 0;
      while (j < last - 1 && p >= xs[j + 1]) { j += 1; }
      var t = (p - xs[j]) / h[j];
      var t2 = t * t;
      var t3 = t2 * t;
      return (2 * t3 - 3 * t2 + 1) * ys[j] +
        (t3 - 2 * t2 + t) * h[j] * slope[j] +
        (3 * t2 - 2 * t3) * ys[j + 1] +
        (t3 - t2) * h[j] * slope[j + 1];
    };
  }

  mountLabWhenReady("#lab-4", function (controls, plot, readout) {
    var state = { workload: "exp", op: 7, streams: 8 };

    choice(controls, "Workload lifetime", [
      { value: "exp", label: "Exponential(1)" },
      { value: "pareto2", label: "Pareto(2.0)" },
      { value: "pareto15", label: "Pareto(1.5)" }
    ], state.workload, function (value) {
      state.workload = value;
      draw();
    });

    choice(controls, "Over-provisioning", [
      { value: 7, label: "7% OP (Enterprise)" },
      { value: 14, label: "14% OP" },
      { value: 28, label: "28% OP" }
    ], state.op, function (value) {
      state.op = value;
      draw();
    });

    slider(controls, "Active FDP streams (S)", {
      min: 1, max: 32, step: 1, value: state.streams,
      format: function (v) { return v + (v === 1 ? " stream" : " streams"); }
    }, function (value) {
      state.streams = value;
      draw();
    });

    function draw() {
      var workload = WORKLOADS[state.workload];
      var values = workload.table[state.op];
      var critical = workload.critical / (state.op / 100);
      var amplification = interpolator(values, critical);
      var current = amplification(state.streams);
      var noHint = workload.noHint ? workload.noHint[state.op] : null;
      var compact = compactQuery.matches;
      var width = compact ? 340 : 1040;
      var height = compact ? 380 : 500;
      var left = compact ? 44 : 70;
      var right = width - (compact ? 14 : 30);
      var top = compact ? 62 : 72;
      var bottom = height - (compact ? 48 : 56);
      var ceiling = 2.2;
      var stage = createStage(width, height,
        "Write amplification against stream count for " + workload.label + " at " + state.op +
        "% over-provisioning. At " + state.streams + " streams the hinted oracle is " + fixed(current, 4) + "x.");

      function x(streams) { return left + Math.log2(streams) / 6 * (right - left); }
      function y(value) { return bottom - (value - 1) / (ceiling - 1) * (bottom - top); }

      [1, 1.2, 1.4, 1.6, 1.8, 2, 2.2].forEach(function (value) {
        stage.line(left, y(value), right, y(value), "guide");
        stage.text(left - 8, y(value) + 4, fixed(value, 1) + "x", "digits quiet", "end");
      });
      [1, 2, 4, 8, 16, 32, 64].forEach(function (streams) {
        stage.line(x(streams), top, x(streams), bottom, "guide");
        stage.text(x(streams), bottom + 18, String(streams), "digits quiet", "middle");
      });

      // No-hint reference: off scale for Exponential(1), a range for Pareto.
      if (noHint) {
        stage.line(left, top, right, top, "reference", { "stroke-dasharray": "8 5" });
        stage.text(left + 10, top + 20, compact
          ? "↑ No hints: " + fixed(noHint, 2) + "x at every S"
          : "↑ No hints, fixed roles: flat at " + fixed(noHint, 2) + "x for every S (above this chart)", "");
      } else {
        stage.block(left, top, right - left, y(1.7) - top, "reference", 0.1);
        stage.line(left, y(1.7), right, y(1.7), "reference", { "stroke-dasharray": "8 5" });
        stage.text(left + 10, top + 20, compact
          ? "No hints: flat, about 1.7x to 3.5x"
          : "No hints, fixed roles: flat in S, about 1.7x to 3.5x across Pareto settings", "");
      }

      stage.line(left, bottom, right, bottom, "axis");
      stage.line(left, top, left, bottom, "axis");
      stage.text(4, 14, "Write amplification", "quiet");
      stage.text(right, bottom + 38, "FDP streams S (log scale)", "quiet", "end");

      stage.line(x(critical), top, x(critical), bottom, "threshold", { "stroke-dasharray": "6 5" });
      stage.text(x(critical), top - 28, "S_c = " + fixed(critical, 2), "digits",
        edgeAnchor(x(critical), left, right, 50));

      var points = [];
      for (var i = 0; i <= 180; i += 1) {
        var streams = Math.pow(2, 6 * i / 180);
        points.push([x(streams), y(amplification(streams))]);
      }
      stage.path(points, "series", { "stroke-dasharray": "none" });
      KNOTS.forEach(function (knot, index) {
        stage.ring(x(knot), y(values[index]), 3, "series", 2);
      });
      stage.text(x(3) + 10, y(amplification(3)) - 12,
        compact ? "Oracle + hints" : "Oracle with arrival hints (1 + Q_S)", "");

      stage.line(x(state.streams), top, x(state.streams), bottom, "axis", { "stroke-width": "1px" });
      stage.dot(x(state.streams), y(current), 6);
      stage.text(x(state.streams), top - 8, "S = " + state.streams + ": " + fixed(current, 3) + "x", "digits",
        edgeAnchor(x(state.streams), left, right, 56));
      stage.mount(plot);

      var exact = KNOTS.indexOf(state.streams) !== -1;
      var below = state.streams < critical;
      say(readout, [
        ["Oracle write amplification at S = " + state.streams + ": " + fixed(current, 4) + "x"],
        exact ? " (certified table value). "
          : (state.streams > 16 && !below ? " (past the critical count). " : " (interpolated between certified values). "),
        "The critical stream count is " + workload.critical + "/rho = " + fixed(critical, 2) + ", so this setting is ",
        [below ? "sub-critical (S < S_c)" : "super-critical (S >= S_c)"],
        below ? ": more hinted streams still reduce wear. "
          : ": hinted wear is already at or very near 1.00x, and more streams add nothing. ",
        ["Without arrival lifetime hints, adding more NVMe FDP streams cannot lower asymptotic wear. "],
        noHint
          ? "For this memoryless workload it stays at " + fixed(noHint, 2) + "x at every stream count."
          : "For Pareto workloads it levels off above the oracle curve, at about 1.7x to 3.5x depending on the setting."
      ]);
    }

    return draw;
  });

  /* ---------- Startup ---------- */

  // Labs are declared above and mounted once the document has been parsed.
  function mountLabWhenReady(selector, setup) {
    if (document.readyState === "loading") {
      document.addEventListener("DOMContentLoaded", function () { mountLab(selector, setup); });
    } else {
      mountLab(selector, setup);
    }
  }

  addFallbackStyles();
  compactQuery.addEventListener("change", function () {
    redraws.forEach(function (draw) { draw(); });
  });
})();
