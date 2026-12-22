/* Page behavior for the Drop Guide: theme, progress, navigation, catalogue, drawer. */
(function () {
  "use strict";

  var THEME_KEY = "sr-theme";
  var papers = (window.DROP_GUIDE_DATA && window.DROP_GUIDE_DATA.papers) || [];

  /* ---------- Helpers ---------- */

  function $(selector, root) { return (root || document).querySelector(selector); }
  function $$(selector, root) {
    return Array.prototype.slice.call((root || document).querySelectorAll(selector));
  }

  function el(tag, className, text) {
    var node = document.createElement(tag);
    if (className) { node.className = className; }
    if (text !== undefined) { node.textContent = text; }
    return node;
  }

  function cleanText(value) {
    return (value || "").replace(/\s+/g, " ").trim();
  }

  // Sets both the attribute and the style, since page CSS may set display on the element.
  function setVisible(node, visible) {
    if (!node) { return; }
    node.hidden = !visible;
    node.style.display = visible ? "" : "none";
  }

  // Accepts "1", "01", "paper-01" or "#paper-01" and returns "01".
  function paperNumber(value) {
    var match = /(\d{1,2})/.exec(value || "");
    return match ? ("0" + match[1]).slice(-2) : null;
  }

  function findPaper(num) {
    return papers.filter(function (paper) { return paper.num === num; })[0] || null;
  }

  /* ---------- Theme ---------- */

  function initTheme() {
    var button = $("#theme");
    var root = document.documentElement;
    var stored = null;
    try { stored = window.localStorage.getItem(THEME_KEY); } catch (error) { stored = null; }

    function apply(theme) {
      var dark = theme === "dark";
      root.dataset.theme = theme;
      if (button) {
        // The text names the theme a click switches to.
        button.textContent = dark ? "Light" : "Dark";
        button.setAttribute("aria-pressed", String(dark));
      }
    }

    var systemDark = window.matchMedia("(prefers-color-scheme: dark)").matches;
    var initial = stored === "dark" || stored === "light"
      ? stored
      : (root.dataset.theme || (systemDark ? "dark" : "light"));
    apply(initial);

    if (button) {
      button.addEventListener("click", function () {
        var next = root.dataset.theme === "dark" ? "light" : "dark";
        apply(next);
        try { window.localStorage.setItem(THEME_KEY, next); } catch (error) { /* storage is optional */ }
      });
    }
  }

  /* ---------- Reading progress and scroll-spy ---------- */

  function initScroll() {
    var bar = $("#reading-progress");
    var header = $("header");
    var queued = false;

    var groups = ["header .bar nav a", "header .jumps a"].map(function (selector) {
      return $$(selector).map(function (link) {
        var href = link.getAttribute("href") || "";
        var target = href.length > 1 && href.charAt(0) === "#"
          ? document.getElementById(href.slice(1))
          : null;
        return { link: link, target: target };
      }).filter(function (item) { return item.target; });
    });

    if (bar && bar.tagName !== "PROGRESS") {
      bar.style.width = "100%";
      bar.style.transformOrigin = "0 50%";
    }

    function updateProgress(ratio) {
      if (!bar) { return; }
      if (bar.tagName === "PROGRESS") {
        bar.max = 1;
        bar.value = ratio;
      } else {
        bar.style.transform = "scaleX(" + ratio.toFixed(4) + ")";
      }
    }

    function updateSpy(atEnd) {
      var headerHeight = header ? Math.min(header.offsetHeight, window.innerHeight * 0.4) : 0;
      var probe = headerHeight + window.innerHeight * 0.2;
      groups.forEach(function (items) {
        var active = null;
        var activeTop = -Infinity;
        items.forEach(function (item) {
          var top = item.target.getBoundingClientRect().top;
          var reached = top <= probe || (atEnd && top < window.innerHeight);
          if (reached && top >= activeTop) {
            active = item;
            activeTop = top;
          }
        });
        items.forEach(function (item) {
          if (item === active) {
            item.link.setAttribute("aria-current", "true");
          } else {
            item.link.removeAttribute("aria-current");
          }
        });
      });
    }

    function update() {
      queued = false;
      var range = document.documentElement.scrollHeight - window.innerHeight;
      var ratio = range > 0 ? Math.min(1, Math.max(0, window.scrollY / range)) : 0;
      updateProgress(ratio);
      updateSpy(range > 0 && window.scrollY >= range - 2);
    }

    function queue() {
      if (!queued) {
        queued = true;
        window.requestAnimationFrame(update);
      }
    }

    window.addEventListener("scroll", queue, { passive: true });
    window.addEventListener("resize", queue);
    queue();
  }

  /* ---------- Mobile menu ---------- */

  function initMenu() {
    var menus = $$("header details");
    if (!menus.length) { return; }

    document.addEventListener("click", function (event) {
      menus.forEach(function (menu) {
        var insideLink = menu.contains(event.target) && event.target.closest("a");
        if (menu.open && (!menu.contains(event.target) || insideLink)) { menu.open = false; }
      });
    });

    document.addEventListener("keydown", function (event) {
      if (event.key !== "Escape") { return; }
      menus.forEach(function (menu) {
        if (!menu.open) { return; }
        var hadFocus = menu.contains(document.activeElement);
        menu.open = false;
        var summary = $("summary", menu);
        if (hadFocus && summary) { summary.focus(); }
      });
    });
  }

  /* ---------- Catalogue ---------- */

  var rows = {};
  var visiblePapers = papers.slice();

  function collectRows(directory) {
    $$("[data-paper], [id^='paper-'], [data-open-paper]", directory).forEach(function (node) {
      var num = paperNumber(node.dataset.paper || node.dataset.openPaper || node.id);
      if (num && !rows[num]) { rows[num] = node.closest("tr, li, article") || node; }
    });
  }

  // Uses the title in index.html for papers whose title is not confirmed in data.js.
  function adoptPageTitles() {
    papers.forEach(function (paper) {
      if (paper.titleVerified) { return; }
      var titleSelector = "[data-title], .paper-title, .title, h3, h4, th[scope='row']";
      var row = rows[paper.num];
      var section = document.getElementById("paper-" + paper.num);
      var candidates = [
        $("[data-paper-title='" + paper.num + "']"),
        row && $(titleSelector, row),
        section && $(titleSelector, section)
      ];
      candidates.some(function (node) {
        var text = node ? cleanText(node.dataset.title || node.textContent) : "";
        if (!text || /^\d+\.?$/.test(text)) { return false; }
        paper.title = text;
        return true;
      });
    });
  }

  function titleButton(paper) {
    var button = el("button", "catalog-title", paper.title);
    button.type = "button";
    button.dataset.openPaper = paper.num;
    return button;
  }

  function cellFor(paper, heading) {
    var cell = el("td");
    cell.dataset.label = heading;
    if (/title|paper|manuscript/i.test(heading)) {
      cell.appendChild(titleButton(paper));
      if (paper.headlineMetric) {
        cell.appendChild(el("p", "takeaway", paper.headlineMetric));
      }
    } else if (/pillar|area|theme/i.test(heading)) {
      cell.textContent = paper.pillar;
    } else if (/audience|reader|for/i.test(heading)) {
      cell.textContent = paper.audiences.join(", ");
    } else if (/status|access|tier/i.test(heading)) {
      var badge = el("span", paper.tierClass || (paper.zenodoUrl ? "tier-zenodo" : "tier-verifier"), paper.status);
      cell.appendChild(badge);
      var links = el("div");
      if (paper.zenodoUrl) {
        var z = el("a", "", "Zenodo v3");
        z.href = paper.zenodoUrl;
        z.target = "_blank";
        z.rel = "noopener";
        links.appendChild(z);
      }
      var gh = el("a", "", "GitHub");
      gh.href = paper.githubUrl;
      gh.target = "_blank";
      gh.rel = "noopener";
      links.appendChild(gh);
      var inspect = el("button", "", "Inspect");
      inspect.type = "button";
      inspect.dataset.openPaper = paper.num;
      links.appendChild(inspect);
      cell.appendChild(links);
    } else if (/page|length/i.test(heading)) {
      cell.textContent = paper.pages;
    } else if (/metric|result|headline|finding/i.test(heading)) {
      cell.className = "digits";
      cell.textContent = paper.headlineMetric;
    } else if (/^(no|num|#)/i.test(heading)) {
      cell.className = "digits";
      cell.textContent = paper.num;
    }
    return cell;
  }

  // Builds rows only when index.html does not already contain them.
  function renderRows(directory) {
    var body = $("tbody", directory);
    var headings = body
      ? $$("thead th", directory).map(function (th) { return cleanText(th.textContent); })
      : [];
    if (body && !headings.length) {
      headings = ["#", "Manuscript", "Pillar", "Audience", "Pages", "Status & Links"];
    }
    var list = body || $(".rows", directory) || directory.appendChild(el("div", "rows"));

    papers.forEach(function (paper) {
      var row = el(body ? "tr" : "article", paper.flagship ? "row is-flagship" : "row");
      row.dataset.paper = paper.num;
      row.dataset.pillar = paper.pillarId;
      if (paper.flagship) { row.dataset.flagship = "true"; }
      if (!document.getElementById("paper-" + paper.num)) { row.id = "paper-" + paper.num; }
      if (body) {
        headings.forEach(function (heading) { row.appendChild(cellFor(paper, heading)); });
      } else {
        var title = el("h3", "paper-title");
        title.appendChild(titleButton(paper));
        row.appendChild(el("span", "digits", paper.num));
        row.appendChild(title);
        row.appendChild(el("p", "quiet", [paper.pillar, paper.status, paper.pages].join(" · ")));
        if (paper.headlineMetric) { row.appendChild(el("p", "digits", paper.headlineMetric)); }
      }
      list.appendChild(row);
      rows[paper.num] = row;
    });
  }

  function initCatalogue() {
    var directory = $("#directory");
    if (!directory) {
      adoptPageTitles();
      return;
    }

    collectRows(directory);
    adoptPageTitles();
    if (!Object.keys(rows).length) { renderRows(directory); }

    // Rows without their own control still need a keyboard route to the drawer.
    Object.keys(rows).forEach(function (num) {
      var row = rows[num];
      if (!row.matches("a, button") && !$("a, button", row)) { row.tabIndex = 0; }
      row.addEventListener("keydown", function (event) {
        if (event.target === row && event.key === "Enter") { openDrawer(num); }
      });
    });

    var state = { pillar: "", audience: "", status: "", query: "" };
    var search = $("#catalog-search");
    var count = $("#result-count");
    var reset = $("#reset-filters");
    var controls = [];

    function normalize(value) {
      var text = cleanText(value).toLowerCase();
      return text === "all" || text.indexOf("all ") === 0 ? "" : text;
    }

    function controlValue(node) {
      if (node.dataset.value !== undefined) { return normalize(node.dataset.value); }
      if (node.hasAttribute("value")) { return normalize(node.getAttribute("value")); }
      return normalize(node.textContent);
    }

    // A filter may be a select, a radio or button, or a container holding either.
    function register(facet, node) {
      if (node.matches("select")) {
        node.addEventListener("change", function () {
          state[facet] = normalize(node.value);
          update();
        });
        controls.push(function () {
          $$("option", node).some(function (option) {
            var match = normalize(option.value) === state[facet];
            if (match) { option.selected = true; }
            return match;
          });
        });
      } else if (node.matches("input")) {
        node.addEventListener("change", function () {
          state[facet] = node.checked ? controlValue(node) : "";
          update();
        });
        controls.push(function () { node.checked = controlValue(node) === state[facet]; });
      } else if (node.matches("button")) {
        node.addEventListener("click", function () {
          var value = controlValue(node);
          state[facet] = state[facet] === value ? "" : value;
          update();
        });
        controls.push(function () {
          node.setAttribute("aria-pressed", String(controlValue(node) === state[facet]));
        });
      } else {
        $$("select, input, button", node).forEach(function (child) {
          if (!child.hasAttribute("data-filter")) { register(facet, child); }
        });
      }
    }

    function matches(paper) {
      var words = state.query.split(" ").filter(Boolean);
      var haystack = [
        paper.num, paper.title, paper.pillar, paper.audiences.join(" "), paper.status,
        paper.headlineMetric, paper.soWhat, paper.keyFindings.join(" "), paper.scope
      ].join(" ").toLowerCase();
      var pillarMatch = !state.pillar || paper.pillarId === state.pillar ||
        paper.pillar.toLowerCase() === state.pillar;
      var audienceMatch = !state.audience || paper.audiences.some(function (audience) {
        return audience.toLowerCase() === state.audience;
      });
      var statusMatch = !state.status || paper.status.toLowerCase() === state.status;
      return pillarMatch && audienceMatch && statusMatch && words.every(function (word) {
        return haystack.indexOf(word) !== -1;
      });
    }

    function update() {
      visiblePapers = papers.filter(matches);
      papers.forEach(function (paper) {
        setVisible(rows[paper.num], visiblePapers.indexOf(paper) !== -1);
      });
      controls.forEach(function (sync) { sync(); });
      if (count) {
        var total = papers.length;
        var shown = visiblePapers.length;
        count.textContent = shown === total
          ? total + " papers"
          : shown + " of " + total + " papers" + (shown ? "" : ". Try a broader search.");
      }
      setVisible(reset, Boolean(state.pillar || state.audience || state.status || state.query));
    }

    $$("[data-filter]").forEach(function (node) {
      var facet = node.dataset.filter;
      if (facet === "pillar" || facet === "audience" || facet === "status") { register(facet, node); }
    });

    if (search) {
      search.addEventListener("input", function () {
        state.query = cleanText(search.value).toLowerCase();
        update();
      });
      state.query = cleanText(search.value).toLowerCase();
    }

    if (reset) {
      reset.addEventListener("click", function () {
        state.pillar = state.audience = state.status = state.query = "";
        if (search) { search.value = ""; }
        update();
        if (search) { search.focus(); }
      });
    }

    update();
  }

  /* ---------- Drawer ---------- */

  var drawer = null;
  var parts = {};
  var currentNum = null;

  function buildDrawer() {
    drawer = $("#paper-drawer");
    if (!drawer) {
      drawer = el("dialog");
      drawer.id = "paper-drawer";
      document.body.appendChild(drawer);
    }
    drawer.textContent = "";

    function button(className, text, onClick) {
      var node = el("button", className, text);
      node.type = "button";
      node.addEventListener("click", onClick);
      return node;
    }

    function link(text) {
      var node = el("a", "drawer-link", text);
      node.target = "_blank";
      node.rel = "noopener noreferrer";
      return node;
    }

    function section(heading, content) {
      var node = el("section", "drawer-section");
      node.appendChild(el("h3", "", heading));
      node.appendChild(content);
      return node;
    }

    var head = el("div", "drawer-bar");
    parts.kicker = el("span", "");
    head.appendChild(parts.kicker);
    var closeBtn = button("drawer-close", "Close", function () { drawer.close(); });
    closeBtn.id = "drawer-close";
    head.appendChild(closeBtn);

    parts.body = el("div", "drawer-content");
    parts.meta = el("div", "paper-meta");
    parts.status = el("span", "status-ready");
    parts.pages = el("span", "");
    parts.audiences = el("span", "");
    parts.meta.appendChild(parts.status);
    parts.meta.appendChild(parts.pages);
    parts.meta.appendChild(parts.audiences);

    parts.title = el("h2", "drawer-title");
    parts.title.id = "drawer-title";
    parts.metric = el("p", "metric");
    parts.soWhat = el("p", "paper-sowhat");
    parts.findings = el("ul");
    parts.scope = el("p");
    parts.findingsSection = section("Key verified findings", parts.findings);
    parts.scopeSection = section("Scope", parts.scope);
    [
      parts.meta,
      parts.title,
      parts.metric,
      section("What breaks and why it matters", parts.soWhat),
      parts.findingsSection,
      parts.scopeSection
    ].forEach(function (node) { parts.body.appendChild(node); });

    var links = el("div", "paper-links");
    parts.zenodo = link("Zenodo v3 DOI");
    parts.github = link("GitHub repository");
    links.appendChild(parts.zenodo);
    links.appendChild(parts.github);
    parts.body.appendChild(links);

    var foot = el("div", "drawer-paging");
    parts.prev = button("drawer-prev", "Previous", function () { step(-1); });
    parts.position = el("span", "digits quiet");
    parts.next = button("drawer-next", "Next", function () { step(1); });
    [parts.prev, parts.position, parts.next].forEach(function (node) { foot.appendChild(node); });

    drawer.appendChild(head);
    drawer.appendChild(parts.body);
    drawer.appendChild(foot);
    drawer.setAttribute("aria-labelledby", parts.title.id);

    // A click on the backdrop targets the dialog but lands outside its box.
    drawer.addEventListener("click", function (event) {
      if (event.target !== drawer) { return; }
      var box = drawer.getBoundingClientRect();
      var inside = event.clientX >= box.left && event.clientX <= box.right &&
        event.clientY >= box.top && event.clientY <= box.bottom;
      if (!inside) { drawer.close(); }
    });
  }

  // Prev and Next follow the filtered list when the open paper is part of it.
  function sequence() {
    var filtered = visiblePapers.some(function (paper) { return paper.num === currentNum; });
    return filtered ? visiblePapers : papers;
  }

  function step(direction) {
    var list = sequence();
    var index = list.map(function (paper) { return paper.num; }).indexOf(currentNum);
    showPaper(list[(index + direction + list.length) % list.length]);
  }

  function showPaper(paper) {
    currentNum = paper.num;
    drawer.dataset.pillar = paper.pillarId;
    parts.kicker.textContent = "Paper " + paper.num + " · " + paper.pillar;
    parts.status.textContent = paper.status;
    parts.status.className = paper.tierClass || (paper.zenodoUrl ? "tier-zenodo" : "tier-verifier");
    parts.pages.textContent = paper.pages;
    parts.audiences.textContent = paper.audiences.join(" · ");
    parts.title.textContent = paper.title;
    parts.metric.textContent = paper.headlineMetric;
    setVisible(parts.metric, Boolean(paper.headlineMetric));
    parts.soWhat.textContent = paper.soWhat;

    parts.findings.textContent = "";
    paper.keyFindings.forEach(function (finding) {
      parts.findings.appendChild(el("li", "", finding));
    });
    setVisible(parts.findingsSection, paper.keyFindings.length > 0);
    parts.scope.textContent = paper.scope;
    setVisible(parts.scopeSection, Boolean(paper.scope));

    setVisible(parts.zenodo, Boolean(paper.zenodoUrl));
    if (paper.zenodoUrl) {
      parts.zenodo.href = paper.zenodoUrl;
    } else {
      parts.zenodo.removeAttribute("href");
    }
    parts.github.href = paper.githubUrl;

    var list = sequence();
    parts.position.textContent = (list.indexOf(paper) + 1) + " / " + list.length;
    parts.prev.disabled = parts.next.disabled = list.length < 2;
    drawer.scrollTop = 0;
    parts.body.scrollTop = 0;
  }

  function openDrawer(num) {
    var paper = findPaper(num);
    if (!paper || !drawer) { return; }
    showPaper(paper);
    if (!drawer.open) { drawer.showModal(); }
  }

  function initDrawer() {
    buildDrawer();

    document.addEventListener("click", function (event) {
      if (drawer.contains(event.target)) { return; }
      var opener = event.target.closest("[data-open-paper]");
      if (opener) {
        event.preventDefault();
        openDrawer(paperNumber(opener.dataset.openPaper));
        return;
      }
      if (event.target.closest("a, button, input, select, label, summary")) { return; }
      Object.keys(rows).some(function (num) {
        if (!rows[num].contains(event.target)) { return false; }
        openDrawer(num);
        return true;
      });
    });

    // Escape is handled by the dialog element itself.
    document.addEventListener("keydown", function (event) {
      if (!drawer.open || event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) { return; }
      if (event.key === "ArrowLeft" || event.key === "ArrowRight") {
        event.preventDefault();
        step(event.key === "ArrowLeft" ? -1 : 1);
      }
    });
  }

  /* ---------- Accessible motion briefings ---------- */

  function initMediaPlates() {
    var plates = $$("figure.media-plate");
    if (!plates.length) { return; }
    var reduceMotion = window.matchMedia && window.matchMedia("(prefers-reduced-motion: reduce)").matches;

    plates.forEach(function (plate) {
      var video = $("video", plate);
      var toggle = $(".media-toggle", plate);
      if (!video) { return; }

      function syncButton() {
        if (!toggle) { return; }
        var playing = !video.paused && !video.ended;
        toggle.textContent = playing ? "Pause briefing" : "Play briefing";
        toggle.setAttribute("aria-pressed", String(playing));
      }

      if (reduceMotion) {
        video.pause();
        video.removeAttribute("autoplay");
        if (toggle) {
          toggle.textContent = "Static poster (reduced motion)";
          toggle.disabled = true;
        }
        return;
      }

      if (toggle) {
        toggle.addEventListener("click", function () {
          if (video.paused || video.ended) {
            if (video.ended) { video.currentTime = 0; }
            video.play().catch(function () {});
          } else {
            video.pause();
          }
        });
      }
      video.addEventListener("play", syncButton);
      video.addEventListener("pause", syncButton);
      video.addEventListener("ended", syncButton);
      syncButton();
    });
  }

  /* ---------- Startup ---------- */

  function start() {
    initTheme();
    initScroll();
    initMenu();
    initMediaPlates();
    initCatalogue();
    initDrawer();
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", start);
  } else {
    start();
  }
})();
