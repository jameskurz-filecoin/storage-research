/* Page behavior for the minimal Drop Guide: theme, progress, unified filter, lab tabs, briefings. */
(function () {
  "use strict";

  var THEME_KEY = "sr-theme";

  function $(selector, root) { return (root || document).querySelector(selector); }
  function $$(selector, root) {
    return Array.prototype.slice.call((root || document).querySelectorAll(selector));
  }

  function cleanText(value) {
    return (value || "").replace(/\s+/g, " ").trim();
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
        try { window.localStorage.setItem(THEME_KEY, next); } catch (error) { /* optional */ }
      });
    }
  }

  /* ---------- Reading progress & scroll-spy ---------- */

  function initScroll() {
    var bar = $("#reading-progress");
    var header = $("header");
    var queued = false;

    var navItems = $$("header .bar nav a").map(function (link) {
      var href = link.getAttribute("href") || "";
      var target = href.length > 1 && href.charAt(0) === "#"
        ? document.getElementById(href.slice(1))
        : null;
      return { link: link, target: target };
    }).filter(function (item) { return item.target; });

    if (bar && bar.tagName !== "PROGRESS") {
      bar.style.width = "100%";
      bar.style.transformOrigin = "0 50%";
    }

    function update() {
      queued = false;
      var range = document.documentElement.scrollHeight - window.innerHeight;
      var ratio = range > 0 ? Math.min(1, Math.max(0, window.scrollY / range)) : 0;
      if (bar) { bar.style.transform = "scaleX(" + ratio.toFixed(4) + ")"; }

      var headerHeight = header ? Math.min(header.offsetHeight, window.innerHeight * 0.4) : 0;
      var probe = headerHeight + window.innerHeight * 0.22;
      var atEnd = range > 0 && window.scrollY >= range - 2;
      var active = null;
      var activeTop = -Infinity;
      navItems.forEach(function (item) {
        var top = item.target.getBoundingClientRect().top;
        var reached = top <= probe || (atEnd && top < window.innerHeight);
        if (reached && top >= activeTop) {
          active = item;
          activeTop = top;
        }
      });
      navItems.forEach(function (item) {
        if (item === active) {
          item.link.setAttribute("aria-current", "true");
        } else {
          item.link.removeAttribute("aria-current");
        }
      });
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

  /* ---------- Unified 14-Paper Filter & Search ---------- */

  function initPaperFilter() {
    var cards = $$("#pillars .paper-card");
    var pillars = $$("#pillars .pillar");
    if (!cards.length) { return; }

    var state = { pillar: "", keyOnly: false, query: "" };
    var pillarBtns = $$("[data-filter='pillar'] button");
    var keyBtn = $("#filter-key");
    var search = $("#catalog-search");
    var count = $("#result-count");
    var reset = $("#reset-filters");
    var empty = $("#no-results");

    var cardText = cards.map(function (card) {
      return {
        node: card,
        pillar: card.dataset.pillar || "",
        flagship: card.dataset.flagship === "true",
        text: cleanText(card.textContent).toLowerCase()
      };
    });

    function update() {
      var words = state.query.split(" ").filter(Boolean);
      var shown = 0;

      cardText.forEach(function (item) {
        var okPillar = !state.pillar || item.pillar === state.pillar;
        var okKey = !state.keyOnly || item.flagship;
        var okQuery = words.every(function (w) { return item.text.indexOf(w) !== -1; });
        var visible = okPillar && okKey && okQuery;
        item.node.hidden = !visible;
        if (visible) { shown += 1; }
      });

      pillars.forEach(function (pillar) {
        var hasVisible = $$(".paper-card", pillar).some(function (c) { return !c.hidden; });
        pillar.hidden = !hasVisible;
      });

      pillarBtns.forEach(function (btn) {
        var val = btn.dataset.value === "all" ? "" : btn.dataset.value;
        btn.setAttribute("aria-pressed", String(val === state.pillar));
      });
      if (keyBtn) { keyBtn.setAttribute("aria-pressed", String(state.keyOnly)); }
      if (count) {
        count.textContent = shown === cards.length
          ? cards.length + " papers"
          : shown + " of " + cards.length + " papers";
      }
      if (empty) { empty.hidden = shown > 0; }
      if (reset) { reset.hidden = !(state.pillar || state.keyOnly || state.query); }
    }

    pillarBtns.forEach(function (btn) {
      btn.addEventListener("click", function () {
        var val = btn.dataset.value === "all" ? "" : btn.dataset.value;
        state.pillar = state.pillar === val ? "" : val;
        update();
      });
    });

    if (keyBtn) {
      keyBtn.addEventListener("click", function () {
        state.keyOnly = !state.keyOnly;
        update();
      });
    }

    if (search) {
      search.addEventListener("input", function () {
        state.query = cleanText(search.value).toLowerCase();
        update();
      });
    }

    if (reset) {
      reset.addEventListener("click", function () {
        state.pillar = "";
        state.keyOnly = false;
        state.query = "";
        if (search) { search.value = ""; }
        update();
        if (search) { search.focus(); }
      });
    }

    update();
  }

  /* ---------- Tabbed Interactive Labs ---------- */

  function initLabTabs() {
    var tabs = $$("[data-lab-tab]");
    var panels = $$("#labs figure.exhibit");
    if (!tabs.length || !panels.length) { return; }

    function activate(id, scrollIntoView) {
      var found = panels.some(function (p) { return p.id === id; });
      if (!found) { return; }
      tabs.forEach(function (tab) {
        var active = tab.dataset.labTab === id;
        tab.setAttribute("aria-selected", String(active));
      });
      panels.forEach(function (panel) {
        panel.hidden = panel.id !== id;
      });
      if (scrollIntoView) {
        var labs = $("#labs");
        if (labs) { labs.scrollIntoView({ behavior: "smooth", block: "start" }); }
      }
    }

    tabs.forEach(function (tab) {
      tab.addEventListener("click", function () {
        activate(tab.dataset.labTab, false);
      });
    });

    $$("[data-lab-jump]").forEach(function (link) {
      link.addEventListener("click", function (event) {
        event.preventDefault();
        activate(link.dataset.labJump, true);
      });
    });

    if (/^#lab-[1-4]$/.test(window.location.hash)) {
      activate(window.location.hash.slice(1), false);
    }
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
        toggle.textContent = playing ? "Pause" : "Play";
        toggle.setAttribute("aria-pressed", String(playing));
      }

      if (reduceMotion) {
        video.pause();
        video.removeAttribute("autoplay");
        if (toggle) {
          toggle.textContent = "Static";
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
    initPaperFilter();
    initLabTabs();
    initMediaPlates();
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", start);
  } else {
    start();
  }
})();
