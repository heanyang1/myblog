// Light/dark theme switching.
//
// This file is loaded synchronously from <head> so that `data-theme` is set
// before the first paint (no flash of the wrong theme).  The choice is stored
// in localStorage; until the reader picks a theme explicitly we follow the
// operating system preference and keep following it if it changes.
(function () {
  "use strict";

  var STORAGE_KEY = "theme";
  var root = document.documentElement;

  function systemTheme() {
    return window.matchMedia &&
      window.matchMedia("(prefers-color-scheme: dark)").matches
      ? "dark"
      : "light";
  }

  function storedTheme() {
    try {
      var value = window.localStorage.getItem(STORAGE_KEY);
      return value === "light" || value === "dark" ? value : null;
    } catch (e) {
      return null;
    }
  }

  function apply(theme) {
    root.setAttribute("data-theme", theme);

    var next = theme === "dark" ? "light" : "dark";
    var buttons = document.querySelectorAll("[data-theme-toggle]");
    for (var i = 0; i < buttons.length; i++) {
      buttons[i].setAttribute("aria-label", "Switch to " + next + " theme");
      buttons[i].setAttribute("title", "Switch to " + next + " theme");
      buttons[i].setAttribute(
        "aria-pressed",
        theme === "dark" ? "true" : "false"
      );
    }
  }

  function toggle() {
    var next = root.getAttribute("data-theme") === "dark" ? "light" : "dark";
    try {
      window.localStorage.setItem(STORAGE_KEY, next);
    } catch (e) {
      /* Private browsing: fall back to a session-only switch. */
    }
    apply(next);
  }

  // Set the theme as early as possible.
  apply(storedTheme() || systemTheme());

  function wireToggle() {
    var buttons = document.querySelectorAll("[data-theme-toggle]");
    for (var i = 0; i < buttons.length; i++) {
      buttons[i].addEventListener("click", toggle);
    }
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", function () {
      apply(root.getAttribute("data-theme") || systemTheme());
      wireToggle();
    });
  } else {
    wireToggle();
  }

  // Follow the system preference as long as no explicit choice was made.
  if (window.matchMedia) {
    var query = window.matchMedia("(prefers-color-scheme: dark)");
    var onSystemChange = function () {
      if (!storedTheme()) {
        apply(systemTheme());
      }
    };
    if (query.addEventListener) {
      query.addEventListener("change", onSystemChange);
    } else if (query.addListener) {
      query.addListener(onSystemChange);
    }
  }
})();
