# frozen_string_literal: true

# Fix for jektex mutating Jekyll's site config and thereby wiping the disk
# caches on every build.
#
# jektex's `after_init` hook appends the glob of its own cache directory to
# the `ignore` array in `site.config["jektex"]` (in place). Jekyll computes
# `config.inspect` inside `Jekyll::Cache.clear_if_config_changed`, which runs
# twice per build -- once in `Site#initialize` (before jektex mutates the
# config) and once in `Site#process` (after). The two fingerprints therefore
# never match, and Jekyll deletes the whole `.jekyll-cache/Jekyll/Cache` tree
# on every single build, forcing kramdown to re-convert every post.
#
# This hook runs last and assigns a fresh array without jektex's runtime
# addition, keeping the fingerprint identical across both checks. jektex's
# internal ignore list still holds the appended pattern (its behaviour is
# unchanged); the pattern was a no-op anyway since it is matched against
# `page.relative_path`, which never starts with `.jekyll-cache/`.
Jekyll::Hooks.register :site, :after_init, priority: :low do |site|
  jektex = site.config["jektex"]
  next unless jektex.is_a?(Hash)

  ignore = jektex["ignore"]
  next unless ignore.is_a?(Array)

  cache_dir = jektex["cache_dir"] || ".jekyll-cache"
  runtime_entry = "#{cache_dir}/*"
  jektex["ignore"] = ignore.reject { |entry| entry.to_s == runtime_entry }
end
