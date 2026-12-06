# frozen_string_literal: true

# Make Kroki-rendered diagrams follow the Gruvbox light/dark theme.
#
# jekyll-kroki inlines the SVG returned by Kroki.  Dvisvgm (TikZ) paints
# everything with pure black and Mermaid ships a light default palette, so
# both are unreadable on the dark background.  Because the theme is switched
# at runtime, colours cannot be baked in at build time: this hook rewrites the
# paint values so they resolve through the CSS custom properties defined in
# _sass/_gruvbox.scss.
#
#   * black becomes `currentColor`, which makes TikZ diagrams inherit the
#     surrounding text colour (so they follow the theme automatically);
#   * Mermaid's default palette is replaced with var(--diagram-*) references;
#   * every diagram gets a `diagram` class, and its <pre> wrapper a
#     `diagram-block` class, so the stylesheet can style and centre it.
#
# It must run after jekyll-kroki has embedded the diagrams.  Plugins from
# _plugins are required before gem plugins, so the hook uses :low priority
# (Jekyll runs higher priority values first) to be scheduled last.
require "nokogiri"

module DiagramTheme
  PAINT_ATTRIBUTES = %w[fill stroke color stop-color flood-color].freeze

  BLACK = /\A(?:#000000|#000|black|rgb\(\s*0\s*,\s*0\s*,\s*0\s*\))\z/i

  # Keyed by downcased hex value.  Longer values must come first so that
  # `#333333` is replaced before its `#333` prefix is considered.
  MERMAID_PALETTE = [
    ["#333333", "var(--diagram-fg)"],
    ["#333",    "var(--diagram-fg)"],
    ["#ececff", "var(--diagram-node-bg)"],
    ["#9370db", "var(--diagram-node-border)"],
    ["#ffffde", "var(--diagram-cluster-bg)"],
    ["#aaaa33", "var(--diagram-cluster-border)"],
    ["#552222", "var(--diagram-error)"],
  ].freeze

  MERMAID_RGBA = [
    [/rgba\(\s*232\s*,\s*232\s*,\s*232\s*,\s*0?\.8\s*\)/i, "var(--diagram-label-bg)"],
    [/rgba\(\s*232\s*,\s*232\s*,\s*232\s*,\s*0?\.5\s*\)/i, "var(--diagram-label-bg)"],
  ].freeze

  # Mermaid output is identified by its accessibility metadata.
  MERMAID = lambda do |svg|
    svg["aria-roledescription"] || svg["class"].to_s.split.include?("flowchart") || svg["id"] == "container"
  end

  module_function

  # Rewrite the diagrams in a rendered page/post in place.
  def apply(doc)
    return unless doc.respond_to?(:output) && doc.output.is_a?(String)
    return unless doc.output.include?("<svg")

    parsed = Nokogiri::HTML(doc.output)
    diagrams = parsed.css("main svg").reject { |svg| svg.ancestors(".katex").any? }
    return if diagrams.empty?

    diagrams.each { |svg| process(svg) }
    doc.output = parsed.to_html
  end

  def process(svg)
    mermaid = MERMAID.call(svg)

    svg.traverse do |node|
      next unless node.element?

      PAINT_ATTRIBUTES.each do |attribute|
        value = node[attribute]
        node[attribute] = "currentColor" if value && value.match?(BLACK)
      end

      style = node["style"]
      node["style"] = rewrite(style, mermaid) if style
      node.content = rewrite(node.content, mermaid) if node.name == "style"
    end

    classes = svg["class"].to_s.split
    classes << "diagram"
    classes << "diagram-mermaid" if mermaid
    svg["class"] = classes.uniq.join(" ")

    parent = svg.parent
    return unless parent && parent.name == "pre"

    parent_classes = parent["class"].to_s.split
    parent_classes << "diagram-block"
    parent["class"] = parent_classes.uniq.join(" ")
  end

  # Replace colour literals in a fragment of CSS (a <style> body or the value
  # of an inline style attribute).
  def rewrite(css, mermaid)
    if mermaid
      MERMAID_RGBA.each { |pattern, replacement| css = css.gsub(pattern, replacement) }
      MERMAID_PALETTE.each do |colour, replacement|
        css = css.gsub(/#{Regexp.escape(colour)}(?![0-9a-f])/i, replacement)
      end
    end

    css
      .gsub(/#000000(?![0-9a-f])/i, "currentColor")
      .gsub(/#000(?![0-9a-f])/i, "currentColor")
  end
end

Jekyll::Hooks.register :site, :post_render, priority: :low do |site|
  (site.pages + site.documents).each do |doc|
    next unless doc.respond_to?(:output_ext) && doc.output_ext == ".html"

    DiagramTheme.apply(doc)
  end
end
