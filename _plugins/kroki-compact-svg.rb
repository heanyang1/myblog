# frozen_string_literal: true

# Stop jekyll-kroki from pretty-printing the SVG it embeds.
#
# jekyll-kroki serialises the SVG returned by Kroki with Nokogiri's
# `to_xml`, whose default options enable FORMAT (pretty-printing).  The
# inserted indentation is harmless for regular SVG elements, but mermaid
# renders node labels as HTML inside `<foreignObject>`, and mermaid's
# wrapper `<div>` uses `white-space: break-spaces`.  There, every
# inserted newline and indent run becomes a rendered blank line, which
# pushes the actual text far below the fixed-height `foreignObject`;
# the label is clipped and the diagram appears without any text.
#
# Serialising with AS_XML (no FORMAT) keeps the label markup on a single
# line, exactly as Kroki returned it.
require "nokogiri"

module KrokiCompactSvg
  # Same as Jekyll::Kroki.sanitise_diagram, minus the pretty-printing.
  def sanitise_diagram(diagram_svg)
    parsed_svg = Nokogiri::XML(diagram_svg)
    parsed_svg.xpath('//*[name()="script"]').each(&:remove)
    save_options = Nokogiri::XML::Node::SaveOptions::AS_XML |
                   Nokogiri::XML::Node::SaveOptions::NO_DECLARATION
    parsed_svg.to_xml(save_with: save_options)
  end
end

Jekyll::Kroki.singleton_class.prepend(KrokiCompactSvg)
