# frozen_string_literal: true

# Keep kramdown out of the HTML that jektex generates.
#
# jektex 0.1.1 turns \(...\) and \[...\] inside a post's markdown *source*
# into KaTeX HTML in its documents/pages :pre_render hook, i.e. the rendered
# markup is fed back through kramdown. KaTeX renders \backslash as
#
#   <span class="mord">\</span>
#
# and kramdown reads that literal backslash as an escape for the following
# "<": the backslash vanishes and the closing tag shows up as text, so
# \(a\in A\backslash \{e\}\) prints "A</span>{e}" instead of "A \ {e}".
#
# Encoding such a backslash as &#92; keeps the character --- browsers decode
# character references, so the glyph is unchanged --- while kramdown has no
# backslash left to consume: it emits the decoded "\" and leaves the closing
# tag alone. Backslashes that are not followed by "<" are left as they are:
# kramdown only escapes ASCII punctuation, so the LaTeX source in the hidden
# MathML <annotation> (\begin, \tag, ...) stays readable as written.
#
# Only jektex's rendering entry point is wrapped, so author-written backslash
# escapes in prose are untouched, and the disk cache still stores the plain
# KaTeX output (already cached expressions are escaped on the way out).
# No-op when jektex is not loaded.
module JektexBackslashEscape
  def escape_method(type, expression, doc_path)
    super.gsub("\\<", "&#92;<")
  end
end

Jekyll::Hooks.register :site, :after_init do
  next unless defined?(KATEX)

  Object.prepend(JektexBackslashEscape) unless Object.include?(JektexBackslashEscape)
end
