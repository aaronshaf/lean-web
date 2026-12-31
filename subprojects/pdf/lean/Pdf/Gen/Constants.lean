namespace Pdf.Gen

/-- What a password that is too short is filled up with (7.6.4.3.2). -/
def passwordPadding : ByteArray := ⟨#[
  0x28, 0xbf, 0x4e, 0x5e, 0x4e, 0x75, 0x8a, 0x41, 0x64, 0x00, 0x4e, 0x56, 0xff, 0xfa, 0x01, 0x08,
  0x2e, 0x2e, 0x00, 0xb6, 0xd0, 0x68, 0x3e, 0x80, 0x2f, 0x0c, 0xa9, 0xfe, 0x64, 0x53, 0x69, 0x7a]⟩

/-- The fonts that every viewer has (9.6.2.2). -/
def standardFonts : List String := [
  "Courier", "Courier-Bold", "Courier-BoldOblique", "Courier-Oblique", "Helvetica",
  "Helvetica-Bold", "Helvetica-BoldOblique", "Helvetica-Oblique", "Symbol", "Times-Bold",
  "Times-BoldItalic", "Times-Italic", "Times-Roman", "ZapfDingbats"]

/-- The types that only the namespace for PDF 1.7 has (annex M), with what `n` is greater than. -/
def onlyInOlderNamespace : List (String × Option Nat) := [
  ("Art", none), ("BlockQuote", none), ("TOC", none), ("TOCI", none), ("Index", none), ("Private", none),
  ("Quote", none), ("Note", none), ("Reference", none), ("BibEntry", none), ("Code", none)]

/-- The types that only the namespace for PDF 2.0 has (annex M), with what `n` is greater than. -/
def onlyInNewerNamespace : List (String × Option Nat) := [
  ("DocumentFragment", none), ("Aside", none), ("Hn", some 6), ("Title", none), ("FENote", none), ("Sub", none),
  ("Em", none), ("Strong", none), ("Artifact", none)]

end Pdf.Gen
