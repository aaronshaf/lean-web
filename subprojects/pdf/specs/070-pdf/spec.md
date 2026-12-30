**ID**: `070-pdf` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: pdf · **Builds on**: spec 060, spec 061, spec 062, spec 063, spec 064, spec 065, spec 066, spec 020, spec 023

# PDF

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Browsers show PDF documents themselves: Chromium with PDFium, Firefox with pdf.js, and HTML's `navigator.pdfViewerEnabled` says whether a browser can. This sub-project formalizes PDF as those viewers read it: the file and its objects, decryption, the stream filters with their decoders, the fonts, the content streams interpreted into a display list that spec 065 draws, annotations and forms with their appearances, and what a viewer shows; checked against PDFium and pdf.js under each browser's profile. It is standalone (spec 060 FR2): it uses nothing of JavaScript, and reuses the Unicode, compression, cryptography, fonts, raster and images sub-projects.

## Scope

Each text at the version a version set pins (spec 003 FR7, FR12), under its own license (spec 003 FR14):

- **PDF:** ISO 32000-2:2020 (PDF 2.0) with its corrections as the PDF Association gives them out in the text itself (Errata Collection 3), and what extends it: ISO/TS 32001 to ISO/TS 32005, the PDF Association's Application Notes 001 to 003, PDF Declarations and Well-Tagged PDF 1.0. Anybody can get them free of charge at `pdfa.org/sponsored-standards`, and each copy of the ISO's texts names whoever got it. So the hash of what all copies have in common is pinned, whoever builds `Pdf` gets their own copy, nothing here has their words (spec 003 FR14), and they are cited by clause and table. Nothing that they define comes from another source (DEC-4). A file of an earlier version is read as this text says of it, which names the version that each entry came with.
- **The Arlington PDF Model** (the PDF Association, Apache-2.0): the same objects, keys, types and versions as data, by other readers of the text. It is a comparison, and no source (FR21, DEC-4).
- **The decoders PDF adds:** CCITT Group 3 and 4 fax (ITU-T T.4 and T.6), JBIG2 (ITU-T T.88), JPEG 2000 Part 1 (ITU-T T.800, the edition of 2019: DEC-5) with its conformance codestreams (ITU-T T.803), each free to read from ITU-T and cited by clause, with what they define generated from the pinned text when the project is built (spec 060 FR12); the Type 1 font format (Adobe's published specification) and its CFF and CID-keyed forms; Adobe's predefined CMaps (`cmap-resources`, BSD-3-Clause), as data.
- **What it reuses:** spec 062 for FlateDecode and LZWDecode, spec 063 for the security handlers' MD5, RC4, AES and SHA-2, spec 064 for TrueType, OpenType and CFF fonts, spec 065 for paths, rasterization, compositing and ICC color, spec 066 for DCTDecode's JPEG, and spec 061 for text.
- **The browser side:** HTML's PDF viewer support (`navigator.pdfViewerEnabled`, the PDF entries of `navigator.plugins` and `navigator.mimeTypes`, spec 020 FR10), documents of type `application/pdf` or `text/pdf` shown in a navigable or in `iframe`, `embed` and `object` (spec 020 FR21, FR23), the error an `img` gives for a PDF (spec 023 FR9), and the fragment identifiers of RFC 8118 §3.

## Terms

- **Viewer**: the program a browser uses to show PDF: PDFium in Chromium's full browser (its headless shell has none, spec 004 FR19), pdf.js in Firefox, and whatever a WebKit profile has, as found by running it (FR17).
- **Display list**: what interpreting a page's content gives: paths, glyphs and images with their transforms, colors, clips, groups and blend modes, in order, which spec 065 draws.
- **Repair**: what a viewer does with a file whose structure is broken (a cross-reference table that is wrong or missing, a stream whose length is wrong), which no text defines and each viewer does its own way.

## Requirements

### The file

- **FR1 — Syntax and structure.** The reader MUST parse every construct of ISO 32000-2's clause 7: the lexical conventions and every object type (booleans, numbers with their limits, literal and hexadecimal strings with their escapes, names with `#` escapes, arrays, dictionaries, streams with `Length`, `Filter`, `DecodeParms` and external files, null, indirect objects and references); the file structure (header, body, cross-reference tables, trailer, `startxref`, `%%EOF`); cross-reference streams and object streams; hybrid-reference files; incremental updates with their chains of `Prev`; and linearization with its hint tables, each in every version that readers accept.
- **FR2 — The document.** The document catalog, the page tree with inherited attributes, page boundaries (`MediaBox`, `CropBox`, `BleedBox`, `TrimBox`, `ArtBox`), `Rotate` and `UserUnit`, name trees and number trees, file specifications and embedded files, page labels, metadata (the `Info` dictionary and XMP streams), and the document's version as its header and catalog give it, MUST be read as clause 7 says, with the types and constraints of its tables checked for every object read (FR3).
- **FR3 — The model as data.** Every table of ISO 32000-2 that has the entries of a dictionary (306 tables with 1,712 entries, nearly all of one form) MUST be read by one reader, with the corrections made where the text marks them, and the reader's typed objects generated from it: every object with its keys, types, required keys, possible values and the versions that have them, so that no object kind is written by hand. The reader MUST print back what it read, word for word, find every letter and every correction of the file in what it read, and count what of a cell it can say only as prose: a term says all that a sentence does, or the sentence stays one, by a number that its words give. The other tables that are data (operators, flags, character sets, hint tables, structure types) are read the same way. What a file has that these tables refuse is reported as the viewer of each profile treats it (ignored, repaired or refused, FR17).
- **FR4 — Repair.** What each profile's viewer does with a broken file MUST be that viewer's, found by running it on generated broken files (FR16): reconstructing the cross-reference table by scanning for objects, a wrong `Length`, a missing `endstream` or `endobj`, a trailer that is missing or wrong, an object number used twice, and offsets that point elsewhere. The standards profile MUST refuse what the text refuses.

### Streams, encryption, functions

- **FR5 — Filters.** Every standard filter MUST decode exactly, with every parameter of its `DecodeParms` and chained filters in order: ASCIIHexDecode; ASCII85Decode; LZWDecode and FlateDecode through spec 062, with `EarlyChange` and the TIFF and PNG predictors (`Predictor`, `Colors`, `BitsPerComponent`, `Columns`); RunLengthDecode; CCITTFaxDecode, whose code tables and modes are those of T.4 and T.6, read from their tables (`K` for Group 3 one- and two-dimensional and Group 4, `EndOfLine`, `EncodedByteAlign`, `Columns`, `Rows`, `EndOfBlock`, `BlackIs1`, `DamagedRowsBeforeError`); JBIG2Decode (FR6); DCTDecode through spec 066, with `ColorTransform`; JPXDecode (FR7); and Crypt. In the profiles whose viewer has it, BrotliDecode too, through spec 062: ISO 32000-2 has no such filter, so it is a departure of these viewers (`docs/disagreements.md`, spec 004 FR26), and in the standards profile it is an unknown name. An encoded stream that is damaged MUST end as each profile's viewer ends it: the output so far and an error by name.
- **FR6 — JBIG2.** The decoder MUST implement ITU-T T.88's decoding procedures, all of them, with the tables (the arithmetic decoder's probabilities, the templates, the standard Huffman tables, the fields of each segment) generated from the text, and each procedure that the text gives as a flow chart written from the figure with its number beside it: segment headers and their references, `JBIG2Globals`, generic regions with arithmetic (with typical prediction, every template and the extended one of 12 pixels, 6.2.5) and MMR coding, generic refinement regions, symbol dictionaries and text regions with arithmetic and Huffman coding (the standard tables and custom ones), refinement in both, pattern dictionaries and halftone regions, page information with its default pixel and combination operators, end of stripe, and the color extension: generic and text regions in color and the color palettes (6.2.7, 6.8 and 7.4.16).
- **FR7 — JPEG 2000.** The decoder MUST implement ITU-T T.800's decoding exactly, all of it, with its tables and formulas generated from the text and each flow chart written from its figure as in FR6: the codestream's markers, tiles and tile-parts, progression orders, precincts and code-blocks; tier-2 packet decoding; tier-1 EBCOT decoding with its coding passes and modes (bypass, reset, termination, vertical causal, segmentation symbols); dequantization; the reversible 5/3 and irreversible 9/7 inverse wavelet transforms; the reversible and irreversible component transforms; regions of interest by max-shift; the JP2 file format's boxes where PDF embeds a JP2 file (with its color specification, which PDF's `ColorSpace` overrides); and `SMaskInData`. The 9/7 path's arithmetic MUST be each profile's viewer's, pinned (FR17).
- **FR8 — Encryption.** The standard security handler MUST be implemented for revisions 2 to 6 (clause 7.6: algorithms 1 to 13, with 2.A and 2.B; RC4 keys of 40 to 128 bits, AES-128 and AES-256 in CBC mode with their IVs; crypt filters with `Identity`, `V2` and `AESV2`/`AESV3`; `EncryptMetadata`; the user and owner passwords, the empty user password first, and the permissions), with spec 063's algorithms, RC4 included (spec 063 DEC-3 then names PDF as what reaches it). What ISO/TS 32003 and ISO/TS 32004 add MUST be there too: AES-GCM with its own versions of the handler, and the code that says whether a document was changed. The standards profile does both, and in each other profile such a file ends as its viewer ends it. A password is the user's choice. The public-key security handler MUST be refused by name until a profile's viewer is found to open such files.
- **FR9 — Functions.** PDF's functions MUST be computed exactly as clause 7.10 says: sampled functions (type 0) with their interpolation and `Order`, exponential interpolation (type 2), stitching (type 3), and PostScript calculator functions (type 4) with every operator, their stack and their limits, total within a budget (FR15).

### Fonts and text

- **FR10 — Fonts.** Every font type MUST be read and its glyphs drawn through spec 064 and spec 065: Type 1 (embedded `FontFile`, with eexec decryption, charstrings with every operator, `seac`, flex and hint replacement, and hints as each profile's viewer applies them), Type 1C and CFF (`FontFile3`), CID-keyed CFF, the multiple master fonts of Type 1 (`MMType1`) with their axes, TrueType and OpenType (`FontFile2`, `FontFile3` with `OpenType`), Type 3 (glyphs as content streams, FR12), and CIDFontType0 and CIDFontType2 with `CIDToGIDMap`, `W`, `W2`, `DW` and `DW2`. Encodings (`StandardEncoding`, `MacRomanEncoding`, `WinAnsiEncoding`, `MacExpertEncoding`, the font's built-in one, and `Differences`), the predefined CMaps from Adobe's data and embedded CMaps with `usecmap`, and `ToUnicode` MUST be applied as clause 9 says.
- **FR11 — Fonts that are not embedded.** The fourteen standard fonts and every font a file names without embedding it MUST be substituted as each profile's viewer substitutes them (PDFium's built-in fonts and its system font lookup in Chromium, pdf.js's standard font data and its substitution tables in Firefox), pinned with the viewer, with the widths of the font's dictionary governing the advance where the text says so. PDFium falls back on two multiple master fonts of its own and moves their axes to the width that the file asks for.

### Content and rendering

- **FR12 — Content streams.** Every operator of clause 8 and clause 9 MUST be interpreted into the display list: the graphics state (`q`, `Q`, `cm`, `w`, `J`, `j`, `M`, `d`, `ri`, `i`, `gs` with every key of `ExtGState`), path construction and painting with both fill rules, clipping, text objects and text state (`BT`, `ET`, `Tc`, `Tw`, `Tz`, `TL`, `Tf`, `Tr` with every rendering mode including clipping ones, `Ts`), text positioning and showing (`Td`, `TD`, `Tm`, `T*`, `Tj`, `TJ`, `'`, `"`), Type 3 glyph operators (`d0`, `d1`), color operators for every color space, shading (`sh`), external objects (`Do` with form XObjects and image XObjects, and PostScript XObjects ignored as the text says), inline images (`BI`, `ID`, `EI`) with their abbreviations, marked content (`BMC`, `BDC`, `EMC`, `MP`, `DP`) with optional content, and compatibility sections (`BX`, `EX`). An operator that a profile's viewer ignores or refuses in a given state MUST be treated so in that profile.
- **FR13 — Color, patterns, images and transparency.** These MUST be computed as clauses 8 and 11 say, through spec 065: color spaces `DeviceGray`, `DeviceRGB`, `DeviceCMYK`, `CalGray`, `CalRGB`, `Lab`, `ICCBased`, `Indexed`, `Pattern`, `Separation` and `DeviceN` with their tint transforms (FR9) and `NChannel` attributes, and default color spaces; tiling patterns (colored and uncolored) and shading patterns; the seven shading types (function-based, axial, radial with extension, free-form and lattice-form Gouraud-shaded triangle meshes, Coons and tensor-product patch meshes); images with `Decode` arrays, `Interpolate`, stencil masks, color-key masks, `SMask` and `Matte`, at every bit depth; transparency groups (isolated, knockout), all sixteen blend modes, soft masks by luminosity and alpha with backdrops and transfer functions, constant alpha and alpha source; overprint and its simulation as each profile's viewer does it; rendering intents; and halftones, transfer functions and black generation as each profile's viewer applies them on a screen.
- **FR14 — Rendering.** A page MUST be drawn by spec 065 from its display list at a resolution and with a rotation the harness gives, with antialiasing, text antialiasing and image smoothing as each profile's viewer does them, so that a profile's frames can be compared pixel for pixel with its viewer's (FR16); where a viewer's arithmetic is not pinned, the allowed set of spec 065 applies.
- **FR15 — Totality and limits.** Every part of the reader, the filters, the interpreter and the renderer MUST be total and structural (spec 005 FR6): recursion through form XObjects, patterns, Type 3 glyphs, soft masks and annotations' appearances, and the sizes of images, streams and decoded data, MUST be bounded by named limits of each profile's viewer, measured, and a run that reaches one MUST end as that viewer ends (an error, a blank, or a partial page), never by exhausting the machine (spec 004 FR4).

### Interactivity and the browser

- **FR16 — Annotations, forms and navigation.** These MUST be modeled as clause 12 says: every annotation subtype with its appearance streams (`AP`, `AS`, `N`, `R`, `D`) and the appearance a viewer generates where a file has none, as each profile's viewer generates it; flags (`Hidden`, `NoView`, `Print`); interactive forms (`AcroForm`) with text, button (push, checkbox, radio), choice (combo, list) and signature fields, their values, `NeedAppearances`, default appearances and appearance generation; actions (`GoTo`, `GoToR` refused as a viewer refuses it, `URI` as a navigation effect of spec 020 FR8, `Named`, `Launch` refused, `SubmitForm` and `ResetForm`); destinations, named destinations and outlines; and optional content's user-visible state as the user's choice. Both viewers run a document's JavaScript when it opens (an `OpenAction` that sets a form field shows the new value at once in Chrome and in Firefox), and pdf.js has XFA switched on; so until a decision recorded here brings them in, a document that *has* JavaScript (in the catalog's `OpenAction` or `AA`, the `JavaScript` name tree, or the `AA` or `A` of a page, an annotation or a field) or an XFA form MUST stop as `unsupported` by name as soon as it is read, not only when such an action is reached, with each profile's behavior for them measured (FR17).
- **FR17 — Profiles.** Each browser profile MUST pin its viewer and its settings, found by running the browser and reading the viewer's program:
  - in Chromium, PDFium at the revision of Chromium 159's `DEPS`, with the fonts it is built with, as Chrome for Testing's full browser runs it (spec 004 FR19). What draws the page depends on how that browser is started: Skia by the configuration of field trials that Chrome for Testing has inside, and AGG, PDFium's default, with `--disable-field-trial-config`, as Playwright starts it. The profile MUST name the switches and which of the two it is; its headless shell has no viewer (`navigator.pdfViewerEnabled` is false, `navigator.plugins` is empty, and a PDF in an `iframe` stays at `about:blank` without a `load` event);
  - in Firefox, the pdf.js that Firefox 162.0.2 bundles (7.0.182), with its standard font data, drawing on Firefox's canvas, and with what it carries as WebAssembly: PDFium's JBIG2 decoder, OpenJPEG for JPEG 2000 and qcms for ICC color, and `hellbox` for fonts that are not embedded; so Firefox's JBIG2 is PDFium's, and its JPEG 2000 arithmetic is OpenJPEG's (FR6, FR7), which also reads the high-throughput coder of T.814 that T.800 does not have;
  - in WebKit, what its Linux build does: the WPE port says that it has a viewer (`navigator.pdfViewerEnabled` true, the five PDF plugins) and shows none (a PDF in an `iframe` stays at `about:blank` without a `load` event); the GTK port as found by running it.

  `navigator.pdfViewerEnabled`, the plugin and MIME type entries, what a navigation to a PDF shows, and which features a viewer leaves out or adds (JavaScript, XFA, signatures' validation, repair) MUST be each browser's.
- **FR18 — In the browser.** What a browser does with a PDF MUST be modeled in each profile, checked by running it:
  - **What the navigator says, apart from what a navigation does,** since the two can differ (WebKit's Linux build, FR17): `navigator.pdfViewerEnabled` and the PDF entries of `navigator.plugins` and `navigator.mimeTypes` (spec 020 FR10, WPT's `plugins-and-mimetypes.html`).
  - **The responses:** a response of type `application/pdf`, or `text/pdf`, which HTML treats alike, in a navigable, an `iframe`, an `embed` or an `object` (spec 020 FR21, FR23) MUST become the viewer's document, a download, a frame left at `about:blank`, or the text of the file, as that browser does: Chromium shows both types in its viewer, while Firefox and WebKit show `text/pdf` as text. An `img` whose resource is a PDF MUST give its error, as in all three (spec 023 FR9), and the viewer's page belongs to the frame that shows it.
  - **What a page can see of the viewer's document:** in Chromium, `contentDocument` is an `HTMLDocument` of the page's own origin with `contentType` `application/pdf`; in Firefox, `contentDocument` is null and reading `contentWindow.location` throws a `SecurityError`, as for an opaque origin (HTML §7.5.7); both fire `load`, and `window.length` counts each `iframe`, `embed` and `object` that shows one.
  - **`sandbox`:** Chromium shows its error page for a sandboxed PDF, even with `allow-scripts allow-same-origin`; Firefox with a bare `sandbox` draws its toolbar and no page (WPT's `iframe_sandbox_iframe_pdf_viewer.html`).
  - **The viewer's own requests are effects** (spec 014 FR5, spec 020 FR8), each with its destination and the policy that holds it (`object-src`, not `connect-src`, spec 029): when the server accepts ranges, Firefox drops the first response and asks for ranges (`bytes=0-65535`, then the rest), with destination `iframe`, while Chromium makes one request.
  - **The fragment identifiers:** every one of RFC 8118 §3 (`page`, `nameddest`, `structelem`, `comment`, `ef`, `zoom`, `view`, `viewrect`, `highlight`, `search` and `fdf`), where `ef` opens an embedded file and `fdf` loads another URL, a request; and the ones a viewer reads beyond the RFC (pdf.js reads `pagemode`, `phrase`, `filename` and `filedest`); each as the profile's viewer honors it.
  - **Printing and saving** as effects (spec 014), and the viewer's own interface outside the page only as the user's choices.
- **FR19 — pdf.js on the semantics.** Because Firefox's viewer is a JavaScript program that draws on a canvas, its profile MUST be checked both ways once specs 020 and 023 run it: pdf.js running on the semantics and this sub-project's model, each compared with Firefox, so that a difference between them names which side is wrong.

### Writing

- **FR23 — Pages printed to a PDF.** What a browser writes when a page is printed to a PDF MUST be read by FR1 to FR16 and show the page's frames as spec 022's paged media and spec 023 give them. Which objects, fonts and compression it writes them with is the browser's own (Skia's PDF backend in Chromium, as its file says, and in Firefox, as its library shows; WebKit's Linux build is still to be run), stated in its profile and written from that source (spec 003 FR14).

### Order, checks and proofs

- **FR20 — Order of work.** *(review)* By the units of the texts (spec 002 FR18), each text before what a viewer does beside it (DEC-4). First ISO 32000-2's tables of entries, all at once, and its other tables; then its syntax, content streams, functions, color, fonts, and annotations with forms. The decoders from T.4, T.6, T.88 and T.800 go beside these, each with its tables and formulas first and its procedures after them. Last what is found by running the viewers and what measures (FR4, FR11, FR14, and FR17 to FR19 with the corpora of FR21). `plan.md` has the steps with their counts. Until a part is on `main`, a file that reaches it MUST stop with `unsupported` and its name.
- **FR21 — Conformance and comparisons.** These MUST run under spec 004 FR2: ITU-T T.803's JPEG 2000 conformance codestreams, each within the errors that T.803 allows it, which are none for the reversible path (those of the high-throughput coder of T.814 stop as `unsupported` by that name in the standards profile); T.88's test bitstreams; the PDF Association's published example and test files, each by its license; pdf.js's test corpus and reference snapshots, and PDFium's test corpus and expected images, each where its license allows. `cargo xtask differential pdf/chromium` and `pdf/firefox` MUST render generated files (every operator, filter, font type, color space and annotation subtype, and broken files for FR4) and corpus files with this sub-project and with each viewer, and compare page counts, page sizes, frames pixel for pixel (FR14), text as each viewer extracts it, and how broken files end. The tables that FR3 reads MUST be compared with the Arlington PDF Model, and every difference looked up in the text, which decides.
- **FR22 — Theorems.** These MUST be proved:
  - `read_total`: reading terminates for every string of bytes, within its limits, with a document or an error by name;
  - `filters_invert`: for the filters that have an encoder in this sub-project or spec 062 (ASCIIHex, ASCII85, RunLength, LZW, Flate with each predictor), decoding an encoding gives the input back;
  - `decrypt_encrypt`: for each revision of the standard security handler, decryption undoes encryption with the right key, and the password checks accept exactly the passwords that made the key;
  - `functions_total`: every function of FR9 is total within its budget, and where it has a range its output lies in that;
  - `interpret_total`: interpreting a page terminates within its limits, whatever the nesting of form XObjects, patterns and Type 3 glyphs;
  - `jpx_reversible`: for a codestream with the reversible transforms, the decoder gives exactly the samples that were coded.

## The shape in Lean

```lean
namespace Pdf

/-- What a table says of one key, made from the text (FR3): `Gen.Catalog.PageLayout`. -/
structure Entry where
  key : Key
  kinds : List Kind          -- `.name`, `.arrayOf .number`
  needs : List Need          -- `.requiredIf (.has "Encrypt")`, `.since ⟨1, 4⟩`, `.indirect`
  values : List Value
  default : Option Default
  prose : List Nat           -- the sentences that are to be read, by their numbers

/-- What a table refuses of a dictionary, each with its key. -/
def Table.check : Table → Place → Dictionary → List (Key × Problem)

/-- What reading gives: the objects by number and generation, the trailer, and how it ended (spec 062's three parts). -/
structure File where
  objects : Objects          -- each by its number and generation
  trailer : Dict
  version : Version

def read : Profile → Bytes → Limits → Decoded File Error
def decrypt : Profile → File → (password : ByteArray) → Option File
def decodeStream : Profile → File → Stream → Limits → Decoded ByteArray Error

/-- A page as the drawing that spec 065 paints. -/
def interpret : Profile → File → (page : Nat) → Limits → Decoded Raster.Drawing Error

end Pdf
```

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO pdf_syntax_cases` (every object type, both reference forms, incremental updates, linearized files) | unit |
| FR2 | `TODO pdf_document_cases`; `TODO suite pdf/examples` | unit, conformance |
| FR3 | `xtask gen --check` (every cell printed back from its terms and its sentences, every letter of the file in what was read, every table and clause that an entry names there; in the other tables a picture, an object and a reference are printed by their own words); of the reader, with a text made up for it: `a_text_is_read_from_its_file`, `corrections_are_in_what_is_read`, `a_text_that_is_not_understood_is_refused`, `phrases_read_words`, `wordings_stand_at_their_places`, `the_list_has_no_words`, `values_are_objects`, `a_row_is_read`, `conditions_shapes_and_references`, `a_reference_can_be_in_a_sentence`, `what_a_term_does_not_say_is_left`, `values_come_later`, `what_is_for_some_is_required_of_them`, `two_sentences_with_one_number_are_refused`, `what_is_not_read_stops`, `corrections_do_what_they_say`, `a_table_is_lean`; of the check: `Pdf.CheckTest.every_table_is_there`, `Pdf.CheckTest.values_have_a_type`, `Pdf.CheckTest.nothing_is_refused`, `Pdf.CheckTest.what_is_wrong_is_named`, `Pdf.CheckTest.null_is_not_there`, `Pdf.CheckTest.arrays_have_a_shape`, `Pdf.CheckTest.entries_exclude_others`, `Pdf.CheckTest.versions_and_conditions`, `Pdf.CheckTest.values_that_are_not_there`, `Pdf.CheckTest.values_are_of_their_type`, `Pdf.CheckTest.pages_inherit`, `Pdf.CheckTest.others_are_not_inherited`, `Pdf.CheckTest.what_is_above_can_be_said`, `Pdf.CheckTest.references_lead_to_an_object`, `Pdf.CheckTest.conditions_know_what_is_not_there`, `Pdf.CheckTest.numbers_need_a_page`, `Pdf.CheckTest.rows_are_about_many_keys`, `Pdf.CheckTest.conditions_are_about_entries`, `theorem Pdf.Table.required_is_there`, `theorem Pdf.Table.kind_is_right`, `theorem Pdf.Table.found_iff`; of the other tables: `rows_are_terms`, `nothing_of_a_row_is_lost`, `tables_have_their_shapes`, `what_no_column_has_is_refused`, `every_line_of_the_list_is_a_form`, `tables_are_put_right`, `a_list_is_lean`, `Pdf.DataTest.operators_are_the_same_everywhere`, `Pdf.DataTest.flags_have_their_own_bits`, `Pdf.DataTest.codes_are_of_one_character`, `Pdf.DataTest.encodings_agree`, `Pdf.DataTest.sizes_are_there`, `Pdf.DataTest.relations_are_the_same_on_both_sides`; `TODO every_sentence_of_the_tables_is_read` | integration, unit, proof |
| FR4 | `TODO xtask differential pdf/chromium` (broken files), `TODO xtask differential pdf/firefox` | differential |
| FR5 | `TODO filters_with_every_parameter`; `TODO theorem Pdf.filters_invert` | unit, proof |
| FR6 | `TODO suite pdf/jbig2` (T.88's bitstreams and the corpora's JBIG2 streams) | conformance |
| FR7 | `TODO suite pdf/jpx` (T.803's codestreams); `TODO theorem Pdf.jpx_reversible` | conformance, proof |
| FR8 | `TODO security_handler_revisions`; `TODO theorem Pdf.decrypt_encrypt` | unit, proof |
| FR9 | `TODO functions_cases` (every PostScript operator); `TODO theorem Pdf.functions_total` | unit, proof |
| FR10 | `TODO font_types_render` (each type, each encoding, CMaps, ToUnicode) | integration |
| FR11 | `TODO standard_fonts_substituted_per_profile` | differential |
| FR12 | `TODO every_operator_interpreted`; `TODO theorem Pdf.interpret_total` | unit, proof |
| FR13 | `TODO color_spaces_shadings_transparency_cases` | differential |
| FR14 | `TODO xtask differential pdf/chromium` (frames pixel for pixel) | differential |
| FR15 | `TODO limits_end_as_the_viewer_ends`; `TODO theorem Pdf.read_total` | unit, proof |
| FR16 | `TODO annotation_and_form_appearances`; `TODO actions_are_effects`; `TODO documents_with_javascript_or_xfa_stop_when_read` | differential, unit |
| FR17 | `TODO profiles_pin_their_viewers` (each browser run on the pinned build: Chrome for Testing's full browser, Firefox, WebKit's WPE and GTK ports) | integration |
| FR18 | `TODO pdf_in_navigables_and_embeds` (both types, the four containers, `img`); `TODO what_a_page_sees_of_a_viewer`; `TODO sandboxed_pdf` (WPT's `iframe_sandbox_iframe_pdf_viewer.html`); `TODO viewer_requests_are_effects`; `TODO rfc8118_fragments` (all eleven, and pdf.js's four); `TODO navigator_says_apart_from_navigation` | integration |
| FR19 | `TODO pdfjs_on_the_semantics_matches_the_model` | differential |
| FR20 | `review: each text whole before the viewers and corpora; unsupported parts stop by name` | review |
| FR21 | `TODO xtask conformance pdf`, `TODO xtask differential pdf/chromium`, `TODO xtask differential pdf/firefox`; `TODO the_tables_and_the_arlington_model_agree` | conformance, differential, unit |
| FR23 | `TODO xtask differential pdf/print` (each browser prints generated pages, and the reader here reads them) | differential |
| FR22 | `TODO theorem Pdf.read_total`, `TODO theorem Pdf.filters_invert`, `TODO theorem Pdf.decrypt_encrypt`, `TODO theorem Pdf.functions_total`, `TODO theorem Pdf.interpret_total`, `TODO theorem Pdf.jpx_reversible` | proof |

## Decision log

### DEC-1 — A PDF sub-project, by vjeux's decision

vjeux, Dec 28 2026, 18:29 Paris, asked whether lean-web should get a `pdf` sub-project (PDF 2.0 with its JBIG2, CCITT fax and JPEG 2000 decoders, reusing fonts, raster, images, compression and crypto): "1 yes". The review of the stack (spec 001 DEC-9) found the PDF viewer missing: Chromium and Firefox render PDFs on navigation and in embedded frames, and HTML's `navigator.pdfViewerEnabled` refers to it, so checking browsers against the stack needs it. Decided by vjeux, Dec 28 2026.

### DEC-2 — The decoders PDF alone needs live here

CCITT fax, JBIG2 and JPEG 2000 are reached only through PDF in the pinned browsers (no pinned browser decodes JPEG 2000 or JBIG2 as an `img`), so they belong to this sub-project rather than spec 066; if a profile is found to decode one as an image, it moves to spec 066 with its requirements. So each is a group of modules that needs nothing of PDF: `Pdf.Fax`, `Pdf.Jbig2` and `Pdf.Jpeg2000` take bytes and parameters and give an image. Coordinator's decision, Dec 28 2026.

### DEC-3 — Exhaustive from the start

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." This spec names every construct of PDF's clauses 7 to 12 that a viewer reads, every filter with its parameters, the three decoders PDF adds, every font type and encoding, every operator, color space, shading, blend mode and annotation subtype, the browser's side, each viewer as a profile, and six theorems; JavaScript actions and XFA are refused by name until decided. Coordinator's decision, Dec 28 2026.

### DEC-4 — From the texts themselves, and PDF 2.0 from no other source

vjeux, Dec 29 2026, asking for an agent for PDF: "make sure they are operating efficiently and translate from the spec first instead of the dance of building the code and have to map back after"; and about ISO 32000-2:2020, before it was here: "If you don't have it, tell me how to get it. Don't use something else". It came the same night. The first version of this spec took the objects of PDF from the Arlington PDF Model; now they are read from the tables of ISO 32000-2, and the model is what they are compared with afterwards (FR3, FR21). The phases of the first version, which went by what most files need, are replaced by the units of the texts (FR20, spec 006 DEC-8). Decided by vjeux, Dec 29 2026.

### DEC-5 — JPEG 2000 by the edition of 2019

The edition of T.800 in force, of July 2024, is sold; the one before it, of June 2019, the ITU gives out. Asked which one to take, vjeux, Dec 30 2026, 00:46 Paris: "Use 2019". By the ITU's summary of the newer one, this leaves out: Annex N with a media type, the box of Annex M with the metadata of a mastering display being optional and having no default values, a clearer meaning of one field of an epoch, the value of Rsiz where extended capabilities are there without a profile, and newer references. Where a decoder does what only the newer edition says, that is a line of `docs/disagreements.md` (spec 004 FR26). Decided by vjeux, Dec 30 2026.

### DEC-6 — Nothing that is built without ISO's text needs `Pdf`

Each copy of ISO 32000-2 is somebody's own (Scope), so whoever builds `Pdf` has to get the text first. Nobody else is to be asked for it: neither `Web` nor `Node` imports `Pdf`, and it is no default target once it has a module that is made from that text. `Web` says where a document of type `application/pdf` goes and what a page sees of it (FR18), and a library above both, `PdfViewer`, shows it there. The browser that is made without the text says of such a document that it is `unsupported`. Lane pdf's proposal, coordinator's decision, Dec 30 2026.
