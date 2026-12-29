# Copyright and license of what is quoted from RFC 8878

RFC 8878, “Zstandard Compression and the 'application/zstd' Media Type”, by Y. Collet and M. Kucherawy, Ed., February 2021:
<https://www.rfc-editor.org/rfc/rfc8878.txt>

The comments of the library `Compression` (`subprojects/compression/lean/`) quote sentences of this text. A quotation stands in
quotation marks, with the number of the RFC and of its section in the same comment, or with that of the section alone where the first
comment of the file names the RFC. `…` stands for words that are left out, and a letter in brackets for one in another case: `[a]`.
Line breaks and the marks of lists are left out, and nothing else is changed. `cargo xtask gen --check` holds every quotation that names
its section to the text.

What is generated from it, `Compression/Gen/`, is not in the repository: its tables, and the formulas and
arrays of §3.1.1.1.2, §3.1.1.3.2 and §4.1.1 as Lean.

The quotations are under the notices below, and not under the MIT license of the rest of the repository. They stand here as they stand
in the text:

```
Status of This Memo

   This document is not an Internet Standards Track specification; it is
   published for informational purposes.

   This document is a product of the Internet Engineering Task Force
   (IETF).  It represents the consensus of the IETF community.  It has
   received public review and has been approved for publication by the
   Internet Engineering Steering Group (IESG).  Not all documents
   approved by the IESG are candidates for any level of Internet
   Standard; see Section 2 of RFC 7841.

   Information about the current status of this document, any errata,
   and how to provide feedback on it may be obtained at
   https://www.rfc-editor.org/info/rfc8878.

Copyright Notice

   Copyright (c) 2021 IETF Trust and the persons identified as the
   document authors.  All rights reserved.

   This document is subject to BCP 78 and the IETF Trust's Legal
   Provisions Relating to IETF Documents
   (https://trustee.ietf.org/license-info) in effect on the date of
   publication of this document.  Please review these documents
   carefully, as they describe your rights and restrictions with respect
   to this document.  Code Components extracted from this document must
   include Simplified BSD License text as described in Section 4.e of
   the Trust Legal Provisions and are provided without warranty as
   described in the Simplified BSD License.
```

What the notice allows is in the IETF Trust's [Legal Provisions Relating to IETF
Documents](https://trustee.ietf.org/documents/trust-legal-provisions/tlp-5/) of March 25, 2015, version 5. For portions of a document
(section 3.c.iii) they are:

> to copy, publish, display and distribute unmodified portions of IETF Contributions and IETF Documents and translations thereof,
> provided that:
>
> (x) each such portion is clearly attributed to IETF and identifies the RFC or other IETF Document or IETF Contribution from which it
> is taken,
>
> (y) all IETF legends, legal notices and indications of authorship contained in the original IETF RFC must also be included where any
> substantial portion of the text of an IETF RFC, and in any event where more than one-fifth of such text, is reproduced in a single
> document or series of related documents.

Its code is under the Revised BSD License (section 4.c), which the text calls “Simplified BSD License”; the IETF Trust corrected the
name on September 21, 2021:

```
Copyright (c) 2021 IETF Trust and the persons identified as authors of the code. All rights reserved.

Redistribution and use in source and binary forms, with or without modification, are permitted provided that the following
conditions are met:

- Redistributions of source code must retain the above copyright notice, this list of conditions and the following disclaimer.

- Redistributions in binary form must reproduce the above copyright notice, this list of conditions and the following
  disclaimer in the documentation and/or other materials provided with the distribution.

- Neither the name of Internet Society, IETF or IETF Trust, nor the names of specific contributors, may be used to endorse or
  promote products derived from this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS “AS IS” AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING,
BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT
SHALL THE COPYRIGHT OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING
NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
```
