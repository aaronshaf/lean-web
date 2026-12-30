# Copyright and license of what is quoted from RFC 8839

RFC 8839, “Session Description Protocol (SDP) Offer/Answer Procedures for Interactive Connectivity Establishment (ICE)”, by M. Petit-Huguenin, S. Nandakumar, C. Holmberg, A. Keränen and R. Shpount, January 2021:
<https://www.rfc-editor.org/rfc/rfc8839.txt>

The comments of the library `Net` (`subprojects/net/lean/`) quote rules of its grammar in ABNF and sentences of this text, and
so does the generator `net-gen` that reads it. A rule stands above what Lean has for it. A quotation stands in quotation marks,
with the number of the RFC and of its section in the same comment, or with that of the section alone where the first comment of
the file names the RFC. `…` stands for words that are left out, and a letter in brackets for one in another case: `[a]`. Line
breaks and the marks of lists are left out, and nothing else is changed.

The text's own notices, word for word:

```
Status of This Memo

   This is an Internet Standards Track document.

   This document is a product of the Internet Engineering Task Force
   (IETF).  It represents the consensus of the IETF community.  It has
   received public review and has been approved for publication by the
   Internet Engineering Steering Group (IESG).  Further information on
   Internet Standards is available in Section 2 of RFC 7841.

   Information about the current status of this document, any errata,
   and how to provide feedback on it may be obtained at
   https://www.rfc-editor.org/info/rfc8839.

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

   This document may contain material from IETF Documents or IETF
   Contributions published or made publicly available before November
   10, 2008.  The person(s) controlling the copyright in some of this
   material may not have granted the IETF Trust the right to allow
   modifications of such material outside the IETF Standards Process.
   Without obtaining an adequate license from the person(s) controlling
   the copyright in such materials, this document may not be modified
   outside the IETF Standards Process, and derivative works of it may
   not be created outside the IETF Standards Process, except to format
   it for publication as an RFC or to translate it into languages other
   than English.
```
