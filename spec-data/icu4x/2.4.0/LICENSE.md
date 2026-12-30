# Copyright and license of what is taken from ICU4X

These parts of the repository are taken from [ICU4X](https://github.com/unicode-org/icu4x) 2.4.0 (commit 031d9e89f6a3):

- the tables `years1900`, `yearsOfChina`, `yearsOfKorea` and `yearsOfMecca` of `lean/EcmaEngine/Calendars/Published.lean`, from
  `components/calendar/src/cal/east_asian_traditional/qing_data.rs`, `china_data.rs` and `korea_data.rs` there, and from
  `components/calendar/src/cal/hijri/ummalqura_data.rs`. They have the years that the Purple Mountain Observatory, the Korea Astronomy and
  Space Science Institute and the King Abdulaziz City for Science and Technology published;
- the four numbers of `lean/EcmaEngine/Calendars/Moon.lean` and `moonAt`: a new moon, a solstice, and the mean lengths of a month and a year,
  from `components/calendar/src/cal/east_asian_traditional/simple.rs`.

The changes: a year of a table is one number here, and the years that no table has are given by a formula instead of a loop.

They are under the license below, and not under the MIT license of the rest of the repository.

UNICODE LICENSE V3

COPYRIGHT AND PERMISSION NOTICE

Copyright © 2020-2024 Unicode, Inc.

NOTICE TO USER: Carefully read the following legal agreement. BY DOWNLOADING, INSTALLING, COPYING OR OTHERWISE USING DATA FILES,
AND/OR SOFTWARE, YOU UNEQUIVOCALLY ACCEPT, AND AGREE TO BE BOUND BY, ALL OF THE TERMS AND CONDITIONS OF THIS AGREEMENT. IF YOU DO
NOT AGREE, DO NOT DOWNLOAD, INSTALL, COPY, DISTRIBUTE OR USE THE DATA FILES OR SOFTWARE.

Permission is hereby granted, free of charge, to any person obtaining a copy of data files and any associated documentation (the
"Data Files") or software and any associated documentation (the "Software") to deal in the Data Files or Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, and/or sell copies of the
Data Files or Software, and to permit persons to whom the Data Files or Software are furnished to do so, provided that either (a)
this copyright and permission notice appear with all copies of the Data Files or Software, or (b) this copyright and permission
notice appear in associated Documentation.

THE DATA FILES AND SOFTWARE ARE PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO
THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT OF THIRD PARTY RIGHTS.

IN NO EVENT SHALL THE COPYRIGHT HOLDER OR HOLDERS INCLUDED IN THIS NOTICE BE LIABLE FOR ANY CLAIM, OR ANY SPECIAL INDIRECT OR
CONSEQUENTIAL DAMAGES, OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT,
NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THE DATA FILES OR SOFTWARE.

Except as contained in this notice, the name of a copyright holder shall not be used in advertising or otherwise to promote the
sale, use or other dealings in these Data Files or Software without prior written authorization of the copyright holder.
