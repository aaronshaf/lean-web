# Slips in the texts of ASN.1

**Clause**: ITU-T X.680, X.681 and X.690 of February 2021; the places are in the table.

Each of these places names something that is not there, or gives another number or name than the rest of the same texts, which says what is meant, or has an example that the rules around it refuse. The words of the texts are not here (spec 003 FR14), so a place is a clause.

| Place | What stands there | Why that is a slip | What runs |
|---|---|---|---|
| X.690, 8.18.2 and 8.18.4 | the associated type of EXTERNAL is taken from X.680, 36.5 | 36.5 has that of EMBEDDED PDV, and 37.5 that of EXTERNAL, where two alternatives of `identification` can't be | 37.5 |
| X.690, 8.5.7.4 d) | the octets of a long exponent go up to the one with the number X plus 3 | The second octet has the number X, so X octets from the third one on end at X plus 2 | X octets |
| X.680, 11.1, table 2 | the characters of the notation, without the plus sign | An exponent can have a sign (12.9), and nothing in 11.2 to 11.4 lets another character in | an exponent with a plus or a minus |
| X.680, 38.3.3, table 7 | three conditions for the day set the property `Year` to `YMD`, `YD` and `YWD` | These are settings of `Date` (table 6), and `Year` has none of them | `Date` |
| X.680, 51.13.4 | the setting `Rec-interval` | Tables 6 and 13 and annex B have `Rec-Interval`, and names are told apart by the case of their letters | `Rec-Interval` |
| X.680, 42.1.6 b) | explains a name in angle brackets that the form above does not have | The form has the name with `main` in front, and nothing explains that one | the name of the form |
| X.680, 50.4 a) | `ElementsSetSpecs` | The production is `ElementSetSpecs` (50.1) | that one |
| X.680, 14.6, note | `ExternalClassReference` | X.681, 8.1 and 8.3 define `ExternalObjectClassReference` | that one |
| X.681, table 1 | `ObjectSetFromObject`, for the object set of one object | 15.1 has one production for both, `ObjectSetFromObjects` | that one |
| X.680, 12.33.2 | tells the item `false` apart from three others, the last one being itself | The clause is about `extended-false`, and 12.32.2 has the same sentence for `false` with `extended-false` as the last one | the two exchanged |
| X.680, C.3.2.2 h) | the names of the alternatives stand in `NameType`, and tags in `Tags` | 29.1 has `NamedType`, and 31.2.1 `Tag` | these |
| X.680, C.3.2.2 h) | whether automatic tagging is applied is said by 29.5 | 29.5 says how it is done, and 29.2 when; item g) names 25.3 for a sequence, which says when | 29.2 |
| X.680, D.1 | the object descriptors of NumericString and PrintableString | 41.3 and 41.5 assign others to the same identifiers | those of 41 |
| X.680, G.3.3 | the time `1985-04-01T01:30:00+02.00` | A difference from UTC has a colon between hours and minutes (table 7, ISO 8601, 4.2.5.2); as it stands it's no time at all | a time with `+02:00`; the example is refused |
| X.680, annex L | `EmptyElementInteger` begins with a sign for another alternative | 19.9 has it without, and an alternative without anything is written `empty` (12.7) | 19.9 |
| X.680, 42.1.5 and 42.1.6 | the second name of a general category is assigned the first one as a type | Both forms put `UniversalString` before `::=`, which assigns a set of values, and that has braces around it (16.7) | the name in braces |
| X.680, 34.5 | the example in XML has the tag `OID-IRI` | Table 4 has `OID_IRI` for that type, and a tag has no hyphen in its place (12.36.2) | Table 4's tag; the example as printed is refused |
| X.680, 38.2.1 and J.2.11 | differences from UTC up to 15 hours in one place, up to 16 in the other | The note to Local-or-UTC in 38.2.1 is the normative one | 15 hours |
| X.680, G.2.13.4 | the octets `019838547E0` | That is 11 half octets. 23.8 puts a zero behind the last one in module notation, and forbids an odd number of them in XML | 6 octets in module notation, and the XML is refused |
| X.680, G.2.5.1 and G.2.6.1 | the XML examples have the tags `G3FacSimile` and `G4FacSimileImage` | The types are `G3FacsimilePage` and `G4FacsimileImage` | the types' names; the examples as printed are refused |

**What the transcription does.** The productions, tables and pieces of notation come from the text when the project is built. `asn1-gen gen --check` holds each production to the annex that lists it, and prints the ones that differ: `EmptyElementInteger`, and two that annex L does not have, `EncodingControlSections` and `EncodingControlSection`. All else in the last column is in `Crypto.Asn1` and `Crypto.Ber`.

**Known elsewhere.** The ITU has one erratum for these texts, of September 2021 for figure 4 of X.690, which is none of these. We have not searched further.
