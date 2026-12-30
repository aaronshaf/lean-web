import Intl.Zones.Database
import Intl.Zones.Gen.V2026f

/-!
# Tests of the time zone database

The examples of the manual of `zic`, the compiler of the database, and the database itself: that every one of its lines can be read, and says nothing that the manual leaves open.
-/

namespace Intl.Zones

/-- A database of these lines. -/
def ofLines (lines : List String) : Database :=
  Database.of { version := "", main := ["\n".intercalate lines], backzone := "", zoneTab := "" } { countryOf := fun _ => none }

/-- The instant that is a time of a day in universal time. -/
def utc (year : Int) (month day : Nat) (hour minute second : Int := 0) : Int := daysFromCivil year month day * 86400 + hour * 3600 + minute * 60 + second

/-- The first changes of a zone that somebody can see: when, the offset, whether it is daylight saving time, and the name. -/
def changes (d : Database) (name : String) (count : Nat) : List (Option Int × Int × Bool × String) :=
  let all := (((d.find name).getD #[]).toList).map fun t => (t.start, t.offset, t.isDaylight, t.name)
  let rec visible : List (Option Int × Int × Bool × String) → List (Option Int × Int × Bool × String)
    | a :: b :: more => if a.2 == b.2 then visible (a :: more) else a :: visible (b :: more)
    | all => all
  termination_by all => all.length
  (visible all).take count

/-- spec 017 FR3 (`zic`, FILES): white space of every kind stands between fields, a remark goes from `#` on, and quotation marks keep both. -/
def lineFields : Bool :=
  fields "  Rule\tEU \x0c1977  # a remark" == ["Rule", "EU", "1977"] && fields "Zone \"Etc/A B#c\" 0" == ["Zone", "Etc/A B#c", "0"] && fields "   # nothing" == [] &&
  fields? "Zone \"Etc/A 0" == none && fields "a\"b c\"d" == ["ab cd"]

/-- spec 017 FR3 (`zic`, FILES): a keyword in any case, and cut off where only one begins so. -/
def keywords : Bool :=
  ["January", "JANU", "Ja", "ja"].map readMonth == [some 1, some 1, some 1, some 1] && readMonth "j" == none && readMonth "Ma" == none && readMonth "Mar" == some 3 &&
  readDay "Su>=8" == some (.onOrAfter 0 8) && readDay "lastsa" == some (.last 6) && readDay "lastSunday" == some (.last 0) && readDay "S>=8" == none && readDay "0" == none && readDay "32" == none

/-- spec 017 FR3 (`zic`, FILES): the forms of a time, and what the letter at its end says. -/
def times : Bool :=
  ["2", "2:00", "01:28:14", "00:19:32.13", "12:00", "24:00", "260:00", "-2:30", "-"].map readAmount ==
    [some 7200, some 7200, some 5294, some 1172, some 43200, some 86400, some 936000, some (-9000), some 0] &&
  ["0:00:45.5", "0:00:46.5", "0:00:46.51", "0:60", "1:2:61"].map readAmount == [some 46, some 46, some 47, none, none] &&
  ["2:00", "2:00w", "2:00s", "2:00u", "2:00g", "2:00z"].map (fun s => (readTime s).map (·.clock)) == [some .wall, some .wall, some .standard, some .universal, some .universal, some .universal] &&
  ["0", "1:00", "-1:00", "1:00s", "0d"].map readSave == [some (0, false), some (3600, true), some (-3600, true), some (3600, false), some (0, true)]

/-- spec 017 FR3 (`zic`, FILES): the day that a rule means, which can be in the month before or after. -/
def days : Bool :=
  let day (s : String) (year : Int) (month : Nat) : Option Int := (readDay s).map fun d => d.days year month
  day "5" 2026 12 == some (daysFromCivil 2026 12 5) && day "lastSun" 2026 10 == some (daysFromCivil 2026 10 25) && day "lastMon" 2026 8 == some (daysFromCivil 2026 8 31) &&
  day "Sun>=8" 2026 3 == some (daysFromCivil 2026 3 8) && day "Sun<=25" 2026 4 == some (daysFromCivil 2026 4 19) && day "Sun>=31" 2026 10 == some (daysFromCivil 2026 11 1) &&
  day "Sun<=1" 2026 12 == some (daysFromCivil 2026 11 29)

/-- spec 017 FR3 (`zic`, FILES): a line of each kind, which can be anywhere, and what is none of the three. -/
def lines : Bool :=
  let read (lines : List String) : Lines := ({} : Lines).add ("\n".intercalate lines)
  (read ["rule US 1967 1973 - Apr lastSun 2:00w 1:00d D", "R US 1967 max - Oct lastSun 2:00 0 S", "z Asia/Amman 2:00 US EE%sT 2017 Oct 27 01:00", "3:00 - +03", "l Asia/Amman A"]).isSound &&
  ["Rule 1US 1967 only - Apr 1 2:00 1:00 D", "Rule US 1967 1966 - Apr 1 2:00 1:00 D", "Zone A//B 0 - UTC", "Zone A/../B 0 - UTC", "Zone A 0 - UTC 2017 Oct 27 1:00 2", "Leap 2016 Dec 31 23:59:60 + S",
    "Line A B"].all (fun line => (read [line]).refused == [line]) &&
  !(read ["Zone A 0 - UTC 2017"]).isSound && !(read ["Link A B"]).isSound && !(read ["Link A B", "Link B A"]).isSound && !(read ["Zone A 0 - UTC", "Zone A 0 - GMT"]).isSound &&
  !(read ["Zone A 0 EU UTC"]).isSound && !(read ["Rule E 1977 only - Apr 1 0 1:00 S", "Rule E 1977 only - Apr 1 0 0 -", "Zone A 0 E CE%sT"]).isSound

/-- spec 017 FR3 (`zic`, FILES): the names of a FORMAT. -/
def formats : Bool :=
  nameOf "C%sT" "S" (-21600) false == "CST" && nameOf "GMT/IST" "" 0 false == "GMT" && nameOf "GMT/IST" "" 3600 true == "IST" &&
  [(19800 : Int), 3600, -18000, 1172, -1, 0].map (fun offset => nameOf "%z" "" offset false) == ["+0530", "+01", "-05", "+001932", "-000001", "+00"]

/-- spec 017 FR3 (`zic`, FILES): where a zone goes on with another offset at the same instant, there is one change and not two. -/
def oneChange : Bool :=
  let d := ofLines ["Rule US 1967 2006 - Oct lastSun 2:00 0 S", "Rule US 1967 1973 - Apr lastSun 2:00 1:00 D", "Zone America/Menominee -5:00 - EST 1973 Apr 29 2:00", "-6:00 US C%sT"]
  changes d "America/Menominee" 3 == [(none, -18000, false, "EST"), (some (utc 1973 4 29 7), -18000, true, "CDT"), (some (utc 1973 10 28 7), -21600, false, "CST")]

/-- spec 017 FR3 (`zic`, FILES): links can lead to links, and stand before what they lead to. -/
def links : Bool :=
  let d := ofLines ["Link Greenwich G_M_T", "Link Etc/GMT Greenwich", "Zone Etc/GMT 0 - GMT"]
  ["G_M_T", "Greenwich", "Etc/GMT"].all fun name => changes d name 9 == [(none, 0, false, "GMT")]

/-- spec 017 FR3 (`zic`, EXTENDED EXAMPLE): Zurich and Vaduz. -/
def zurich : Bool :=
  let d := ofLines ["Rule Swiss 1941 1942 - May Mon>=1 1:00 1:00 S", "Rule Swiss 1941 1942 - Oct Mon>=1 2:00 0 -", "Rule EU 1977 1980 - Apr Sun>=1 1:00u 1:00 S", "Rule EU 1977 only - Sep lastSun 1:00u 0 -",
    "Rule EU 1978 only - Oct 1 1:00u 0 -", "Rule EU 1979 1995 - Sep lastSun 1:00u 0 -", "Rule EU 1981 max - Mar lastSun 1:00u 1:00 S", "Rule EU 1996 max - Oct lastSun 1:00u 0 -",
    "Zone Europe/Zurich 0:34:08 - LMT 1853 Jul 16", "0:29:45.50 - BMT 1894 Jun", "1:00 Swiss CE%sT 1981", "1:00 EU CE%sT", "Link Europe/Zurich Europe/Vaduz"]
  let begins : List (Option Int × Int × Bool × String) := [
    (none, 2048, false, "LMT"), (some (utc 1853 7 16 0 0 (-2048)), 1786, false, "BMT"), (some (utc 1894 6 1 0 0 (-1786)), 3600, false, "CET"), (some (utc 1941 5 5), 7200, true, "CEST"),
    (some (utc 1941 10 6), 3600, false, "CET"), (some (utc 1942 5 4), 7200, true, "CEST"), (some (utc 1942 10 5), 3600, false, "CET"), (some (utc 1981 3 29 1), 7200, true, "CEST"),
    (some (utc 1981 9 27 1), 3600, false, "CET")]
  let at_ (t : Int) : Int := (d.at? "Europe/Vaduz" t).elim 0 (·.offset)
  changes d "Europe/Zurich" 9 == begins && changes d "Europe/Vaduz" 9 == begins && at_ (utc 1995 9 24) == 7200 && at_ (utc 1995 9 25) == 3600 && at_ (utc 1996 10 26) == 7200 && at_ (utc 1996 10 28) == 3600 &&
    at_ (utc 2826 7 1) == 7200 && at_ (utc 2826 12 1) == 3600

/-- spec 017 FR3: every line of the database is of one of its three kinds, no name stands for two things, each link ends at a zone, and no two changes of a zone come together. -/
def database : Bool := Gen.V2026f.source.lines.isSound

#guard lineFields
#guard keywords
#guard times
#guard days
#guard lines
#guard formats
#guard oneChange
#guard links
#guard zurich
#guard database

end Intl.Zones
