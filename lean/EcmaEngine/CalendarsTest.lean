import EcmaEngine.Calendars.Dates

/-!
# What the calendars are

The section of the proposal "Intl era and monthCode" that describes them (`sec-ecma402-calendar-types`), by its rows, and the descriptions of a
Calendar Date Record's fields (`sup-temporal-calendar-date-records`). `EcmaEngine.Calendars.ruleOf_lawful` has what holds of all of them.
-/

namespace EcmaEngine.CalendarsTest

open Ecma EcmaEngine.Calendars Ecma.Calendar

/-- The years that a comparison goes through: those around the start of a calendar, and those of our time. -/
def years : List Int := (List.range 60).map (Int.ofNat · - 30) ++ (List.range 60).map (Int.ofNat · + 1980)

/-- Whether two calendars have the same months in the years `a` and `b` of the two. -/
def sameMonths (C D : Rule) (shift : Int) : Bool := years.all fun y => C.months y == D.months (y + shift)

/-- Whether years begin on the same days. -/
def sameYears (C D : Rule) (shift : Int) : Bool := years.all fun y => decide (C.first y = D.first (y + shift))

/-- The year, the month from 1 and the day of the first day of a year, in the calendar of ISO 8601. -/
def firstOf (C : Rule) (y : Int) : Int × Nat × Nat := match dateOfDay (C.first y) with | (y, m, d) => (y, m + 1, d)

/-- The era and its year of a day of ISO 8601. -/
def eraAt (calendar : Utf16) (y m d : Int) : Option (Utf16 × Int) :=
  (ruleOf calendar.units).bind fun C => eraOf calendar.units (dayOfISO y m d) (C.yearOf (dayOfISO y m d))

/-- spec 010 FR10, spec 017 FR4 (the rows `buddhist`, `gregory`, `japanese` and `roc`): months and days are those of ISO 8601 in each year, all years
have twelve months, and the years are counted from another one. No day is left out, in 1582 or at any other time. -/
theorem like_iso :
    [buddhist, gregory, japanese, roc].all (fun C => years.all fun y => (C.months y).length == 12) = true ∧
    sameMonths buddhist gregory (-543) = true ∧ sameYears buddhist gregory (-543) = true ∧ sameMonths roc gregory 1911 = true ∧
      sameYears roc gregory 1911 = true ∧
    sameMonths japanese gregory 0 = true ∧ sameYears japanese gregory 0 = true ∧
    gregory.dateOf (dayOfISO 1582 10 4) = ⟨1582, 10, 4⟩ ∧ gregory.dateOf (dayOfISO 1582 10 4 + 1) = ⟨1582, 10, 5⟩ := by decide +kernel

/-- spec 010 FR10, spec 017 FR4 (the rows `gregory`, `japanese`, `roc`, `buddhist`): which eras there are, and on which days one follows another. -/
theorem eras_by_day :
    [eraAt u%"gregory" 0 12 31, eraAt u%"gregory" 1 1 1] = [some (u%"bce", 1), some (u%"ce", 1)] ∧
    [eraAt u%"roc" 1911 12 31, eraAt u%"roc" 1912 1 1] = [some (u%"broc", 1), some (u%"roc", 1)] ∧
    [eraAt u%"buddhist" (-543) 1 1, eraAt u%"buddhist" 1941 1 1] = [some (u%"be", 0), some (u%"be", 2484)] ∧
    [eraAt u%"japanese" 0 6 1, eraAt u%"japanese" 1872 12 31, eraAt u%"japanese" 1873 1 1, eraAt u%"japanese" 1912 7 29,
      eraAt u%"japanese" 1912 7 30, eraAt u%"japanese" 1926 12 24,
      eraAt u%"japanese" 1926 12 25, eraAt u%"japanese" 1989 1 7, eraAt u%"japanese" 1989 1 8, eraAt u%"japanese" 2019 4 30,
        eraAt u%"japanese" 2019 5 1] =
      [some (u%"bce", 1), some (u%"ce", 1872), some (u%"meiji", 6), some (u%"meiji", 45), some (u%"taisho", 1), some (u%"taisho", 15),
        some (u%"showa", 1), some (u%"showa", 64),
        some (u%"heisei", 1), some (u%"heisei", 31), some (u%"reiwa", 1)] := by decide +kernel

/-- spec 010 FR10, spec 017 FR4 (the rows `coptic`, `ethioaa` and `ethiopic`): the three have the same rule, with thirteen months, and count from
other years. The first two have one era, and the third has a second one before its year 1, which is that of `ethioaa`. -/
theorem of_alexandria :
    sameMonths ethioaa ethiopic (-5500) = true ∧ sameYears ethioaa ethiopic (-5500) = true ∧ sameMonths coptic ethiopic 276 = true ∧
      sameYears coptic ethiopic 276 = true ∧
    [coptic, ethioaa, ethiopic].all (fun C => years.all fun y => (C.months y).length == 13) = true ∧
    [firstOf coptic 1, firstOf ethiopic 1, firstOf ethioaa 1] = [(284, 8, 29), (8, 8, 27), (-5492, 7, 17)] ∧
    [eraAt u%"coptic" 284 8 28, eraAt u%"coptic" 284 8 29, eraAt u%"ethioaa" 8 8 27] = [some (u%"am", 0), some (u%"am", 1), some (u%"aa", 5501)] ∧
    [eraAt u%"ethiopic" 8 8 26, eraAt u%"ethiopic" 8 8 27] = [some (u%"aa", 5500), some (u%"am", 1)] := by decide +kernel

/-- spec 010 FR10, spec 017 FR4 (the row `hebrew`): Tishrei is the first month, and the leap month comes behind the fifth one. There is one era. -/
theorem hebrew_months :
    ((hebrew.months 5784).map fun m => (m.number, m.isLeap)) =
      [(1, false), (2, false), (3, false), (4, false), (5, false), (5, true), (6, false), (7, false), (8, false), (9, false), (10, false),
        (11, false), (12, false)] ∧
    (hebrew.months 5785).length = 12 ∧
      [firstOf hebrew 5784, firstOf hebrew 5785, firstOf hebrew 5786] = [(2023, 9, 16), (2024, 10, 3), (2025, 9, 23)] ∧
    [eraAt u%"hebrew" 2024 10 3, eraAt u%"hebrew" (-3761) 1 1] = [some (u%"am", 5785), some (u%"am", -1)] := by decide +kernel

/-- spec 010 FR10, spec 017 FR4 (the row `indian`): a calendar by the sun, with one era. -/
theorem indian_years : years.all (fun y => (indian.months y).length == 12) = true ∧
    [firstOf indian 1941, firstOf indian 1942] = [(2019, 3, 22), (2020, 3, 21)] ∧
    [eraAt u%"indian" 2020 3 21, eraAt u%"indian" 78 1 1] = [some (u%"shaka", 1942), some (u%"shaka", -1)] := by decide +kernel

/-- spec 010 FR10, spec 017 FR4 (the rows `islamic-civil` and `islamic-tbla`): the eleven leap years of 30, and the first day of each: a Friday,
0622-07-19, and the Thursday before. -/
theorem by_a_table_of_years :
    [islamicCivil, islamicTbla].all (fun C =>
      ((List.range' 1 30).filter fun y => total (C.months (y : Nat)) == 355) == [2, 5, 7, 10, 13, 16, 18, 21, 24, 26, 29]) = true ∧
    [firstOf islamicCivil 1, firstOf islamicTbla 1] = [(622, 7, 19), (622, 7, 18)] ∧
      ((islamicCivil.first 1 + 3) % 7 + 1, (islamicTbla.first 1 + 3) % 7 + 1) = (5, 4) ∧
    [eraAt u%"islamic-civil" 622 7 18, eraAt u%"islamic-civil" 622 7 19, eraAt u%"islamic-tbla" 622 7 18] =
      [some (u%"bh", 1), some (u%"ah", 1), some (u%"ah", 1)] := by decide +kernel

/-- spec 010 FR10, spec 017 FR4 (the row `islamic-umalqura`): the published years are 1300 to 1600, and all others are those of `islamic-civil`. -/
theorem of_mecca : (ummAlQura.start, ummAlQura.years.length) = (1300, 301) ∧
    ([-5, 0, 1, 1299, 1601, 5000].all fun y => decide (islamicUmalqura.first y = islamicCivil.first y) &&
      islamicUmalqura.months y == islamicCivil.months y) = true ∧
    (islamicUmalqura.months 1445).map (·.days) = [29, 30, 30, 30, 29, 30, 29, 29, 30, 29, 29, 30] ∧
    [firstOf islamicUmalqura 1445, firstOf islamicUmalqura 1446] = [(2023, 7, 19), (2024, 7, 7)] ∧
      islamicUmalqura.dateOf (dayOfISO 2024 3 11) = ⟨1445, 9, 1⟩ := by decide +kernel

/-- spec 010 FR10, spec 017 FR4 (the rows `chinese` and `dangi`): the published years are 1900 to 2102, and the arithmetic year is the one of ISO 8601
in which a year begins. There are no eras. -/
theorem by_the_moon_and_the_sun : (yearsOfChina.length, yearsOfKorea.length, years1900.length) = (191, 191, 12) ∧
    [firstOf chinese 1900, firstOf chinese 2024, firstOf chinese 2033] = [(1900, 1, 31), (2024, 2, 10), (2033, 1, 31)] ∧
    ((chinese.months 2033).map fun m => (m.number, m.isLeap)).getLast? = some (12, false) ∧
      ((chinese.months 2033).any fun m => m.isLeap && m.number == 11) = true ∧
    [chinese, dangi].all (fun C => years.all fun y => decide ((firstOf C y).1 = y)) = true ∧
    [eraAt u%"chinese" 2024 1 1, eraAt u%"dangi" 2024 1 1] = [none, none] := by decide +kernel

/-- The leap years that the authority of the Persian calendar has published for 1206 to 1498, as ICU4X's tests have them. -/
def published : List Nat := [
  1210, 1214, 1218, 1222, 1226, 1230, 1234, 1238, 1243, 1247, 1251, 1255, 1259, 1263, 1267, 1271, 1276, 1280, 1284, 1288, 1292, 1296, 1300, 1304,
  1309, 1313, 1317, 1321, 1325, 1329, 1333, 1337, 1342, 1346, 1350, 1354, 1358, 1362, 1366, 1370, 1375, 1379, 1383, 1387, 1391, 1395, 1399, 1403,
  1408, 1412, 1416, 1420, 1424, 1428, 1432, 1436, 1441, 1445, 1449, 1453, 1457, 1461, 1465, 1469, 1474, 1478, 1482, 1486, 1490, 1494, 1498]

/-- spec 010 FR10, spec 017 FR4 (the row `persian`): the leap years from 1206 to 1498 are the published ones. There is one era. -/
theorem persian_leap_years : ((List.range' 1206 293).filter fun y => total (persian.months (y : Nat)) == 366) = published ∧
    [firstOf persian 1, firstOf persian 1206, firstOf persian 1403, firstOf persian 1498] =
      [(622, 3, 21), (1827, 3, 22), (2024, 3, 20), (2119, 3, 21)] ∧
    [eraAt u%"persian" 2024 3 20, eraAt u%"persian" 622 3 20] = [some (u%"ap", 1403), some (u%"ap", 0)] := by decide +kernel

/-- spec 010 FR10 (`sup-temporal-calendar-date-records`, the last row): in each calendar there are leap years and others, and each leap year is longer
than every other one. The numbers are the days that the longest of the others and the shortest leap year have. -/
theorem leap_years : ruleOf.table.map (fun x =>
    let days (isLeap : Bool) := (years.filter fun y => x.2.isLeapYear y == isLeap).map fun y => total (x.2.months y)
    ((days false).max?, (days true).min?)) =
    [(some 365, some 366), (some 355, some 383), (some 365, some 366), (some 355, some 383), (some 365, some 366), (some 365, some 366),
      (some 365, some 366), (some 355, some 383), (some 365, some 366),
      (some 354, some 355), (some 354, some 355), (some 354, some 355), (some 365, some 366), (some 365, some 366), (some 365, some 366)] :=
        by decide +kernel

end EcmaEngine.CalendarsTest
