//! What RFC 1951 and RFC 7932 have in the same form: tables of codes that stand for a range of numbers, and how numbers are stored.

use anyhow::{Context as _, Result, ensure};
use rfc_text::phrases::number;
use rfc_text::reading::Reading;
use rfc_text::tables::Columns;

/// `67-82`, `10..13`, `0 - 143`, `258`, or `11,12` for two that follow one another.
pub fn range(text: &str) -> Result<(u64, u64)> {
    if let Some((first, last)) = text.split_once(',') {
        let (first, last) = (number(first)?, number(last)?);
        ensure!(last == first + 1, "`{text}` do not follow one another");
        return Ok((first, last));
    }
    match text.split_once("..").or_else(|| text.split_once('-')) {
        Some((first, last)) => Ok((number(first)?, number(last)?)),
        None => Ok((number(text)?, number(text)?)),
    }
}

/// How many hundredths `3.75` has.
pub fn hundredths(text: &str) -> Result<u64> {
    let (whole, part) = text.split_once('.').with_context(|| format!("`{text}` has no point"))?;
    ensure!(part.len() == 2, "`{text}` has not two digits behind its point");
    Ok(100 * number(whole)? + number(part)?)
}

/// The first number and the extra bits of each code. The codes follow one another from `code` on, and their numbers from `next` on:
/// each code has as many as its extra bits can say, but for `short`, which has one less.
pub fn ranges(table: &Columns, mut code: u64, mut next: u64, short: Option<u64>) -> Result<Vec<[u64; 2]>> {
    let mut found = Vec::new();
    for row in table.side_by_side(3)? {
        let [own, bits, numbers] = row else { unreachable!("three cells") };
        let (bits, (first, last)) = (number(bits)?, range(numbers)?);
        ensure!(number(own)? == code, "the code {own} is where {code} should be");
        let count = (1 << bits) - u64::from(short == Some(code));
        ensure!(
            (first, last) == (next, next + count - 1),
            "the code {code} has not {next} to {}",
            next + count - 1
        );
        found.push([first, bits]);
        (code, next) = (code + 1, last + 1);
    }
    Ok(found)
}

/// How bytes are drawn, and the two bytes of the example: "the decimal number 520 is stored as". Gives the bytes, for a test.
pub fn conventions(rfc: &mut Reading, section: &str, has_boxes: bool) -> Result<String> {
    if has_boxes {
        // `rfc_text::tables::Bytes` reads both kinds of boxes. In RFC 1951 the words before the first one are a part of the title.
        rfc.leave(section, "+---+ | | <-- the vertical bars might be missing +---+", "the box of a byte")?;
        rfc.says(section, "represents one byte; a box like this:")?;
        rfc.leave(section, "+==============+ | | +==============+", "the box of a number of bytes")?;
        rfc.says(section, "represents a variable number of bytes.")?;
    }
    let numbers = rfc.boxed(section, &["76543210"])?;
    ensure!(numbers.rows.is_empty(), "the numbers of the bits have a row more");
    // RFC 9841 says how many bits the number has.
    let example = rfc.numbers::<1>(section, "For example, the decimal number {n} is stored as:");
    let [example] = example
        .or_else(|_| rfc.numbers::<1>(section, "For example, the decimal 16-bit number {n} is stored as:"))?;
    let drawn = rfc.bits(section)?;
    let [first, second] = drawn.values()?[..] else {
        anyhow::bail!("{} bytes, and not two", drawn.bytes.len())
    };
    ensure!(
        drawn.above.iter().flat_map(|line| line.split_whitespace()).eq(["0", "1"]),
        "the two bytes have other numbers"
    );
    // Below each byte stands what it counts: as many ones, or as many times 256. Both together are the number.
    let mut sum = 0;
    let mut whats = Vec::new();
    for ((at, said), (i, byte)) in drawn.arrows()?.iter().zip([first, second].iter().enumerate()) {
        ensure!(at / 9 == i, "`{said}` stands below another byte");
        let (what, value) =
            said.split_once(" significant byte = ").context("another sentence below a byte")?;
        let factors = value.split(['x', '*']).map(|one| number(one.trim())).collect::<Result<Vec<_>>>()?;
        let one = if what == "more" { 256 } else { 1 };
        ensure!(
            factors == if one == 1 { vec![u64::from(*byte)] } else { vec![u64::from(*byte), one] },
            "the byte {byte} is not `{said}`"
        );
        sum += u64::from(*byte) * one;
        whats.push(what.to_string());
    }
    whats.sort_unstable();
    ensure!(whats == ["less", "more"] && sum == example, "{first} and {second} are not {example}");
    Ok(format!("([{first}, {second}], {example})"))
}

/// Rows with a first and a last code each, whose codes follow from their lengths by the two rules of RFC 1951 §3.2.2: how many symbols
/// each row has, and with how many bits. The codes that the text shows are held to those that follow.
pub fn rows_with_codes(table: &Columns) -> Result<Vec<[u64; 2]>> {
    let mut rows = Vec::new();
    for pair in table.rows.chunks(2) {
        let [first, second] = pair else { anyhow::bail!("a row without its last code") };
        ensure!(second[0].is_empty() && second[1].is_empty(), "a row has two lines");
        let code = first[2].strip_suffix(" through").context("no `through`")?;
        rows.push((
            range(&first[0].replace(' ', ""))?,
            number(&first[1])?,
            code.to_string(),
            second[2].clone(),
        ));
    }
    let mut next = 0;
    for ((first, last), bits, from, to) in &rows {
        ensure!(*first == next, "the values {first} to {last} do not follow {next}");
        next = last + 1;
        let mut code = 0;
        // The smallest code of a length is after all shorter ones; equal lengths go by their values.
        for ((a, b), other, ..) in &rows {
            if other < bits {
                code += (b - a + 1) << (bits - other);
            } else if other == bits && b < first {
                code += b - a + 1;
            }
        }
        let shown = |code: u64| format!("{code:0width$b}", width = usize::try_from(*bits).unwrap_or(0));
        ensure!(
            *from == shown(code) && *to == shown(code + last - first),
            "the codes of {first} to {last} are others"
        );
    }
    Ok(rows.iter().map(|((first, last), bits, ..)| [last - first + 1, *bits]).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use rfc_text::pages::Paragraph;

    fn columns(text: &str) -> Columns {
        Columns::read(&Paragraph::of(text.lines().map(str::to_string).collect())).unwrap()
    }

    /// spec 062 FR8, FR10: the numbers of a table follow one another, and each code has as many as its bits say.
    #[test]
    fn ranges_have_no_gaps() {
        const TABLE: &str = "Code Bits Lengths  Code Bits Lengths\n---- ---- -------  ---- ---- -------\n  7    0    3        9    \
                             2   6..9\n  8    1    4,5     10    1   10-10";
        assert_eq!(ranges(&columns(TABLE), 7, 3, Some(10)).unwrap(), [[3, 0], [4, 1], [6, 2], [10, 1]]);
        assert!(
            ranges(&columns(TABLE), 7, 3, None).is_err() && ranges(&columns(TABLE), 7, 4, Some(10)).is_err()
        );
        assert!(ranges(&columns(TABLE), 6, 3, Some(10)).is_err());
        assert!(ranges(&columns(&TABLE.replace("6..9", "6..8")), 7, 3, Some(10)).is_err());
        assert!(ranges(&columns(&TABLE.replace("4,5 ", "4,6 ")), 7, 3, Some(10)).is_err());
        for wrong in ["1-2-3", "a", "1..2..3", "1.2", "3,5", "1...2"] {
            assert!(range(wrong).is_err(), "{wrong}");
        }
        assert_eq!((range("0 - 143").unwrap(), range("4,5").unwrap()), ((0, 143), (4, 5)));
    }

    /// spec 062 FR8: the codes that the text shows are those that follow from the lengths.
    #[test]
    fn codes_follow_from_their_lengths() {
        const TABLE: &str = "Value   Bits   Codes\n-----   ----   -----\n0 - 1    2     10 through\n               11\n2 - 2    1     \
                             0 through\n               0";
        assert_eq!(rows_with_codes(&columns(TABLE)).unwrap(), [[2, 2], [1, 1]]);
        for (from, to) in
            [("10 through", "01 through"), ("               11", "               10"), ("2 - 2", "3 - 3")]
        {
            assert!(rows_with_codes(&columns(&TABLE.replace(from, to))).is_err(), "{to}");
        }
    }
}
