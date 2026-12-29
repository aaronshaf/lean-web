//! The example of RFC 7932 §2: the commands of a meta-block, their symbols by the blocks of each category, and "the physical layout" of
//! all of it with the block switches. The layout that the text prints is the one that follows from the other two.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::phrases::number;
use rfc_text::reading::Reading;

use crate::lean::{Module, list, tuples};

/// The categories by the names that their symbols have, in the order in which the example gives their blocks.
const CATEGORIES: [&str; 3] = ["IaC", "L", "D"];

/// `(category, number, 0)` for a symbol, and `(category, block type, block count)` for a block switch, which has at least one element.
type Element = [u64; 3];

/// `IaC0`, `L3` or `D1`.
fn symbol(text: &str) -> Result<Element> {
    let at = text.find(|c: char| c.is_ascii_digit()).with_context(|| format!("`{text}` has no number"))?;
    let category = CATEGORIES.iter().position(|name| *name == &text[..at]);
    let category = category.with_context(|| format!("`{text}` is of no category"))?;
    Ok([category as u64, number(&text[at..])?, 0])
}

/// The groups of a line, `(a, b)(c)` or `[a][b, c]`, each a list of symbols.
fn groups(line: &str, [open, close]: [char; 2]) -> Result<Vec<Vec<Element>>> {
    let inside = line.trim().strip_prefix(open).and_then(|line| line.strip_suffix(close));
    let inside = inside.with_context(|| format!("`{line}` is no series of groups"))?;
    let between = format!("{close}{open}");
    inside.split(&between).map(|group| group.split(", ").map(symbol).collect()).collect()
}

/// The elements of a layout: symbols, and `LBlockSwitch(1, 3)`, all with spaces between them.
fn layout(text: &str) -> Result<Vec<Element>> {
    let line = text.split_whitespace().collect::<Vec<_>>().join(" ").replace(", ", ",");
    line.split(' ')
        .map(|word| {
            let Some((name, rest)) = word.split_once("BlockSwitch(") else { return symbol(word) };
            let (block, count) =
                rest.strip_suffix(')').and_then(|rest| rest.split_once(',')).context("no pair")?;
            let category = CATEGORIES.iter().position(|own| *own == name).context("no category")?;
            Ok([category as u64, number(block)?, number(count)?])
        })
        .collect()
}

/// Where the block switches of some commands are: "Whenever an element of a category is needed, and the block count for that category
/// has reached zero, then a new block type and count are read from the stream just before reading that next element".
fn with_switches(commands: &[Vec<Element>], blocks: &[Vec<[u64; 2]>]) -> Result<Vec<Element>> {
    let mut out = Vec::new();
    // The next block of each category, and how many elements the current one has left.
    let mut at = vec![(1, 0); blocks.len()];
    for (own, blocks) in at.iter_mut().zip(blocks) {
        own.1 = blocks.first().context("a category without a block")?[1];
    }
    for element in commands.iter().flatten() {
        let category = usize::try_from(element[0])?;
        let (next, left) = &mut at[category];
        if *left == 0 {
            let [block, count] = *blocks[category].get(*next).context("no block for a symbol")?;
            out.push([element[0], block, count]);
            (*next, *left) = (*next + 1, count);
        }
        *left -= 1;
        out.push(*element);
    }
    Ok(out)
}

/// Reads the example and writes it.
pub fn example(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let commands = groups(&rfc.paragraph("§2", "(IaC0, L0")?.text(), ['(', ')'])?;
    let mut blocks = Vec::new();
    for (category, (beginning, what)) in
        [("[IaC0, IaC1]", "insert-and-copy"), ("[L0, L1]", "literals"), ("[D0]", "distances")]
            .into_iter()
            .enumerate()
    {
        let line = rfc.paragraph("§2", beginning)?.text();
        let (symbols, types) = line.split_once("<--").context("no types next to the blocks")?;
        let own = groups(symbols, ['[', ']'])?;
        let types = types.trim().strip_prefix(&format!("{what}: block types ")).context("other blocks")?;
        let types = types.replace("and", ",");
        let types: Vec<u64> = types
            .split(',')
            .map(str::trim)
            .filter(|one| !one.is_empty())
            .map(number)
            .collect::<Result<_>>()?;
        ensure!(types.len() == own.len(), "{} types for {} blocks", types.len(), own.len());
        // The symbols of the category are those of the commands, in their order.
        let all: Vec<Element> =
            commands.iter().flatten().filter(|element| element[0] == category as u64).copied().collect();
        ensure!(own.concat() == all, "the blocks of {what} have other symbols than the commands");
        blocks
            .push(types.iter().zip(&own).map(|(block, own)| [*block, own.len() as u64]).collect::<Vec<_>>());
    }
    let printed = layout(&rfc.paragraph("§2", "IaC0 L0 L1")?.text())?;
    let follows = with_switches(&commands, &blocks)?;
    if printed != follows {
        bail!("the layout is {printed:?}, and by the blocks it is {follows:?}");
    }
    let about = "The first block of each category in the example of §2, which are the insert-and-copy lengths, the literals and the \
                 distances: its type, and how many elements it has.";
    let first: Vec<[u64; 2]> = blocks.iter().map(|blocks| blocks[0]).collect();
    out.define("firstBlocks", about, "List (Nat × Nat)", list(&tuples(&first), 4));
    let about = "\"the physical layout of the meta-block\" (§2): each element has the number of its category, and then a symbol its \
                 number and 0, and a block switch the block type and the block count.";
    out.define("layout", about, "List (Nat × Nat × Nat)", list(&tuples(&printed), 8));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR10: symbols, groups and block switches are read as the example has them, and nothing else is.
    #[test]
    fn elements_are_read() {
        assert_eq!(symbol("IaC12").unwrap(), [0, 12, 0]);
        assert_eq!(
            groups("(IaC0, L0)(D1)", ['(', ')']).unwrap(),
            [vec![[0, 0, 0], [1, 0, 0]], vec![[2, 1, 0]]]
        );
        assert_eq!(layout("L0 LBlockSwitch(1, 3)\n  D2").unwrap(), [[1, 0, 0], [1, 1, 3], [2, 2, 0]]);
        for wrong in ["X0", "L", "LBlockSwitch(1)", "MBlockSwitch(1, 2)", "LBlockSwitch(1, 2"] {
            assert!(layout(wrong).is_err(), "{wrong}");
        }
        assert!(groups("(L0", ['(', ')']).is_err() && groups("[L0]", ['(', ')']).is_err());
    }

    /// spec 062 FR10: a switch is right before the element that needs it, and not after the last one of the block before.
    #[test]
    fn switches_are_before_the_next_element() {
        let commands = groups("(IaC0, L0, D0)(IaC1, L1)", ['(', ')']).unwrap();
        let blocks = [vec![[0, 1], [1, 1]], vec![[0, 1], [1, 2]], vec![[0, 1]]];
        let expected = layout("IaC0 L0 D0 IaCBlockSwitch(1, 1) IaC1 LBlockSwitch(1, 2) L1").unwrap();
        assert_eq!(with_switches(&commands, &blocks).unwrap(), expected);
        assert!(with_switches(&commands, &[vec![[0, 1]], vec![[0, 2]], vec![[0, 1]]]).is_err());
    }
}
