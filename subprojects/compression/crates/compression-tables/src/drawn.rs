//! The trees that RFC 1951 §3.2.1 and RFC 7932 §3.1 draw:
//!
//! ```text
//!       /\
//!      0  1
//!     /    \
//!    A     /\
//!         0  1
//!        /    \
//!       D      C
//! ```

use anyhow::{Context as _, Result, ensure};

/// The leaves of a tree, each with its code: "the sequence of 0's and 1's on the edges leading from the root to the leaf labeled with that
/// symbol". The tree is drawn again from what was read, and has to be the one of the text.
pub fn leaves(drawing: &[String]) -> Result<Vec<(char, String)>> {
    let start = drawing.first().and_then(|line| line.find("/\\")).context("no tree")?;
    let mut again = vec![Vec::new(); drawing.len()];
    let mut found = Vec::new();
    node(drawing, (0, start), String::new(), &mut again, &mut found)?;
    for (own, line) in again.iter().zip(drawing) {
        let own: String = own.iter().collect();
        ensure!(own == *line, "`{line}` was read as `{own}`");
    }
    found.sort_unstable();
    Ok(found)
}

/// The sign at a place of the drawing.
fn sign(drawing: &[String], (line, column): (usize, usize)) -> Option<char> {
    drawing.get(line)?.chars().nth(column)
}

/// Reads the node whose edges begin at this place, and what is below it: the numbers of the edges, their ends, and two leaves or nodes.
fn node(
    drawing: &[String],
    (line, column): (usize, usize),
    code: String,
    again: &mut [Vec<char>],
    found: &mut Vec<(char, String)>,
) -> Result<()> {
    let left = column.checked_sub(3).context("a tree goes over the left end")?;
    for (down, at, sign) in [(0, 3, '/'), (0, 4, '\\'), (1, 2, '0'), (1, 5, '1'), (2, 1, '/'), (2, 6, '\\')] {
        put(again, (line + down, left + at), sign)?;
    }
    // On the right a leaf stands below the end of its edge, and a node one place before that.
    for (edge, leaf, below) in [('0', left, left), ('1', left + 7, left + 6)] {
        let code = format!("{code}{edge}");
        if sign(drawing, (line + 3, below)) == Some('/') {
            node(drawing, (line + 3, below), code, again, found)?;
        } else {
            let symbol = sign(drawing, (line + 3, leaf)).filter(char::is_ascii_uppercase);
            let symbol = symbol.context("an edge without an end")?;
            put(again, (line + 3, leaf), symbol)?;
            found.push((symbol, code));
        }
    }
    Ok(())
}

fn put(again: &mut [Vec<char>], (line, column): (usize, usize), sign: char) -> Result<()> {
    let line = again.get_mut(line).context("a tree goes over the lower end")?;
    if line.len() <= column {
        line.resize(column + 1, ' ');
    }
    line[column] = sign;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const TREE: &str = "        /\\\n       0  1\n      /    \\\n     /\\     B\n    0  1\n   /    \\\n  A     /\\\n       0  1\n      /    \\\n     D      C";

    /// spec 062 FR8, FR10: a tree gives each leaf the numbers of its edges, and one with any other sign is refused.
    #[test]
    fn trees_are_read_as_drawn() {
        let read = |text: &str| leaves(&text.lines().map(str::to_string).collect::<Vec<_>>());
        let own: Vec<String> =
            read(TREE).unwrap().iter().map(|(symbol, code)| format!("{symbol} {code}")).collect();
        assert_eq!(own, ["A 00", "B 1", "C 011", "D 010"]);
        for (at, sign) in TREE.char_indices().filter(|(_, sign)| *sign != '\n') {
            let mut other = TREE.to_string();
            other.replace_range(at..=at, if sign == '1' { "0" } else { "1" });
            assert!(read(&other).is_err(), "{other}");
        }
        assert!(read(&TREE.replace("     D      C", "     D")).is_err() && read("").is_err());
    }
}
