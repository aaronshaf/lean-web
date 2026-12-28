//! Choices that are the same for the same seed.

/// A generator of pseudo-random numbers (SplitMix64).
pub struct Random(pub u64);

impl Random {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number below `end`.
    pub fn below(&mut self, end: usize) -> usize {
        usize::try_from(self.next() % (end.max(1) as u64)).unwrap_or(0)
    }

    /// A number from `first` to `last`.
    pub fn within(&mut self, first: usize, last: usize) -> usize {
        first + self.below(last - first + 1)
    }

    /// A number of up to `bits` bits, but never of more than `most`, and mostly of fewer.
    pub fn small(&mut self, bits: usize, most: usize) -> usize {
        let size = self.within(0, most).min(bits);
        self.below(1 << size)
    }

    /// True so many times out of a hundred.
    pub fn percent(&mut self, times: usize) -> bool {
        self.below(100) < times
    }

    pub fn byte(&mut self) -> u8 {
        self.next().to_be_bytes()[0]
    }

    pub fn pick<'a, T>(&mut self, of: &'a [T]) -> &'a T {
        &of[self.below(of.len())]
    }
}

/// A text of one of the kinds that compressors tell apart: noise, few letters, repetitions, one byte, words, and the markup
/// that Brotli has words for.
pub fn text(random: &mut Random) -> Vec<u8> {
    let size = *random.pick(&[0, 1, 2, 3, 5, 10, 30, 100, 300, 1_000, 3_000]);
    let mut text = Vec::with_capacity(size);
    match random.below(6) {
        0 => text.extend((0..size).map(|_| random.byte())),
        1 => {
            let letters = random.within(2, 7);
            text.extend((0..size).map(|_| b'a' + u8::try_from(random.below(letters)).unwrap_or(0)));
        }
        2 => {
            while text.len() < size {
                if text.len() > 4 && random.percent(60) {
                    let (distance, length) = (random.within(1, text.len()), random.within(3, 40));
                    for _ in 0..length.min(size - text.len()) {
                        text.push(text[text.len() - distance]);
                    }
                } else {
                    text.push(random.byte());
                }
            }
        }
        3 => text = vec![random.byte(); size],
        4 => {
            const MARKUP: [&str; 16] = [
                "<div class=\"",
                "</div>\n",
                "<a href=\"http://",
                "function",
                "return ",
                "Content",
                "<p>",
                "</p>\n",
                " style=\"",
                "document",
                "international",
                "Information",
                ".com/",
                "width",
                " the ",
                "\">",
            ];
            while text.len() < size {
                text.extend(random.pick(&MARKUP).bytes());
                if random.percent(20) {
                    text.push(random.byte());
                }
            }
            text.truncate(size);
        }
        _ => {
            const WORDS: [&str; 10] =
                ["the ", "of ", "and ", "a ", "to ", "in ", "is ", "you ", "that ", "it "];
            while text.len() < size {
                text.extend(random.pick(&WORDS).bytes());
            }
            text.truncate(size);
        }
    }
    text
}

/// A stream with something wrong: other bits or bytes, some missing, or some more.
pub fn damage(random: &mut Random, stream: &[u8]) -> Vec<u8> {
    let mut stream = stream.to_vec();
    if stream.is_empty() {
        return stream;
    }
    let place = random.below(stream.len());
    let bit = |random: &mut Random| 1 << random.below(8);
    match random.below(8) {
        0 => {
            for _ in 0..random.within(1, 3) {
                let place = random.below(stream.len());
                stream[place] ^= bit(random);
            }
        }
        1 => stream.truncate(place),
        2 => stream[place] = random.byte(),
        3 => drop(stream.remove(place)),
        4 => stream.insert(place, random.byte()),
        5 => stream.extend([random.byte(), random.byte()]),
        // Headers are at the beginning.
        6 => {
            let place = random.below(stream.len().min(12));
            stream[place] ^= bit(random);
        }
        _ => {
            let end = random.within(place, stream.len());
            let again = stream[place..end].to_vec();
            stream.splice(end..end, again);
        }
    }
    stream
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR5: a seed gives the same cases everywhere, and they are of every size.
    #[test]
    fn seeds_give_the_same_cases() {
        let cases = |seed: u64| -> Vec<Vec<u8>> {
            let mut random = Random(seed);
            let texts = (0..200).map(|_| {
                let text = text(&mut random);
                damage(&mut random, &text)
            });
            texts.collect()
        };
        assert_eq!(cases(1), cases(1));
        assert_ne!(cases(1), cases(2));
        let sizes: Vec<usize> = cases(3).iter().map(Vec::len).collect();
        assert!(sizes.contains(&0) && sizes.iter().any(|size| *size > 2_000), "{sizes:?}");
    }
}
