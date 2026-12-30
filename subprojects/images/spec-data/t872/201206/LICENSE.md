# License of the files in this directory

These files are about [Recommendation ITU-T T.872](https://www.itu.int/rec/T-REC-T.872/en) of June 2012, which is also ISO/IEC 10918-6. The text is the ITU's and ISO's, who keep all rights, and nothing of it is here: no sentence, no table and no figure.

`marks.txt` says for each paragraph of ITU-T T.872, by its place, which definition of this library does what it says, with a number that is computed from its words. `readings.txt` says who has compared the two. Both are this project's own work, under the MIT license of the repository.

To read the paragraphs beside their marks, run `cargo run -p images-texts -- units t872`, which takes the words from your own copy of the text.
