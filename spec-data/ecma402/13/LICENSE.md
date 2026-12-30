# What is here of ECMA-402's text

The files in this directory were written for this project. None of them has words of the text that they are about,
[ECMA-402](https://github.com/tc39/ecma402), 13th edition:

- `about.txt` says which text that is, and which edition of ECMA-262 it goes with.
- `phrasebook.txt` says what a wording means in this project's notation, and where in the text it stands: the id of the section, the line and
  the column, and a number that is made of the words there.
- `corrections.txt` names steps by their place and such a number, and has the step that runs instead, in the notation.
- `marks.txt` says by the place of a sentence what makes it true here.

That is by [spec 003](../../../specs/003-repository-and-tooling/spec.md) (FR14, DEC-9). The generator reads the text itself from its pinned
copy, which is not in this repository: `external.toml` says where it is from. That copy has a file `LICENSE.md` that says which policies of
Ecma International hold for the text, and they hold for it.
