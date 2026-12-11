# How to write a chapter

Each chapter explains one folder of `LeanInterp/` in informal mathematics. A reader who knows
neither Lean nor the paper should follow it. A reader who knows the paper should find every result
with its Lean name.

## What a chapter contains

1. An opening paragraph. Say what the paper studies, why it is hard, and what the chapter covers.
2. One section per part of the paper, in the paper's order. Each section states:
   - every definition of the formalization, in ordinary notation;
   - every theorem, proposition and lemma that the folder's `STATUS.md` lists, with the paper's
     numbering ("Theorem 21 of Geiger et al.");
   - a proof idea in one to three sentences for the main results, not a full proof;
   - every counterexample, with the concrete numbers;
   - every open problem, stated as an `openproblem`.
3. A closing section on the hypotheses we added and the errors we found, if any.

Helper lemmas that exist only to make a proof go through are left out.

## Linking to the code

Put `\lean{Full.Lean.Name}` as the last line inside each definition or result. It prints the Lean
name at the right margin. Use `\leanfile{Folder/File.lean}` once per section for the main file. Use
only names that exist: copy them from the `.lean` file or the `STATUS.md`, never from memory.

## Notation

Use the macros of `notation.tex` (`\Dist`, `\kernel`, `\KL`, `\M`, `\Low`, `\High`, `\cond`,
`\Texts`, `\DStoch`, and the others). Choose the notation a mathematician would expect, not the
Lean spelling: `\Vals(X)` rather than `Val X`, `\cond{y}{x}` rather than `prob y x`. Introduce
each symbol in words before using it. If a chapter needs a macro the shared file lacks, define it
at the top of the chapter with `\providecommand` and a comment. A macro that two chapters need
moves to `notation.tex`.

## Voice

- One idea per sentence. Subject first, verb second. Active voice with "we".
- Two short sentences beat one long one. No stacked subordinate clauses.
- Bold a term and define it where it first appears.
- No em dashes. No "X, not Y" punch lines, no clefts ("what this shows is"), no fragments for
  effect, no personification. No thereby, wherein, moreover, furthermore, hence, whereby.
- State choices without justifying them. Do not describe how the formalization was made: no
  process history, no agents, no build notes.
- Sentence case headings.

## Building and checking

`make chapter CH=<name>` builds one chapter into `build/chapter-<name>.pdf`. `make` builds the
whole document into `build/main.pdf`. A chapter is done when it builds with no errors and no
undefined references, and when its rendered pages have been looked at.
