# Reading guide

This library is written for readers who know neither Lean nor the papers. This guide shows how to
read a Lean file here, and where to start for each kind of reader.

## Where to start

| If you want to | Start with |
|---|---|
| See what a paper's formalization covers | The paper's `STATUS.md`, section "How to read this formalization" |
| See how the papers relate | [`CONNECTIONS.md`](CONNECTIONS.md) |
| See what we found wrong in the papers | [`FINDINGS.md`](FINDINGS.md) |
| Find a specific definition or theorem | The paper's `STATUS.md`. It maps each numbered item of the paper to its Lean name and file. |
| Browse the code with links between names | The API docs at <http://www.unrulyabstractions.com/lean-interp/> |
| Learn the core idea in one file | `LeanInterp/CausalAbstraction/CausalModel.lean`, then `Intervention.lean` |
| Add to the library | [`CONTRIBUTING.md`](../CONTRIBUTING.md) |

## How a file is laid out

Every file opens with a **module docstring**, between `/-!` and `-/`. It names the paper section
the file formalizes and explains the idea in plain words. Read it first. Often it is all you need.

Then come definitions and theorems. Each carries a **docstring**, between `/--` and `-/`, that
cites the paper's numbering, for example "Definition 2.4". The docstring says in words what the
Lean statement says in symbols.

## Reading a definition

This is Geiger et al.'s causal model, from `LeanInterp/CausalAbstraction/CausalModel.lean`.

```lean
/-- A family of **mechanisms** (Definition 5): for each variable `X`, a function `F_X` from
total settings to values of `X`. ... -/
abbrev Mechanisms := ∀ X, TotalSetting Val → Val X

/-- A **deterministic causal model** (Definition 5) over the signature `(V, Val)`.
It is nothing more than a family of mechanisms. ... -/
structure CausalModel where
  /-- The mechanism `F_X` of each variable `X`. -/
  mech : Mechanisms Val
```

`∀ X, A → B` is a family of functions: for each variable `X`, a function from `A` to `B`. Here
`A` is a total setting (a value for every variable) and `B` is the set of values of `X`. A
`structure` bundles data, like a record. Each line `name : type` is one field.

A `def` defines a value or a function. An `abbrev` is a short name for an existing definition.
A `def ... : Prop` defines a statement, which may be true or false. We use such statements to
name results we have not proved yet. Each one is listed as open in its `STATUS.md`.

## Reading a theorem

This theorem, from `LeanInterp/CausalAbstraction/Intervention.lean`, says that two hard
interventions on different variables can be applied in either order.

```lean
/-- Two atomic hard interventions on different variables commute (Definition 16(a), syntax). -/
theorem single_mul_comm [DecidableEq V] {X Y : V} (h : X ≠ Y) (x : Val X) (y : Val Y) :
    single X x * single Y y = single Y y * single X x := by
  ...
```

`single X x` is the intervention that sets `X` to `x`, and `*` applies one intervention after
another.

The part before `:=` is the statement. Everything after `:= by` is the proof, which Lean checks.
You can skip the proof. If the file builds, the proof is correct.

- Each `(h : ...)` before the colon is a **hypothesis**. Here `h : X ≠ Y` says the variables
  differ. Names in curly braces `{X Y : V}` are filled in by Lean. Square brackets
  `[DecidableEq V]` ask for a technical property, here that equality of variables can be tested.
- `↔` reads "if and only if". `→` reads "implies". `∀ c,` reads "for every `c`". `∃ c,` reads
  "there is a `c`". `¬` reads "not".
- `Finset.sum s f` and `∑ x ∈ s, f x` are finite sums.

## What the status words mean

| Status | Meaning |
|---|---|
| proved | Lean checks the statement, with no unproved step. |
| sanity check | A small example that shows the hypotheses of a theorem can hold, so the theorem is not vacuous. |
| counterexample | A concrete case where a claim fails. When the claim is a paper's, the case meets every hypothesis the paper states. |
| open | Stated as a named `Prop` but not proved. |
| out of scope | Not formalized, with the reason given. |
| analogy | A link we describe in words but do not state as a theorem. |

## How we keep the library honest

- No `sorry`, `admit` or new axiom appears on the main branch. Every theorem is fully checked.
- A theorem whose hypotheses could never hold would be true for no reason. Each such theorem has a
  sanity check that shows its hypotheses can hold.
- We say a paper is wrong only with a counterexample that meets the paper's own hypotheses.
- `VERIFICATION_LOG.md` records each independent check and its result, including what was not
  checked.
