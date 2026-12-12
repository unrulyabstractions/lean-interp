# Decomposition tree format

One curated tree per file, `ui/trees/<tree-id>.json`. The build step
(`ui/scripts/build_site.py`) checks every field below and fails on any error.

```json
{
  "id": "identifiability-circuit",
  "topic": "Identifiability",
  "title": "The circuit is not unique",
  "paper": "Méloux et al., Is Mechanistic Interpretability Identifiable? (arXiv:2502.20914), question (i)",
  "root": { "...a node..." }
}
```

A node:

```json
{
  "id": "two-circuits",
  "title": "Two different perfect circuits",
  "idea": "One or two precise sentences. Inline math as $x^2$.",
  "notation": "C_{\\text{full}} \\neq C_{\\text{cut}},\\quad \\operatorname{err}(C)=0",
  "example": "A tiny numeric illustration with inline math, e.g. on input $(1,1)$ the logit is $2-2=0<\\tfrac12$.",
  "lean": ["Identifiability.cutCircuit_isPerfect"],
  "children": []
}
```

* `id`: unique inside the tree, lowercase letters, digits and `-`.
* `idea`: what the node says, in one or two sentences. Never claim more than the Lean proves.
* `notation`: one KaTeX display formula, without `$` delimiters. A handwave sketch, not the full statement.
* `example`: small made-up numbers. Every number is checked by `ui/checks/<tree-id>.py`, which defines
  one function `check_<node id with - replaced by _>()` per node that has an example. The function
  recomputes the numbers (use `fractions.Fraction` or `math`) and `assert`s them. A node whose example
  cannot be checked by script sets `"example_unchecked": "<reason>"` instead; the site marks it.
* `lean`: fully qualified Lean names (namespace included). The first is the node's main declaration.
  The site attaches its signature, docstring, file, lines and a GitHub link from the extracted data.
  Internal nodes may list the declarations that state the component; leaves must list at least one.
* `children`: 2 to 5 nodes per level, curated: group raw dependencies into meaningful components.
  A leaf's Lean names can be expanded in the site down to the raw dependency graph.

Writing: short sentences, one idea each, active voice with "we", plain words, no em dashes, no hype.
