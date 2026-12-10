# Verification log

Each entry: date, output, how it was verified, result (VERIFIED, UNVERIFIED or BROKEN).

- 2026-12-10. Project scaffold (Lake project, Mathlib v4.37.0-rc2, four placeholder roots). Ran `lake build`: 13 jobs, success. VERIFIED.
- 2026-12-10. Wanderings §5–7 at main 0c71ac9. Ran `lake build` in the main checkout: "Build completed successfully (18417 jobs)". Grepped LeanInterp/ for sorry/admit/axiom: no matches. Independent verifier on 0c71ac9 is still running. Status: build and grep VERIFIED; faithfulness to the paper UNVERIFIED.
- 2026-12-10. Wanderings §5–7 at 0c71ac9, independent verifier. Build VERIFIED (18417 jobs). `#print axioms` on all 112 public theorems: only propext, Classical.choice, Quot.sound; no sorryAx. VERIFIED. All 232 STATUS names resolve. VERIFIED. Docstrings: one private lemma and some fields lack them. BROKEN (minor). Faithfulness: 40+ rows match the paper. Eq. 5.9 row is vacuous, three docstrings overclaim (5.2, 5.12 round trip, per-case effect bound). BROKEN. Gaps list: 7 of 10 supported, gaps 4, 6, 8 need rewording. BROKEN. Fixes sent back to the Wanderings agent.
