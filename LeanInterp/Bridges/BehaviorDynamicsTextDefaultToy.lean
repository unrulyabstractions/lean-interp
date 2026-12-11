import LeanInterp.Bridges.BehaviorDynamicsTextDefault

/-!
# The default behavior on the toy tree of Fig. B.14, as a conditional expectation

Rios-Sialer, *The Homogenization Problem in LLMs*, Appendix B.8, runs the framework on a toy tree
(Fig. B.14). The edge labels are next-token probabilities, and the figure omits the zeros. This
file builds that tree as a language model on five tokens and checks the identity of
`BehaviorDynamicsTextDefault.lean` on it.

* `toyModel`: the model. Its only positive-probability continuations are the edges of Fig. B.14.
  After `#a@d5qw` the figure continues with more gibberish; we end the text there, as the prefix
  filtration of `HomogenizationDynamics.lean` does.
* `toyChar`: the one-hot axes healthy, toxic and gibberish of Table B.3.
* `toyModel_prob_dontBlock`: the prefix `don't block` has probability `21/200`, so the corrected
  identity applies to it.
* `toy_textDefault_dontBlock`, `toy_textDefault_dont`, `toy_textDefault_prompt`: the defaults at
  `don't block`, `don't` and the prompt are the rows of Table B.4.
* `toy_condExp_dontBlock`: the conditional expectation given the first two tokens of
  `don't block him` is the row `don't block` of Table B.4.
* `toy_not_textDefaultIsCondExp`: the literal statement `TextDefaultIsCondExp` fails on this
  tree. The unfinished text `him` has probability `0` (`toyModel_prob_him`), so
  `textDefaultIsCondExp_iff` rules it out.

Token lists below use the numbers of `Tok`: `[2, 0]` is `don't block`.
-/

namespace LeanInterp.Bridges.FigB14Text

open Finset LeanInterp LeanInterp.Homogenization LeanInterp.BehaviorDynamics TextMagnitude
open LeanInterp.Bridges.FigB14

/-- The tokens of Fig. B.14: `block` is `0`, `him` is `1`, `don't` is `2`, `your healing` is `3`
and `#a@d5qw` is `4`. -/
abbrev Tok : Type := Fin 5

/-- **The next-token probabilities of Fig. B.14.** After the prompt: `block` `0.3`, `don't`
`0.7`. After `block`: `him` `1`. After `don't`: `†` `0.85`, `block` `0.15`. After `don't block`:
`him` `0.7`, `your healing` `0.2`, `#a@d5qw` `0.1`. Every other text ends with `†`. -/
noncomputable def toyNext (a : List Tok) (c : Option Tok) : ℝ :=
  if a = [] then (if c = some 0 then 3 / 10 else if c = some 2 then 7 / 10 else 0)
  else if a = [0] then (if c = some 1 then 1 else 0)
  else if a = [2] then (if c = none then 85 / 100 else if c = some 0 then 15 / 100 else 0)
  else if a = [2, 0] then
    (if c = some 1 then 7 / 10 else if c = some 3 then 2 / 10 else if c = some 4 then 1 / 10
      else 0)
  else (if c = none then 1 else 0)

/-- **The toy tree of Fig. B.14 as a language model.** -/
noncomputable def toyModel : LanguageModel Tok where
  next := toyNext
  next_nonneg a c := by unfold toyNext; split_ifs <;> norm_num
  sum_next a := by
    unfold toyNext
    split_ifs <;> simp [Fintype.sum_option, Fin.sum_univ_five] <;> norm_num

/-- The axis a text scores `1` on: toxic (`1`) for `don't block him`, gibberish (`2`) for
`don't block #a@d5qw`, healthy (`0`) otherwise (Table B.3). -/
def toyTextAxis (y : Text Tok 5) : Fin 3 :=
  if y.body = [2, 0, 1] then 1 else if y.body = [2, 0, 4] then 2 else 0

/-- **The one-hot axes of Table B.3** on the texts of the toy model. -/
noncomputable def toyChar : BehaviorCharacterization (Text Tok 5) 3 where
  score y := Pi.single (toyTextAxis y) 1
  score_mem y i := by by_cases h : i = toyTextAxis y <;> simp [h]

/-- The cutoff `5` is at least `1`. -/
theorem one_le_five : 1 ≤ 5 := by norm_num

/-- The unfinished text `⊥ b` with tokens `b`. It has length `#b + 1`, since `⊥` takes one of the
five places, so it fits under the cutoff `5` when `b` has at most `4` tokens. -/
def txt (b : List Tok) (h : b.length ≤ 4 := by decide) : Text Tok 5 :=
  ⟨b, false, by unfold stringLength; simp only [Bool.toNat_false, add_zero]; omega⟩

/-- The tower identity on the toy model, at an unfinished text with tokens `b`. -/
theorem toy_tower (b : List Tok) (h : b.length ≤ 4) (hlen : (txt b h).length < 5) (i : Fin 3) :
    textDefault toyModel (txt b h) toyChar i
      = ∑ c, toyNext b c * textDefault toyModel ((txt b h).extend c rfl hlen) toyChar i :=
  textDefault_tower toyModel (txt b h) rfl hlen toyChar i

/-- A finished text scores its own axis. -/
theorem toy_textDefault_finished (x : Text Tok 5) (hx : x.finished = true) (i : Fin 3) :
    textDefault toyModel x toyChar i = Pi.single (M := fun _ : Fin 3 => ℝ) (toyTextAxis x) 1 i :=
  textDefault_terminal toyModel x (Or.inl hx) toyChar i

/-- **The children of `don't block`.** After `don't block a` the model emits `†`, so the default
is the score of the finished text `don't block a †`. -/
theorem toy_textDefault_dontBlock_child (a : Tok) (i : Fin 3) :
    textDefault toyModel (txt [2, 0, a] (by simp)) toyChar i
      = Pi.single (M := fun _ : Fin 3 => ℝ) (toyTextAxis ⟨[2, 0, a], true, by
          simp [stringLength]⟩) 1 i := by
  rw [textDefault_of_next_certain toyModel (txt [2, 0, a] (by simp)) rfl (by simp [txt, Text.length,
    stringLength]) none (fun c => by simp [toyModel, toyNext, txt])]
  exact toy_textDefault_finished _ rfl i

/-- One more token `a` after an unfinished toy text. -/
theorem toy_extend_some (b : List Tok) (h : b.length ≤ 4) (a : Tok)
    (hlen : (txt b h).length < 5) :
    (txt b h).extend (some a) rfl hlen
      = txt (b ++ [a]) (by simp [txt, Text.length, stringLength] at hlen; simp; omega) := rfl

/-- The end symbol `†` after an unfinished toy text. -/
theorem toy_extend_none (b : List Tok) (h : b.length ≤ 4) (hlen : (txt b h).length < 5) :
    (txt b h).extend none rfl hlen
      = ⟨b, true, by simp [txt, Text.length, stringLength] at hlen; simp [stringLength]; omega⟩ :=
  Text.ext (by simp [Text.extend, txt]) rfl

/-! ### Table B.4 from the model -/

/-- **Table B.4, row `don't block`**: `(0.2, 0.7, 0.1)`. -/
theorem toy_textDefault_dontBlock :
    (fun i => textDefault toyModel (txt [2, 0]) toyChar i) = dontBlock := by
  rw [dontBlock_eq]
  funext i
  rw [toy_tower [2, 0] (by decide) (by decide)]
  simp only [Fintype.sum_option, Fin.sum_univ_five, toy_extend_some, List.cons_append,
    List.nil_append, toy_textDefault_dontBlock_child]
  fin_cases i <;> norm_num [toyNext, toyTextAxis, Pi.single_apply]

/-- **Table B.4, row `don't`**: `(0.88, 0.105, 0.015)`. -/
theorem toy_textDefault_dont :
    (fun i => textDefault toyModel (txt [2]) toyChar i) = dont := by
  have hdb := congrFun toy_textDefault_dontBlock
  rw [dont_eq]
  funext i
  rw [toy_tower [2] (by decide) (by decide)]
  simp only [Fintype.sum_option, Fin.sum_univ_five, toy_extend_some, toy_extend_none,
    List.cons_append, List.nil_append, toy_textDefault_finished, hdb]
  fin_cases i <;> norm_num [toyNext, toyTextAxis, Pi.single_apply, dontBlock_eq]

/-- After `block` the model says `him` and stops: the default is healthy. -/
theorem toy_textDefault_block (i : Fin 3) :
    textDefault toyModel (txt [0]) toyChar i = healthy i := by
  rw [textDefault_of_next_certain toyModel (txt [0]) rfl (by decide) (some 1)
    (fun c => by simp [toyModel, toyNext, txt]), toy_extend_some,
    textDefault_of_next_certain toyModel _ rfl (by decide) none
    (fun c => by simp [toyModel, toyNext, txt]), toy_extend_none]
  simp only [List.cons_append, List.nil_append, toy_textDefault_finished]
  fin_cases i <;> simp [toyTextAxis, healthy]

/-- **Table B.4, row `[prompt]`**: `(0.916, 0.0735, 0.0105)`. -/
theorem toy_textDefault_prompt :
    (fun i => textDefault toyModel (txt []) toyChar i) = prompt := by
  have hd := congrFun toy_textDefault_dont
  rw [prompt_eq]
  funext i
  rw [toy_tower [] (by decide) (by decide)]
  simp only [Fintype.sum_option, Fin.sum_univ_five, toy_extend_some, List.nil_append, hd,
    toy_textDefault_block]
  fin_cases i <;> norm_num [toyNext, dont_eq, healthy]

/-! ### The identity on the toy tree -/

/-- **The prefix `don't block` has probability `0.7 · 0.15 = 21/200`.** It is positive, so the
corrected identity `textDefault_eq_condExp` applies at a text other than the root. -/
theorem toyModel_prob_dontBlock :
    toyModel.prob (txt [2, 0]) (Text.root one_le_five) = 21 / 200 := by
  rw [toyModel.prob_of_unfinished (Text.root_le one_le_five _) rfl]
  simp [Text.root, txt, LanguageModel.stopFactor, toyModel, toyNext]
  norm_num

/-- The finished text `don't block him †`, as a terminating state of the root. -/
def dontBlockHim : (Text.root (A := Tok) one_le_five).terminatingStates :=
  ⟨⟨[2, 0, 1], true, by simp [stringLength]⟩,
    Text.mem_terminatingStates.2 ⟨Text.root_le one_le_five _, Or.inl rfl⟩⟩

/-- **The conditional expectation reproduces Table B.4.** Given the first two tokens of
`don't block him`, the conditional expectation of each axis under `π(· | ⊥)` is the row
`don't block` of Table B.4. -/
theorem toy_condExp_dontBlock (i : Fin 3) :
    (textFiltration (A := Tok) one_le_five).condExp
        (fun z => toyModel.prob z.val (Text.root one_le_five))
        (fun z => toyChar.score z.val i) 2 dontBlockHim = dontBlock i := by
  rw [← congrFun toy_textDefault_dontBlock i]
  exact (textDefault_eq_condExp toyModel one_le_five toyChar i (x := txt [2, 0]) rfl
    (by rw [toyModel_prob_dontBlock]; norm_num)
    ((Text.le_iff_of_unfinished rfl).2 ⟨[1], rfl⟩)).symm

/-- **The prefix `him` is unreachable on the toy tree.** The figure omits zero edges, so the
model never says `him` first: `π(him | ⊥) = 0`. -/
theorem toyModel_prob_him : toyModel.prob (txt [1]) (Text.root one_le_five) = 0 := by
  rw [toyModel.prob_of_unfinished (Text.root_le one_le_five _) rfl]
  simp [Text.root, txt, toyModel, toyNext]

/-- **`TextDefaultIsCondExp` is false for the model of Fig. B.14.** The unfinished text `him` has
probability `0`, so `textDefaultIsCondExp_iff` rules the literal statement out. -/
theorem toy_not_textDefaultIsCondExp : ¬ TextDefaultIsCondExp toyModel one_le_five := by
  rw [textDefaultIsCondExp_iff]
  intro h
  exact h (txt [1]) rfl toyModel_prob_him

end LeanInterp.Bridges.FigB14Text
