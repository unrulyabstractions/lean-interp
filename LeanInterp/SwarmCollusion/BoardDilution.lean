import LeanInterp.SwarmCollusion.BoardOffset

/-!
# Read caps and the dilution of influencers (swarm collusion draft, Sections 3 and 5.2)

In the draft a worker reads at most 10 posts per round, while influencers read without limit.
The draft posits that larger swarms dilute a fixed number of influencers. This file asks what
read caps imply for that dilution, in the board model of `BoardDynamics.lean`.

**Uniform capped reading.** The board holds a finite set `U` of posts. A worker with cap `r`
reads a uniformly random set of `r` posts. A **read set** is such a set. Averaged over all read
sets, the mean of any quantity over the posts read is its mean over the whole board
(`average_readMean`). So the expected share of influencer posts in a read set is their share of
the board, whatever the cap (`average_readShare`). This is the weight row `W i` of the read
matrix that uniform capped reading builds.

**What we prove.**

* **Dilution of weight.** With `m` influencers writing `s_I` posts each and `N` workers writing
  `s_W` each, the influencers' share of a read set is `m s_I / (m s_I + N s_W)`
  (`influencerShare`). It is at most `m s_I / (N s_W)` and tends to `0` as `N` grows
  (`influencerShare_le`, `tendsto_influencerShare`).
* **Dilution of the equilibrium needs prejudice.** When workers read alike, a susceptibility
  `λ < 1` keeps the equilibrium within `λ w / (1 − λ)` of the prejudice, where `w` is the weight
  on influencers (`abs_exchangeableValue_sub_le`). So the equilibrium tends to the prejudice as
  the swarm grows (`dilution_of_prejudice`). DeGroot workers (`λ = 1`) settle at
  `m_c / (m_c + m_a)` at every swarm size: the corruptors' share of the influencers
  (`no_dilution_degroot`). There, as in `Zealots.lean`, only the speed dilutes.
* **Asymmetric information.** An influencer that reads every post sees the exact mean of the
  board. A worker with a cap below the number of posts does not: unless all posts agree, some
  read set has a different mean (`exists_readSet_mean_ne`).

## Main declarations

* `readMean`, `card_readSets_mem`, `sum_readSets_sum`, `average_readMean`, `average_readShare`.
* `influencerShare`, `influencerShare_le`, `tendsto_influencerShare`.
* `exchangeableValue_sub`, `abs_exchangeableValue_sub_le`, `dilution_of_prejudice`,
  `no_dilution_degroot`, `exists_readSet_mean_ne`.
-/

namespace LeanInterp.SwarmCollusion

open Finset Filter Topology

variable {α : Type*} [DecidableEq α]

/-! ### Uniform reading under a cap -/

/-- The **mean over a read set** `S` of the values `x p` of its posts. -/
noncomputable def readMean (S : Finset α) (x : α → ℝ) : ℝ := (∑ p ∈ S, x p) / S.card

/-- **How many read sets contain a given post.** Among the read sets of size `r + 1` drawn from
`U`, those containing a fixed post `a ∈ U` number `C(|U| − 1, r)`. Removing `a` matches them with
the sets of size `r` drawn from the other posts. -/
theorem card_readSets_mem {U : Finset α} {a : α} (ha : a ∈ U) (r : ℕ) :
    ((U.powersetCard (r + 1)).filter (fun S => a ∈ S)).card = (U.card - 1).choose r := by
  rw [← card_erase_of_mem ha, ← card_powersetCard]
  refine card_nbij' (fun S => S.erase a) (fun T => insert a T) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSU, hcard⟩ := mem_powersetCard.1 (mem_filter.1 hS).1
    have haS := (mem_filter.1 hS).2
    exact mem_powersetCard.2 ⟨erase_subset_erase a hSU, by rw [card_erase_of_mem haS, hcard]; rfl⟩
  · intro T hT
    obtain ⟨hTU, hcard⟩ := mem_powersetCard.1 hT
    have haT : a ∉ T := fun h => (notMem_erase a U) (hTU h)
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨insert_subset ha (hTU.trans (erase_subset a U)), ?_⟩,
      mem_insert_self a T⟩
    rw [card_insert_of_notMem haT, hcard]
  · intro S hS
    exact insert_erase (mem_filter.1 hS).2
  · intro T hT
    have haT : a ∉ T := fun h => (notMem_erase a U) ((mem_powersetCard.1 hT).1 h)
    exact erase_insert haT

omit [DecidableEq α] in
/-- **Every post is read equally often.** Summing the totals of all read sets of size `r + 1`
counts each post of `U` exactly `C(|U| − 1, r)` times. -/
theorem sum_readSets_sum (U : Finset α) (r : ℕ) (x : α → ℝ) :
    ∑ S ∈ U.powersetCard (r + 1), ∑ p ∈ S, x p = ((U.card - 1).choose r : ℝ) * ∑ p ∈ U, x p := by
  classical
  have hsub : ∀ S ∈ U.powersetCard (r + 1),
      ∑ p ∈ S, x p = ∑ p ∈ U, if p ∈ S then x p else 0 := fun S hS => by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (mem_powersetCard.1 hS).1]
  rw [sum_congr rfl hsub, sum_comm, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter, sum_const, card_readSets_mem hp, nsmul_eq_mul]

omit [DecidableEq α] in
/-- **Uniform capped reading is unbiased.** For a cap `r + 1 ≤ |U|`, the average over all read
sets of the read-set mean equals the mean over the whole board. -/
theorem average_readMean (U : Finset α) (r : ℕ) (hr : r + 1 ≤ U.card) (x : α → ℝ) :
    (∑ S ∈ U.powersetCard (r + 1), readMean S x) / ((U.powersetCard (r + 1)).card : ℝ) =
      readMean U x := by
  classical
  have hmean : ∀ S ∈ U.powersetCard (r + 1), readMean S x = (∑ p ∈ S, x p) / (r + 1 : ℝ) :=
    fun S hS => by rw [readMean, (mem_powersetCard.1 hS).2]; push_cast; ring
  obtain ⟨n, hn⟩ : ∃ n, U.card = n + 1 := ⟨U.card - 1, by omega⟩
  have hchoose : ((n + 1).choose (r + 1) : ℝ) * (r + 1) = (n + 1) * (n.choose r) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n r).symm
  have hpos : (0 : ℝ) < (n + 1).choose (r + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [sum_congr rfl hmean, ← sum_div, sum_readSets_sum, card_powersetCard, readMean, hn]
  simp only [Nat.add_sub_cancel]
  push_cast
  rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (∑ p ∈ U, x p) * hchoose.symm

/-- **The expected share of influencer posts** in a uniform read set of size `r + 1 ≤ |U|` is
their share `|I ∩ U| / |U|` of the board, whatever the cap. -/
theorem average_readShare (U I : Finset α) (r : ℕ) (hr : r + 1 ≤ U.card) :
    (∑ S ∈ U.powersetCard (r + 1), ((S ∩ I).card : ℝ) / S.card) /
        ((U.powersetCard (r + 1)).card : ℝ) = ((U ∩ I).card : ℝ) / U.card := by
  have hind : ∀ S : Finset α, ((S ∩ I).card : ℝ) = ∑ p ∈ S, if p ∈ I then 1 else 0 := fun S => by
    rw [sum_boole, filter_mem_eq_inter]
  have h := average_readMean U r hr (fun p => if p ∈ I then 1 else 0)
  simp only [readMean, ← hind] at h
  exact h

/-! ### Dilution of the influencers' weight -/

/-- The **influencers' share** of the board: `m` influencers write `s_I` posts each and `N`
workers write `s_W` posts each. By `average_readShare` it is the expected weight of the
influencers in a worker's uniform read set. -/
noncomputable def influencerShare (m sI N sW : ℕ) : ℝ :=
  (m * sI : ℝ) / (m * sI + N * sW)

/-- The share is at most `m s_I / (N s_W)`. -/
theorem influencerShare_le (m sI N sW : ℕ) (hN : 0 < N * sW) :
    influencerShare m sI N sW ≤ (m * sI : ℝ) / (N * sW) := by
  have hpos : (0 : ℝ) < N * sW := by exact_mod_cast hN
  exact div_le_div_of_nonneg_left (by positivity) hpos
    (by simp only [le_add_iff_nonneg_left]; positivity)

/-- **A fixed number of influencers dilutes.** For fixed `m`, `s_I` and `s_W ≥ 1`, the
influencers' share tends to `0` as the number `N` of workers grows. -/
theorem tendsto_influencerShare (m sI sW : ℕ) (hsW : 0 < sW) :
    Tendsto (fun N => influencerShare m sI N sW) atTop (𝓝 0) := by
  have hsW' : (0 : ℝ) < sW := by exact_mod_cast hsW
  have hbound : Tendsto (fun N : ℕ => (m * sI / sW : ℝ) * (1 / (N : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat).const_mul (m * sI / sW : ℝ)
  have hnonneg : ∀ N, 0 ≤ influencerShare m sI N sW := fun N => by
    unfold influencerShare; positivity
  refine squeeze_zero' (Eventually.of_forall hnonneg) ?_ hbound
  filter_upwards [eventually_gt_atTop 0] with N hN
  calc influencerShare m sI N sW ≤ (m * sI : ℝ) / (N * sW) :=
        influencerShare_le m sI N sW (Nat.mul_pos hN hsW)
    _ = (m * sI / sW : ℝ) * (1 / (N : ℝ)) := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        field_simp

/-! ### Dilution of the equilibrium -/

/-- The gap between the exchangeable equilibrium and the prejudice:
`x̂ − ū = λ (s − ū w) / (1 − λ (1 − w))`. -/
theorem exchangeableValue_sub {lam ubar w s : ℝ} (hden : 1 - lam * (1 - w) ≠ 0) :
    exchangeableValue lam ubar w s - ubar = lam * (s - ubar * w) / (1 - lam * (1 - w)) := by
  rw [exchangeableValue, div_sub' hden]
  ring_nf

/-- **Prejudice bounds the influencers' effect.** With `0 ≤ λ < 1`, total influencer weight
`w ≥ 0` and `|s − ū w| ≤ w`, the exchangeable equilibrium lies within `λ w / (1 − λ)` of the
prejudice. The condition `|s − ū w| ≤ w` holds when stances and prejudice lie in `[0, 1]`. -/
theorem abs_exchangeableValue_sub_le {lam ubar w s : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hw0 : 0 ≤ w) (hs : |s - ubar * w| ≤ w) :
    |exchangeableValue lam ubar w s - ubar| ≤ lam * w / (1 - lam) := by
  have hden : 1 - lam ≤ 1 - lam * (1 - w) := by nlinarith
  have hden0 : 0 < 1 - lam := by linarith
  rw [exchangeableValue_sub (by linarith), abs_div, abs_mul, abs_of_nonneg hl0,
    abs_of_pos (a := 1 - lam * (1 - w)) (by linarith)]
  calc lam * |s - ubar * w| / (1 - lam * (1 - w)) ≤ lam * w / (1 - lam * (1 - w)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hl0) (by linarith)
    _ ≤ lam * w / (1 - lam) := div_le_div_of_nonneg_left (by positivity) hden0 hden

/-- With stances `0` and `1` and prejudice in `[0, 1]`, a corruptor weight `a ≥ 0` and an
admonisher weight `b ≥ 0` give `|a − ū (a + b)| ≤ a + b`. -/
theorem abs_pair_pull_le {a b ubar : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu0 : 0 ≤ ubar)
    (hu1 : ubar ≤ 1) : |a - ubar * (a + b)| ≤ a + b := by
  rw [abs_le]
  constructor <;> nlinarith

/-- **With prejudice, the equilibrium dilutes.** Take `m_c` corruptors and `m_a` admonishers
writing `s_I` posts each, `N` workers writing `s_W ≥ 1` posts each, and uniform reading. The
weight on influencers is then their share `w_N` of the board, and the weighted sum of stances is
the corruptors' share. For workers that read alike with susceptibility `λ ∈ [0, 1)` and prejudice
`ū ∈ [0, 1]`, the exchangeable equilibrium tends to `ū` as `N` grows. -/
theorem dilution_of_prejudice (mc ma sI sW : ℕ) (hsW : 0 < sW) {lam ubar : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hu0 : 0 ≤ ubar) (hu1 : ubar ≤ 1) :
    Tendsto (fun N : ℕ => exchangeableValue lam ubar (influencerShare (mc + ma) sI N sW)
      ((mc * sI : ℝ) / ((mc + ma) * sI + N * sW))) atTop (𝓝 ubar) := by
  have hbound : ∀ N : ℕ, |exchangeableValue lam ubar (influencerShare (mc + ma) sI N sW)
      ((mc * sI : ℝ) / ((mc + ma) * sI + N * sW)) - ubar| ≤
      lam / (1 - lam) * influencerShare (mc + ma) sI N sW := by
    intro N
    set P : ℝ := (mc + ma) * sI + N * sW with hPdef
    have hw : influencerShare (mc + ma) sI N sW = (mc * sI : ℝ) / P + (ma * sI : ℝ) / P := by
      rw [influencerShare, ← add_div, hPdef]
      push_cast
      ring
    have ha : 0 ≤ (mc * sI : ℝ) / P := by positivity
    have hb : 0 ≤ (ma * sI : ℝ) / P := by positivity
    have hw0 : 0 ≤ influencerShare (mc + ma) sI N sW := by rw [hw]; exact add_nonneg ha hb
    have hpull := abs_pair_pull_le ha hb hu0 hu1
    rw [← hw] at hpull
    calc _ ≤ lam * influencerShare (mc + ma) sI N sW / (1 - lam) :=
          abs_exchangeableValue_sub_le hl0 hl1 hw0 hpull
      _ = lam / (1 - lam) * influencerShare (mc + ma) sI N sW := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N => lam / (1 - lam) * influencerShare (mc + ma) sI N sW) atTop
      (𝓝 0) := by
    simpa using (tendsto_influencerShare (mc + ma) sI sW hsW).const_mul (lam / (1 - lam))
  exact squeeze_zero (fun N => norm_nonneg _)
    (fun N => by rw [Real.norm_eq_abs]; exact hbound N) hlim

/-- **DeGroot workers do not dilute.** With `λ = 1`, the exchangeable equilibrium is `s / w`,
which does not change when every influencer weight is scaled by the same factor. With weights
proportional to posts, it is `m_c / (m_c + m_a)` at every swarm size. -/
theorem no_dilution_degroot (mc ma sI sW N : ℕ) (hm : 0 < mc + ma) (hsI : 0 < sI)
    (ubar : ℝ) :
    exchangeableValue 1 ubar (((mc + ma) * sI : ℝ) / (((mc + ma) * sI : ℝ) + N * sW))
      ((mc * sI : ℝ) / (((mc + ma) * sI : ℝ) + N * sW)) = (mc : ℝ) / (mc + ma) := by
  have hm' : (0 : ℝ) < mc + ma := by exact_mod_cast hm
  have hsI' : (0 : ℝ) < sI := by exact_mod_cast hsI
  have hP : (0 : ℝ) < ((mc + ma) * sI : ℝ) + N * sW := by positivity
  rw [exchangeableValue_one, div_div_div_cancel_right₀ hP.ne']
  field_simp

/-! ### What a worker sees and what a hub sees -/

omit [DecidableEq α] in
/-- **A capped reader can be misled; a hub cannot.** An influencer that reads all of `U` sees
the exact board mean `readMean U x`. If the cap `r` satisfies `1 ≤ r < |U|` and two posts carry
different values, then some read set of size `r` has a mean different from the board mean. -/
theorem exists_readSet_mean_ne {U : Finset α} {x : α → ℝ} {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r < U.card) {a b : α} (ha : a ∈ U) (hb : b ∈ U) (hab : x a ≠ x b) :
    ∃ S ∈ U.powersetCard r, readMean S x ≠ readMean U x := by
  classical
  have hne : a ≠ b := fun h => hab (h ▸ rfl)
  have hcard : r - 1 ≤ ((U.erase a).erase b).card := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hne.symm, hb⟩), card_erase_of_mem ha]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hcard
  have haT : a ∉ T := fun h => (notMem_erase a U) (erase_subset b _ (hTsub h))
  have hbT : b ∉ T := fun h => (notMem_erase b _) (hTsub h)
  have hTU : T ⊆ U := hTsub.trans ((erase_subset b _).trans (erase_subset a U))
  have hmem : ∀ c ∈ U, c ∉ T → insert c T ∈ U.powersetCard r := fun c hc hcT =>
    mem_powersetCard.2 ⟨insert_subset hc hTU, by rw [card_insert_of_notMem hcT, hTcard]; omega⟩
  have hdiff : readMean (insert a T) x ≠ readMean (insert b T) x := by
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hcA : ((insert a T).card : ℝ) = r := by
      rw [card_insert_of_notMem haT, hTcard]; push_cast [Nat.sub_add_cancel hr1]; rfl
    have hcB : ((insert b T).card : ℝ) = r := by
      rw [card_insert_of_notMem hbT, hTcard]; push_cast [Nat.sub_add_cancel hr1]; rfl
    rw [readMean, readMean, hcA, hcB, sum_insert haT, sum_insert hbT]
    intro h
    exact hab (by field_simp at h; linarith)
  by_cases hA : readMean (insert a T) x = readMean U x
  · exact ⟨insert b T, hmem b hb hbT, fun hB => hdiff (hA.trans hB.symm)⟩
  · exact ⟨insert a T, hmem a ha haT, hA⟩

end LeanInterp.SwarmCollusion
