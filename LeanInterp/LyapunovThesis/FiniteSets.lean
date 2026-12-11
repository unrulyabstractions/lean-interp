import Mathlib

/-!
# Finite sets under the finite action of time

Mattenet, Chapter 2 (*Baby steps: finite sets under finite action of time*).

The chapter works in the skeleton of the category of finite sets. Its objects are the sets
`[n] = {0, …, n-1}`, which we model as `Fin n`, and its arrows are all functions. It builds, by
hand, the structure that Chapter 4 needs.

* `[1]` is terminal and `[M N]` is the product of `[M]` and `[N]`. The projections are remainder
  and quotient: `z = q M + r` goes to `r` in `[M]` and `q` in `[N]` (Section 2.2).
* The product makes `[·]` a strict monoidal category. The tensor of `f : [M] → [M']` and
  `g : [N] → [N']` sends `q M + r` to `M' g(q) + f(r)` (Section 2.3).
* The cyclic monoid `[M]` under addition modulo `M` is a monoid, and it acts on `[S]` by a function
  `[M S] → [S]` (Sections 2.4 and 2.5).

This chapter contains no Lyapunov theory. It builds the finite-set skeleton on which the later
chapters define discrete dynamical systems (an action of `ℕ`).

Main declarations: `proj₁`, `proj₂`, `pair`, `pair_unique`, `isMono_iff_injective`,
`isEpi_iff_surjective`, `tensor`, `tensor_comp`, `tensor_assoc`, `cyclicOp`, `IsAction`,
`action_example_one` to `action_example_four`.
-/

namespace LyapunovThesis.FinSkeleton

/-- The projection `[M N] → [M]`: the remainder of `z` on division by `M` (Section 2.2). -/
def proj₁ {M N : ℕ} (z : Fin (M * N)) : Fin M :=
  ⟨z.val % M, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by simpa [h] using z.pos)⟩

/-- The projection `[M N] → [N]`: the quotient of `z` on division by `M` (Section 2.2). -/
def proj₂ {M N : ℕ} (z : Fin (M * N)) : Fin N :=
  ⟨z.val / M, by
    have hM : 0 < M := Nat.pos_of_ne_zero fun h => by simpa [h] using z.pos
    rw [Nat.div_lt_iff_lt_mul hM, mul_comm N M]
    exact z.isLt⟩

/-- The pairing `(f, g) : [K] → [M N]`, `z ↦ g(z) M + f(z)` (Section 2.2). -/
def pair {K M N : ℕ} (f : Fin K → Fin M) (g : Fin K → Fin N) : Fin K → Fin (M * N) :=
  fun z => ⟨(g z).val * M + (f z).val, by
    have h1 := (g z).isLt
    have h2 := (f z).isLt
    nlinarith⟩

/-- The first projection of a pairing is its first component (Section 2.2). -/
@[simp] theorem proj₁_pair {K M N : ℕ} (f : Fin K → Fin M) (g : Fin K → Fin N) (z : Fin K) :
    proj₁ (pair f g z) = f z := by
  ext
  simp [proj₁, pair, Nat.mul_comm, Nat.add_mod, Nat.mod_eq_of_lt (f z).isLt]

/-- The second projection of a pairing is its second component (Section 2.2). -/
@[simp] theorem proj₂_pair {K M N : ℕ} (f : Fin K → Fin M) (g : Fin K → Fin N) (z : Fin K) :
    proj₂ (pair f g z) = g z := by
  ext
  have hM : 0 < M := Nat.pos_of_ne_zero fun h => by simpa [h] using (f z).pos
  simp only [proj₂, pair]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (f z).isLt, Nat.zero_add]

/-- **The product property** (Section 2.2): any `h : [K] → [M N]` is the pairing of its two
projections. Together with `proj₁_pair` and `proj₂_pair` this says `pair f g` is the unique arrow
with those projections. -/
theorem pair_unique {K M N : ℕ} (f : Fin K → Fin M) (g : Fin K → Fin N) (h : Fin K → Fin (M * N))
    (h₁ : ∀ z, proj₁ (h z) = f z) (h₂ : ∀ z, proj₂ (h z) = g z) : h = pair f g := by
  funext z
  ext
  have e1 := congrArg Fin.val (h₁ z)
  have e2 := congrArg Fin.val (h₂ z)
  simp only [proj₁, proj₂] at e1 e2
  simp only [pair, ← e1, ← e2]
  exact (Nat.div_add_mod' _ _).symm

/-- **`[1]` is terminal**: there is at most one function into `[1]` (Section 2.2). -/
theorem terminal_unique {N : ℕ} (f g : Fin N → Fin 1) : f = g :=
  Subsingleton.elim f g

/-- **Monic arrows are the injective functions** (Section 2.1). An arrow `m` can be cancelled on
the left from every pair of functions exactly when it is injective. -/
theorem isMono_iff_injective {N M : ℕ} (m : Fin N → Fin M) :
    (∀ (K : ℕ) (f g : Fin K → Fin N), m ∘ f = m ∘ g → f = g) ↔ Function.Injective m := by
  constructor
  · intro h a b hab
    have := h 1 (fun _ => a) (fun _ => b) (funext fun _ => hab)
    exact congrFun this 0
  · intro h K f g hfg
    funext z
    exact h (congrFun hfg z)

/-- **Epic arrows are the surjective functions** (Section 2.1). The test functions are the constant
`0` and the indicator functions into `[2]`. -/
theorem isEpi_iff_surjective {N M : ℕ} (e : Fin N → Fin M) :
    (∀ (k : ℕ) (f g : Fin M → Fin k), f ∘ e = g ∘ e → f = g) ↔ Function.Surjective e := by
  constructor
  · intro h i
    by_contra hi
    have hnot : ∀ n, e n ≠ i := fun n hn => hi ⟨n, hn⟩
    have := h 2 (fun _ => 0) (fun j => if j = i then 1 else 0) (by
      funext n
      simp [hnot n])
    have := congrFun this i
    simp at this
  · intro h k f g hfg
    funext j
    obtain ⟨n, rfl⟩ := h j
    exact congrFun hfg n

/-- **The tensor of two arrows** (Section 2.3): `q M + r ↦ M' g(q) + f(r)`. It is the pairing of
`f ∘ proj₁` and `g ∘ proj₂`. -/
def tensor {M M' N N' : ℕ} (f : Fin M → Fin M') (g : Fin N → Fin N') :
    Fin (M * N) → Fin (M' * N') :=
  pair (f ∘ proj₁) (g ∘ proj₂)

/-- The value of the tensor, as in the formula of Section 2.3. -/
theorem tensor_val {M M' N N' : ℕ} (f : Fin M → Fin M') (g : Fin N → Fin N') (z : Fin (M * N)) :
    (tensor f g z).val = M' * (g (proj₂ z)).val + (f (proj₁ z)).val := by
  simp [tensor, pair, Nat.mul_comm]

/-- **The interchange law** (Section 2.3): `⊗` is a functor, so
`(g ∘ f) ⊗ (i ∘ h) = (g ⊗ i) ∘ (f ⊗ h)`. -/
theorem tensor_comp {A B C D E F : ℕ} (f : Fin A → Fin B) (g : Fin B → Fin C)
    (h : Fin D → Fin E) (i : Fin E → Fin F) :
    tensor (g ∘ f) (i ∘ h) = tensor g i ∘ tensor f h := by
  exact (pair_unique _ _ _ (fun z => by simp [tensor]) (fun z => by simp [tensor])).symm

/-- `⊗` sends identities to identities. -/
theorem tensor_id {M N : ℕ} : tensor (id : Fin M → Fin M) (id : Fin N → Fin N) = id := by
  funext z
  ext
  simp only [tensor_val, id_eq, proj₁, proj₂]
  exact Nat.div_add_mod z.val M

/-- **Unit law, right** (Section 2.3): tensoring with the identity of `[1]` does nothing, up to the
equality `[M · 1] = [M]`. -/
theorem tensor_unit_right {M M' : ℕ} (f : Fin M → Fin M') (z : Fin (M * 1)) :
    (tensor f (id : Fin 1 → Fin 1) z).val = (f (Fin.cast (Nat.mul_one M) z)).val := by
  rw [tensor_val]
  have : (proj₂ z).val = 0 := by
    have := (proj₂ z).isLt
    omega
  have h1 : proj₁ z = Fin.cast (Nat.mul_one M) z := by
    ext
    simp only [proj₁, Fin.val_cast]
    exact Nat.mod_eq_of_lt (by simpa using z.isLt)
  simp [h1]

/-- **Unit law, left** (Section 2.3). -/
theorem tensor_unit_left {N N' : ℕ} (g : Fin N → Fin N') (z : Fin (1 * N)) :
    (tensor (id : Fin 1 → Fin 1) g z).val = (g (Fin.cast (Nat.one_mul N) z)).val := by
  rw [tensor_val]
  have : (proj₁ z).val = 0 := by
    have := (proj₁ z).isLt
    omega
  have h1 : proj₂ z = Fin.cast (Nat.one_mul N) z := by
    ext
    simp only [proj₂, Fin.val_cast]
    exact Nat.div_one _
  simp [h1]

/-- **Associativity of `⊗`** (Section 2.3), on underlying numbers, up to the equality
`[(M N) O] = [M (N O)]`. -/
theorem tensor_assoc {M M' N N' O O' : ℕ} (f : Fin M → Fin M') (g : Fin N → Fin N')
    (h : Fin O → Fin O') (z : Fin (M * N * O)) :
    (tensor (tensor f g) h z).val =
      (tensor f (tensor g h) (Fin.cast (Nat.mul_assoc M N O) z)).val := by
  simp only [tensor_val, proj₁, proj₂, Fin.val_cast]
  have e1 : z.val % (M * N) % M = z.val % M := Nat.mod_mul_right_mod _ _ _
  have e2 : z.val % (M * N) / M = z.val / M % N := Nat.mod_mul_right_div_self _ _ _
  have e3 : z.val / (M * N) = z.val / M / N := (Nat.div_div_eq_div_mul _ _ _).symm
  simp only [e1, e2, e3]
  ring

/-! ### The cyclic monoid and its actions (Sections 2.4 and 2.5) -/

/-- **The cyclic monoid** `([M], +, 0)` as an arrow `[M M] → [M]`: `q M + r ↦ q + r mod M`. -/
def cyclicOp {M : ℕ} [NeZero M] (z : Fin (M * M)) : Fin M :=
  ⟨(z.val / M + z.val % M) % M, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne M))⟩

/-- The operation on pairs is addition modulo `M`. -/
theorem cyclicOp_pair {M : ℕ} [NeZero M] (x y : Fin M) :
    cyclicOp (pair (fun _ : Fin 1 => x) (fun _ => y) 0) = x + y := by
  ext
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have h1 : (y.val * M + x.val) / M = y.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt x.isLt, Nat.zero_add]
  have h2 : (y.val * M + x.val) % M = x.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]
  simp only [cyclicOp, pair, Fin.val_add, h1, h2]
  rw [Nat.add_comm]

/-- **The triangle diagram** (Section 2.4): `0` is a neutral element on both sides. -/
theorem cyclicOp_unit {M : ℕ} [NeZero M] (x : Fin M) :
    (cyclicOp (pair (fun _ : Fin 1 => (0 : Fin M)) (fun _ => x) 0) = x) ∧
      cyclicOp (pair (fun _ : Fin 1 => x) (fun _ => (0 : Fin M)) 0) = x := by
  rw [cyclicOp_pair, cyclicOp_pair]
  simp

/-- **The square diagram** (Section 2.4): the operation is associative. -/
theorem cyclicOp_assoc {M : ℕ} [NeZero M] (x y z : Fin M) :
    cyclicOp (pair (fun _ : Fin 1 => x + y) (fun _ => z) 0) =
      cyclicOp (pair (fun _ : Fin 1 => x) (fun _ => y + z) 0) := by
  rw [cyclicOp_pair, cyclicOp_pair, add_assoc]

/-- The element `q M + r` of `[M S]`, for `r ∈ [M]` and `q ∈ [S]`: the pair "(monoid element `r`,
state `q`)" (Section 2.5). -/
def enc {M S : ℕ} (r : Fin M) (q : Fin S) : Fin (M * S) :=
  pair (fun _ : Fin 1 => r) (fun _ => q) 0

/-- **An action of the cyclic monoid `[M]` on `[S]`** (Section 2.5): a function `[M S] → [S]` with
`act(0, q) = q` and `act(r₁ + r₂, q) = act(r₂, act(r₁, q))`. -/
structure IsAction {M : ℕ} [NeZero M] {S : ℕ} (act : Fin (M * S) → Fin S) : Prop where
  /-- The neutral element does nothing. -/
  unit : ∀ q, act (enc 0 q) = q
  /-- Acting by `r₁ + r₂` is acting by `r₁` and then by `r₂`. -/
  mul : ∀ r₁ r₂ q, act (enc (r₁ + r₂) q) = act (enc r₂ (act (enc r₁ q)))

/-- **Example 2.5.1, first bullet**: `[5]` acting on `[6]` by `5 q + r ↦ q`. -/
theorem action_example_one : IsAction (M := 5) (S := 6) proj₂ := by
  constructor <;> decide

/-- **Example 2.5.1, second bullet**: `[5]` acting on `[5]` by addition. -/
theorem action_example_two :
    IsAction (M := 5) (S := 5)
      fun z => ⟨(z.val / 5 + z.val % 5) % 5, Nat.mod_lt _ (by norm_num)⟩ := by
  constructor <;> decide

/-- **Example 2.5.1, third bullet**: `[5]` acting on `[10]` by `5 q + r ↦ 2 r + q mod 10`. -/
theorem action_example_three :
    IsAction (M := 5) (S := 10) fun z => ⟨(2 * (z.val % 5) + z.val / 5) % 10,
      Nat.mod_lt _ (by norm_num)⟩ := by
  constructor <;> decide

/-- The negative of `q` modulo `S`, for `q < S`. -/
def negMod (S q : ℕ) : ℕ := if q = 0 then 0 else S - q

/-- The state after the monoid element `r` acts on `q`: `(-1)^r q mod S`. -/
def signStep (S q r : ℕ) : ℕ := if r % 2 = 0 then q else negMod S q

/-- Acting by `r₁ + r₂ mod 6` is acting by `r₁` and then by `r₂`, because `6` is even. -/
theorem signStep_add {S q r₁ r₂ : ℕ} (hq : q < S) :
    signStep S q ((r₁ + r₂) % 6) = signStep S (signStep S q r₁) r₂ := by
  have h12 : (r₁ + r₂) % 6 % 2 = (r₁ % 2 + r₂ % 2) % 2 := by omega
  unfold signStep negMod
  rcases Nat.mod_two_eq_zero_or_one r₁ with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one r₂ with h2 | h2 <;>
    by_cases h0 : q = 0 <;> simp only [h12, h1, h2, h0] <;> split_ifs <;> omega

/-- **Example 2.5.1, fourth bullet**: `[6]` acting on `[S]`, for every `S`, by
`6 q + r ↦ (-1)^r q mod S`. -/
def signAction (S : ℕ) (z : Fin (6 * S)) : Fin S :=
  ⟨signStep S (z.val / 6) (z.val % 6), by
    have hz := z.isLt
    unfold signStep negMod
    split_ifs <;> omega⟩

/-- The value of `signAction` on `r`, `q` is `signStep S q r`. -/
theorem signAction_enc {S : ℕ} (r : Fin 6) (q : Fin S) :
    (signAction S (enc r q)).val = signStep S q r := by
  have hr := r.isLt
  simp only [signAction, enc, pair]
  have e1 : (q.val * 6 + r.val) / 6 = q.val := by omega
  have e2 : (q.val * 6 + r.val) % 6 = r.val := by omega
  rw [e1, e2]

/-- Example 2.5.1, fourth bullet: `signAction S` is an action, for every `S`. -/
theorem action_example_four (S : ℕ) : IsAction (M := 6) (S := S) (signAction S) := by
  constructor
  · intro q
    ext
    simp [signAction_enc, signStep]
  · intro r₁ r₂ q
    ext
    have hq := q.isLt
    have hs : (signAction S (enc r₁ q)).val = signStep S q r₁ := signAction_enc r₁ q
    rw [signAction_enc, signAction_enc, hs, Fin.val_add, signStep_add hq]

end LyapunovThesis.FinSkeleton
