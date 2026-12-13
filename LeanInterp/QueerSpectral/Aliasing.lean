import Mathlib

/-!
# Aliasing: decimation folds the spectrum

A signal on `N = K L` equally spaced times is a function `x : ZMod N → ℂ`. Its **spectrum** is
the discrete Fourier transform `X = 𝓕 x` of Mathlib, `X k = ∑ₙ e^{-2πi n k / N} x n`. An archive
that keeps every `L`-th sample **decimates** the signal: it keeps `y j = x (L j)` on `ZMod K`.

We prove the folding formula (target T2):

  `Y k = (1/L) ∑_{r < L} X (k + r K)`.

The `K`-point spectrum of the record sums `L` frequencies of the signal that differ by multiples
of `K`. A frequency outside the base band does not vanish from the record. It lands on a base
frequency and is read as that frequency. This is **aliasing**. If the signal has no energy off
the base band, the record is exact up to the factor `1/L` (`dft_decimate_of_band`). An
anti-aliasing filter forces that case by erasing the off-band energy first. So an archive that
samples sparsely either erases what lies above its band or misreads it as something inside.

The proof is the orthogonality of roots of unity: `∑_{r < L} ω^{a r}` is `L` when `L` divides
`a` and `0` otherwise.

## Main declarations

* `decimate`: keep every `L`-th sample.
* `dft_eq_sum_range`: Mathlib's transform as a sum of powers of `ω_N = e^{-2πi/N}`.
* `dft_decimate`: the folding formula (T2).
* `dft_decimate_of_band`: a band-limited signal is recorded exactly (T2, corollary).
-/

namespace LeanInterp.QueerSpectral

open Finset Complex ZMod

/-- **The decimated record**: keep the samples at times `0, L, 2L, …`. -/
def decimate (K L : ℕ) (x : ZMod (K * L) → ℂ) (j : ZMod K) : ℂ := x ((L * j.val : ℕ) : ZMod (K * L))

/-- **The basic root of unity** `ω_N = e^{-2πi/N}`. -/
noncomputable def rootN (N : ℕ) : ℂ := exp (-(2 * Real.pi * I) / N)

/-- A sum over `ZMod N` is a sum over the representatives `0, 1, …, N - 1`. -/
theorem sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : ZMod N → M) : ∑ n, f n = ∑ a ∈ range N, f a :=
  sum_nbij' ZMod.val (fun a => (a : ZMod N)) (fun n _ => mem_range.mpr n.val_lt)
    (fun _ _ => mem_univ _) (fun n _ => ZMod.natCast_zmod_val n)
    (fun _ ha => ZMod.val_cast_of_lt (mem_range.mp ha))
    (fun n _ => by rw [ZMod.natCast_zmod_val])

/-- **Mathlib's transform as a sum of powers**: `𝓕 Φ k = ∑_{a < N} ω_N^{a k} Φ a`, where `k`
is read through its representative `k.val < N`. -/
theorem dft_eq_sum_range {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (k : ZMod N) :
    𝓕 Φ k = ∑ a ∈ range N, rootN N ^ (a * k.val) * Φ a := by
  rw [dft_apply, sum_zmod_eq_sum_range]
  refine sum_congr rfl fun a _ => ?_
  have hneg : -((a : ZMod N) * k) = (((-(a * k.val : ℕ) : ℤ)) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hneg, stdAddChar_coe, smul_eq_mul, rootN, ← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- `ω_{K L}^K = ω_L`. -/
theorem rootN_mul_pow_left {K L : ℕ} (hK : K ≠ 0) : rootN (K * L) ^ K = rootN L := by
  rw [rootN, rootN, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  field_simp

/-- `ω_{K L}^L = ω_K`. -/
theorem rootN_mul_pow_right {K L : ℕ} (hL : L ≠ 0) : rootN (K * L) ^ L = rootN K := by
  rw [mul_comm K L]
  exact rootN_mul_pow_left hL

/-- **Orthogonality of roots of unity**: `∑_{r < L} ω_L^{a r}` is `L` if `L ∣ a` and `0`
otherwise. -/
theorem sum_rootN_pow {L : ℕ} (hL : L ≠ 0) (a : ℕ) :
    ∑ r ∈ range L, rootN L ^ (a * r) = if L ∣ a then (L : ℂ) else 0 := by
  have hprim : IsPrimitiveRoot (rootN L) L := by
    have := (Complex.isPrimitiveRoot_exp L hL).inv
    rwa [← Complex.exp_neg, ← neg_div] at this
  simp only [pow_mul]
  split_ifs with h
  · rw [(hprim.pow_eq_one_iff_dvd a).mpr h]
    simp
  · have hne : rootN L ^ a ≠ 1 := fun h1 => h ((hprim.pow_eq_one_iff_dvd a).mp h1)
    have hpow : (rootN L ^ a) ^ L = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

/-- **The folding formula** (target T2). The `K`-point spectrum of the decimated record is the
average of the `L` frequencies of the signal that differ by multiples of `K`:
`Y k = (1/L) ∑_{r < L} X (k + r K)`. -/
theorem dft_decimate {K L : ℕ} [NeZero K] [NeZero L] (x : ZMod (K * L) → ℂ) (k : ZMod K) :
    𝓕 (decimate K L x) k =
      (L : ℂ)⁻¹ * ∑ r ∈ range L, 𝓕 x ((k.val + r * K : ℕ) : ZMod (K * L)) := by
  have hK : K ≠ 0 := NeZero.ne K
  have hL : L ≠ 0 := NeZero.ne L
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  have hval : ∀ r ∈ range L, ((k.val + r * K : ℕ) : ZMod (K * L)).val = k.val + r * K :=
    fun r hr => by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
      have := k.val_lt
      have hr' := mem_range.mp hr
      nlinarith
  -- Expand the right side and swap the sums.
  have hrhs : ∑ r ∈ range L, 𝓕 x ((k.val + r * K : ℕ) : ZMod (K * L)) =
      ∑ a ∈ range (K * L), rootN (K * L) ^ (a * k.val) * x a *
        ∑ r ∈ range L, rootN L ^ (a * r) := by
    rw [sum_congr rfl fun r hr => by rw [dft_eq_sum_range, hval r hr], sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← rootN_mul_pow_left (L := L) hK, ← pow_mul, mul_add, pow_add]
    ring_nf
  -- Keep only the multiples of `L`, then reindex them as `L j`.
  have hfilter : ∑ a ∈ range (K * L), rootN (K * L) ^ (a * k.val) * x a *
        ∑ r ∈ range L, rootN L ^ (a * r) =
      (L : ℂ) * ∑ j ∈ range K, rootN K ^ (j * k.val) * x ((L * j : ℕ) : ZMod (K * L)) := by
    simp only [sum_rootN_pow hL, mul_ite, mul_zero]
    rw [← sum_filter, mul_sum]
    have himage : (range (K * L)).filter (L ∣ ·) = (range K).image (L * ·) := by
      ext a
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨ha, j, rfl⟩
        exact ⟨j, by nlinarith, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, dvd_mul_right L j⟩
        rw [mul_comm K L]
        exact (Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hL)).mpr hj
    rw [himage, sum_image fun i _ j _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hL) h]
    refine sum_congr rfl fun j _ => ?_
    rw [← rootN_mul_pow_right (K := K) hL, ← pow_mul]
    push_cast
    ring_nf
  rw [hrhs, hfilter, ← mul_assoc, inv_mul_cancel₀ hLc, one_mul, dft_eq_sum_range]
  refine sum_congr rfl fun j hj => ?_
  rw [decimate, ZMod.val_cast_of_lt (mem_range.mp hj)]

/-- **A band-limited signal is recorded exactly** (target T2, corollary). If the spectrum of `x`
vanishes at every frequency `k + r K` with `0 < r < L`, the record reads `Y k = X k / L`. This is
the case an anti-aliasing filter produces by erasing the off-band energy. -/
theorem dft_decimate_of_band {K L : ℕ} [NeZero K] [NeZero L] (x : ZMod (K * L) → ℂ)
    (k : ZMod K)
    (hband : ∀ r ∈ range L, r ≠ 0 → 𝓕 x ((k.val + r * K : ℕ) : ZMod (K * L)) = 0) :
    𝓕 (decimate K L x) k = (L : ℂ)⁻¹ * 𝓕 x ((k.val : ℕ) : ZMod (K * L)) := by
  rw [dft_decimate, sum_eq_single 0 (fun r hr h0 => hband r hr h0)
    (fun h => absurd (mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne L))) h)]
  simp

/-- The transform of a constant signal vanishes off frequency `0`. -/
theorem dft_const_eq_zero {N : ℕ} [NeZero N] (c : ℂ) {k : ZMod N} (hk : k ≠ 0) :
    𝓕 (fun _ => c) k = 0 := by
  have hN : N ≠ 0 := NeZero.ne N
  have hndvd : ¬ N ∣ k.val := fun h => hk <| by
    rw [← ZMod.natCast_zmod_val k, ZMod.natCast_eq_zero_iff]
    exact h
  rw [dft_eq_sum_range, ← sum_mul]
  simp only [mul_comm _ k.val]
  rw [sum_rootN_pow hN, ite_eq_right_iff.mpr fun h => absurd h hndvd, zero_mul]

/-- Sanity for T2: the constant signal on `4` times, kept every second time, meets the band
hypothesis of `dft_decimate_of_band` at frequency `0`, because its spectrum vanishes at the
frequency `2`. -/
theorem dft_decimate_of_band_hypotheses :
    ∀ r ∈ range 2, r ≠ 0 →
      𝓕 (fun _ : ZMod (2 * 2) => (1 : ℂ)) (((0 : ZMod 2).val + r * 2 : ℕ) : ZMod (2 * 2)) = 0 := by
  intro r hr h0
  have hr1 : r = 1 := by
    have := mem_range.mp hr
    omega
  subst hr1
  exact dft_const_eq_zero 1 (by decide)

end LeanInterp.QueerSpectral
