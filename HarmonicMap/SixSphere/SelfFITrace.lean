module

public import HarmonicMap.SixSphere.SelfFITraceIdentity
import HarmonicMap.SixSphere.SelfFITraceT
import HarmonicMap.SixSphere.SelfFITraceMoment
import HarmonicMap.SixSphere.SelfFITraceRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trace bounds for the diagonal cubic forcing term

III.3D.1, `main.tex` lines 12894–12947. The variance identity bounds
the mean amplitude directly. Combine the two weighted moment estimates
with the normalized trace formula to obtain the first line of (FI3).
-/

open Finset

public section

namespace HarmonicMap

/-- The mean of the six strong amplitudes lies in the interval used in (FI3). -/
theorem self_fi_trace_mean (a δ : Fin 6 → ℝ) {ℓ : ℝ} (hδ : ∑ i, δ i = 0)
    (ha : ∀ i, a i ^ 2 = (7 - ℓ) / 6 + δ i) (ha₀ : ∀ i, 0.75 ≤ a i)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hn : (∑ i, (a i - (∑ j, a j) / 6) ^ 2) ≤ 0.1255) :
    1.0625 < (∑ i, a i) / 6 ∧ (∑ i, a i) / 6 < 1.081 := by
  let A := (∑ i, a i) / 6
  have hA : 0 ≤ A := div_nonneg
    (sum_nonneg fun i _ => (by norm_num : (0 : ℝ) ≤ 0.75).trans (ha₀ i)) (by norm_num)
  have he : (∑ i, (a i - A) ^ 2) = 7 - ℓ - 6 * A ^ 2 := by
    simp only [sub_sq, ha, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      hδ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    unfold A
    ring
  change (∑ i, (a i - A) ^ 2) ≤ 0.1255 at hn
  have hn₀ : 0 ≤ ∑ i, (a i - A) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  change 1.0625 < A ∧ A < 1.081
  constructor
  · by_contra! h
    linarith only [he, hn, hl', pow_le_pow_left₀ hA h 2]
  · by_contra! h
    linarith only [he, hn₀, hl, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.081) h 2]

/-- The two bounds on the normalized trace coordinate of the cubic matrix in (FI3). -/
theorem self_fi_trace (a δ : Fin 6 → ℝ) {ℓ v s : ℝ} (hδ : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (ha : ∀ i, a i ^ 2 = (7 - ℓ) / 6 + δ i)
    (ha₀ : ∀ i, 0.75 ≤ a i) (hd : ∀ i, |δ i| < 0.587) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hv' : v ≤ 0.059) (hs : 0 ≤ s) (hn : (∑ i, (a i - (∑ j, a j) / 6) ^ 2) ≤ 0.1255) :
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - T)
    let Di := fun i => 15.36 - 12.9 * v + 38 / 13 * δ i - 3.44 * δ i ^ 2
    let C := fun i => 2 * Real.sqrt (16 * s / 6237) * (99 / 128 * Di i * a i - b i)
    Real.sqrt s * (0.100 - 2.56 * v) ≤ (∑ i, C i) / Real.sqrt 6 ∧
      (∑ i, C i) / Real.sqrt 6 ≤ Real.sqrt s * (0.102 - 1.67 * v) := by
  intro S T b Di C
  have hv₀ : 0 ≤ v := by
    have h : 0 ≤ ∑ i, δ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h, hv]
  obtain ⟨ha₁, ha₂⟩ := self_fi_trace_mean a δ hδ ha ha₀ hl hl' hn
  obtain ⟨ht, ht'⟩ := self_fi_trace_t a δ hδ hv ha ha₀ hd hl hl'
  obtain ⟨hr, hr'⟩ := self_fi_trace_moment a δ hδ hv hn
  obtain ⟨h₁, h₂⟩ := self_fi_trace_rates hv₀ hv' ha₁.le ha₂.le ht ht' hr hr'
  have he := self_fi_trace_identity a δ (v := v) hδ hs
  exact ⟨(mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg s)).trans_eq he.symm,
    he.trans_le (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg s))⟩

end HarmonicMap
