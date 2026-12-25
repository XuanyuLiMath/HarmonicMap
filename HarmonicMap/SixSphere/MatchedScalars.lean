module

public import HarmonicMap.Link.SingleField
public import HarmonicMap.SixSphere.SecondMatchedTest

/-!
# II.1.3: the inequalities (E.5) and (E.7)

The two matched tests after the choice of the scalars, and the height inequality `C_i ≥ 0` with its
sum (`main.tex` lines 1036–1055 and 1160–1184). Nothing is divided by `c = 1 - |ū|²` here.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- **The height inequality** `C_i ≥ 0` for a unit target vector `b`, not divided by `c = 1 - |ū|²`
(`main.tex` lines 1158–1167). -/
theorem height_nonneg (hu : IsStableLink 6 k u) {b : 𝔼 k} (hb : ‖b‖ = 1) :
    0 ≤ 6.25 * (1 - ‖sphereAverage u‖ ^ 2) - linkEnergy u
      + 47 / 28 * ‖(firstHarmonic u).adjoint b‖ ^ 2 + 35.75 * residualMass u b
      + 3 * residualExcess u b := by
  have hs := hu.toIsSmoothLink
  have hh := hu.harmonic
  have h1 := hu.stable _ (linkTestField_isLinkVariation u hs b)
  have h2 := shiftedJacobiForm_linkTestField_le (d := 6) hs hh (h := hShift 6)
    (by norm_num [hShift]) hb
  have h3 := integral_gradNormSq_mul_inner_sq (d := 6) hs hh b
  have h4 := integral_inner_sub_average_sq (d := 6) hs.contDiffOn b
  have h5 : ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)) = linkEnergy u := rfl
  have h6 : hShift 6 = 6.25 := by norm_num [hShift]
  rw [h3, h4, h5, h6] at h2
  rw [h6] at h1
  push_cast at h2
  linarith

/-- The sum of the heights over an orthonormal basis of the target (`main.tex` lines 1163–1168). -/
theorem sum_height_eq (hu : IsSmoothLink 6 k u)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)) :
    ∑ i, (6.25 * (1 - ‖sphereAverage u‖ ^ 2) - linkEnergy u
        + 47 / 28 * ‖(firstHarmonic u).adjoint (b i)‖ ^ 2 + 35.75 * residualMass u (b i)
        + 3 * residualExcess u (b i))
      = 6.25 * k * (1 - ‖sphereAverage u‖ ^ 2) - ((k : ℝ) - 2) * linkEnergy u := by
  have h1 := sum_residualMass (d := 6) hu.contDiffOn b
  have h2 := sum_residualExcess (d := 6) hu.contDiffOn b
  have h3 := sphere_pythagoras 6 u hu.contDiffOn
  have h4 : ∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 := by
    have h5 : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖u ξ‖ ^ 2 = 1 := fun ξ => by
      rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_pow]
    simp only [h5]; simp
  have h5 := sum_normSq_adjoint_eq_sphere_integral (d := 6) (firstHarmonic u) b
  have h6 : ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)) = linkEnergy u := rfl
  rw [h4] at h3
  rw [h6] at h2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, h1, h2, h5]
  simp only [linkResidual]
  push_cast at h3 ⊢
  linarith

/-- **(E.7)** before the enlargement of the denominators, not divided by `c`: with `S = ∑ l_i / M_i`
and `g = k h - (k - 2) E - k² h |ū|² / (1 + 25 (k - 1) / 21)`. -/
theorem second_test_scalar (hk : 4 ≤ k) (hu : IsStableLink 6 k u)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) {b : Fin 7 → 𝔼 k} (hb : Orthonormal ℝ b)
    {l : Fin 7 → ℝ} (hl : ∀ i, 0 ≤ l i) (hA : ∀ i, firstHarmonic u (e i) = √(l i) • b i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (b i) = √(l i) • e i) {g S : ℝ} {M : Fin 7 → ℝ}
    (hg : g = 6.25 * k - ((k : ℝ) - 2) * linkEnergy u
      - 6.25 * k ^ 2 * ‖sphereAverage u‖ ^ 2 * (21 / (25 * k - 4)))
    (hM : ∀ i, M i = (1 + 0.75 * k) + (2 * k - 5) / 7 * l i
          + (∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + (k - 1) * ⟪sphereAverage u, b i⟫ ^ 2 + (3 * k - 9) * residualMass u (b i)
          + 0.1 * (k - 4) * residualExcess u (b i))
    (hS : S = ∑ i, l i / M i) :
    0 ≤ g ∧ S * (((21 + 0.25 * k) / 7) ^ 2 + (k - 4) / 7 * g) ≤ g := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hD : (0 : ℝ) < 25 * k - 4 := by linarith
  have hM0 : ∀ i, 0 < M i := fun i => by
    rw [hM]
    have h1 : 0 ≤ ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
      integral_nonneg fun ξ => sq_nonneg _
    have h2 := residualMass_nonneg (u := u) (b i)
    have h3 := residualExcess_nonneg (d := 6) hu.contDiffOn (b i)
    have h4 : 0 ≤ (2 * (k : ℝ) - 5) / 7 * l i := mul_nonneg (by linarith) (hl i)
    have h5 : 0 ≤ ((k : ℝ) - 1) * ⟪sphereAverage u, b i⟫ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h6 : 0 ≤ (3 * (k : ℝ) - 9) * residualMass u (b i) := mul_nonneg (by linarith) h2
    have h7 : 0 ≤ 0.1 * ((k : ℝ) - 4) * residualExcess u (b i) := mul_nonneg (by linarith) h3
    linarith
  -- the choice `λ = δ k / (1 + 25 (k - 1) / 21)`
  have key : ∀ (β : Fin 7 → ℝ) (δ : ℝ), 0 ≤ (∑ i, β i ^ 2 * l i * M i)
      - (k - 4) / 7 * (∑ i, β i * l i) ^ 2 - 2 * δ * ((21 + 0.25 * k) / 7 * ∑ i, β i * l i)
      + δ ^ 2 * g := by
    intro β δ
    have h := second_test_nonneg hk hu e hb hl hA hA' β (δ * k * (21 / (25 * k - 4))) δ
    simp only [← hM] at h
    refine h.trans (le_of_eq ?_)
    rw [hg]
    have h1 : (21 / (25 * (k : ℝ) - 4)) * (1 + 25 * ((k : ℝ) - 1) / 21) = 1 := by
      field_simp; ring
    linear_combination (6.25 * ‖sphereAverage u‖ ^ 2 * δ ^ 2 * k ^ 2 * (21 / (25 * k - 4))) * h1
  have hg0 : 0 ≤ g := by simpa using key 0 1
  refine ⟨hg0, ?_⟩
  have hS0 : 0 ≤ S := by
    rw [hS]; exact Finset.sum_nonneg fun i _ => div_nonneg (hl i) (hM0 i).le
  have h1 : ∀ δ : ℝ, 0 ≤ g * (δ * δ) + -(2 * ((21 + 0.25 * k) / 7 * S)) * δ
      + (S - (k - 4) / 7 * S ^ 2) := by
    intro δ
    have h := key (fun i => (M i)⁻¹) δ
    have e1 : ∑ i, (M i)⁻¹ ^ 2 * l i * M i = S := by
      rw [hS]
      exact Finset.sum_congr rfl fun i _ => by have := (hM0 i).ne'; field_simp
    have e2 : ∑ i, (M i)⁻¹ * l i = S := by
      rw [hS]
      exact Finset.sum_congr rfl fun i _ => by rw [div_eq_inv_mul]
    rw [e1, e2] at h
    linarith
  have h2 := discrim_le_zero h1
  rw [discrim] at h2
  rcases hS0.eq_or_lt with h3 | h3
  · rw [← h3, zero_mul]; exact hg0
  · refine le_of_mul_le_mul_left ?_ h3
    linarith

/-- **(E.5)**, not divided by `c`, for any bound `z ≥ 0` with `∫ (u · ū)² ≤ |ū|² z`; and `l_i = 0`
when `G_i = 0` (`main.tex` lines 1036–1055). -/
theorem first_test_scalar (hk : 4 ≤ k) (hu : IsStableLink 6 k u)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) {l G : Fin 7 → ℝ}
    (hA : ∀ i j, ⟪firstHarmonic u (e i), firstHarmonic u (e j)⟫ = if i = j then l i else 0)
    (hl : ∀ i, 0 ≤ l i)
    (hG : ∀ i, G i = ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ ‖sphereAverage u‖ ^ 2 * z) :
    (∀ i, G i = 0 → l i = 0) ∧
      81 / 49 * ∑ i, l i / G i ≤ 6.25 * k - ((k : ℝ) - 2) * linkEnergy u
        - 6.25 * k ^ 2 * ‖sphereAverage u‖ ^ 2 / (1 + (k - 1) * z) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hD : 0 < 1 + ((k : ℝ) - 1) * z := by nlinarith
  have hzero : ∀ i, G i = 0 → l i = 0 := by
    intro i hi
    by_contra hne
    have hpos : 0 < l i := lt_of_le_of_ne (hl i) (Ne.symm hne)
    obtain ⟨C, hC⟩ : ∃ C, C = 6.25 * k - ((k : ℝ) - 2) * linkEnergy u := ⟨_, rfl⟩
    have h := first_test_nonneg hu e hA (Pi.single i ((|C| + 1) / l i)) 0
    simp only [← hG] at h
    have e1 : ∑ j, (Pi.single i ((|C| + 1) / l i) : Fin 7 → ℝ) j * l j = |C| + 1 := by
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]; field_simp
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_mul]
      · exact fun h => absurd (Finset.mem_univ i) h
    have e2 : ∑ j, (Pi.single i ((|C| + 1) / l i) : Fin 7 → ℝ) j ^ 2 * l j * G j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = i
      · rw [hj, hi, mul_zero]
      · rw [Pi.single_eq_of_ne hj]; ring
    rw [e1, e2] at h
    have := le_abs_self C
    have := abs_nonneg C
    linarith
  refine ⟨hzero, ?_⟩
  have h := first_test_nonneg hu e hA (fun i => 6 / 7 / G i) (k / (1 + (k - 1) * z))
  simp only [← hG] at h
  have e1 : ∑ i, 6 / 7 / G i * l i = 6 / 7 * ∑ i, l i / G i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (6 / 7 / G i) ^ 2 * l i * G i = 36 / 49 * ∑ i, l i / G i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : G i = 0
    · rw [hi]; simp
    · field_simp; ring
  rw [e1, e2] at h
  set B := ‖sphereAverage u‖ ^ 2
  set m := ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
  set c := (k : ℝ) / (1 + (k - 1) * z) with hc
  have h1 : c * (1 + (k - 1) * z) = k := by rw [hc]; field_simp
  have h2 : c ^ 2 * (6.25 * (B + ((k : ℝ) - 1) * m))
      ≤ c ^ 2 * (6.25 * (B + (k - 1) * (B * z))) := by
    have h3 := mul_le_mul_of_nonneg_left hz (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c)
  have h3 : c ^ 2 * (6.25 * (B + (k - 1) * (B * z))) = 6.25 * B * c * k := by
    linear_combination (6.25 * B * c) * h1
  have h4 : 6.25 * (k : ℝ) ^ 2 * B / (1 + (k - 1) * z) = 6.25 * B * c * k := by
    rw [hc]; ring
  rw [h4]
  linarith

end HarmonicMap
