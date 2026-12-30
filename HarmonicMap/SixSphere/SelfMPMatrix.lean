module

public import HarmonicMap.SixSphere.SelfMPScalar
public import HarmonicMap.SixSphere.SelfMGMatrix
public import HarmonicMap.Defs.SelfMJ

/-!
# The matrix and scalar rows of the radial completion

III.6B.4 of `main.tex`. Use (ET2) on the same even profiles as in the
shifted terms and sum over all matrix entries.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The trace completion on an even centered profile with the given radial derivative. -/
theorem self_mp_trace (a : 𝔼) (ha : ‖a‖ = 1)
    {W D F : ℝ → ℝ} (hw : ContinuousOn W (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1)) (hf : ContinuousOn F (Icc (-1) 1))
    (ev : ∀ z ∈ Icc (-1) 1, W (-z) = W z)
    (hd : ∀ z ∈ Ioo (-1) 1, HasDerivAt W (D z / (1 - z ^ 2)) z)
    {η Z t m : ℝ} (he : 0 ≤ η) (hz : 0 < Z) (ht : 0 ≤ t) (hm : Z ≤ m + 11.68 * t)
    (d c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ z, Real.sqrt (1 - z ^ 2) * W z ∂ν) = 0 →
    selfMPResult ν η Z t d c F ≤ selfMJRow ν η m W D +
      (∫ z, F z * W z ∂ν) + t * selfMOPrice ν W d c := by
  intro ν h₀
  have h := self_mg_et a ha hw hD ev hd h₀
  exact (self_mp_scalar a ha hw hf he hz ht hm d c h₀).trans
    (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h he) le_rfl) le_rfl) le_rfl)

/-- A matrix source pairs entry by entry with the centered profile. -/
theorem self_mp_integral (a : 𝔼) (ha : ‖a‖ = 1)
    {W F : ℝ → 𝕄} (hw : ContinuousOn W (Icc (-1) 1)) (hf : ContinuousOn F (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ z, (F z * (W z)ᵀ).trace ∂ν) = ∑ i, ∑ j, ∫ z, F z i j * W z i j ∂ν := by
  intro ν
  have hi (i j) : Integrable (fun z => F z i j * W z i j) ν :=
    self_pair_integrable a ha ((self_le_mat_entry hf i j).mul (self_le_mat_entry hw i j))
  simp_rw [self_ak_pair]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)

/-- The symmetric and skew rows of (FL3), retaining the full matrix source. -/
theorem self_mp_matrix (a : 𝔼) (ha : ‖a‖ = 1)
    {W D F : ℝ → 𝕄} (hw : ContinuousOn W (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1)) (hf : ContinuousOn F (Icc (-1) 1))
    (ev : ∀ z ∈ Icc (-1) 1, W (-z) = W z)
    (hd : ∀ z ∈ Ioo (-1) 1, ∀ i j,
      HasDerivAt (fun q => W q i j) (D z i j / (1 - z ^ 2)) z)
    {η Z t m : ℝ} (he : 0 ≤ η) (hz : 0 < Z) (ht : 0 ≤ t) (hm : Z ≤ m + 11.68 * t)
    (B C : 𝕄) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∀ i j, (∫ z, Real.sqrt (1 - z ^ 2) * W z i j ∂ν) = 0) →
    (∑ i, ∑ j, selfMPResult ν η Z t (B i j) (C i j) (fun z => F z i j)) ≤
      selfMJRow ν η m (fun z => ‖W z‖) (fun z => ‖D z‖) + (∫ z, (F z * (W z)ᵀ).trace ∂ν) +
        t * (∑ i, ∑ j, selfMOPrice ν (fun z => W z i j) (B i j) (C i j)) := by
  intro ν h₀
  have h := self_mg_matrix a ha hw hD ev hd h₀
  unfold selfMJRow
  refine le_trans ?_ (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left h he) le_rfl) le_rfl) le_rfl)
  rw [self_mp_integral a ha hw hf, self_le_frobenius a ha hw, self_ak_frobenius]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact self_mp_scalar a ha (self_le_mat_entry hw i j) (self_le_mat_entry hf i j)
    he hz ht hm (B i j) (C i j) (h₀ i j)

end HarmonicMap
