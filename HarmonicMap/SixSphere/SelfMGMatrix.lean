module

public import HarmonicMap.SixSphere.SelfMGET
public import HarmonicMap.SixSphere.SelfLZMatrix
public import HarmonicMap.SixSphere.SelfLEMat

/-!
# The matrix version of (ET2)

III.6B.4 of `main.tex`. Every entry of a centered even matrix
profile obeys the same two-mode inequality.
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

/-- The centered third and fifth coefficients control each matrix energy. -/
theorem self_mg_matrix (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → 𝕄}
    (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, W (-t) = W t)
    (hd : ∀ t ∈ Ioo (-1) 1, ∀ i j,
      HasDerivAt (fun z => W z i j) (D t i j / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let C := fun f : ℝ → ℝ => Matrix.of (fun i j => ∫ t, f t * W t i j ∂ν)
    (∀ i j, (∫ t, Real.sqrt (1 - t ^ 2) * W t i j ∂ν) = 0) →
    selfMGD * ‖C selfMGThree - (selfMGC / selfMGD) • C selfMGFive‖ ^ 2 ≤
      selfMGEnergy ν (fun t => ‖W t‖) (fun t => ‖D t‖) := by
  intro ν C h₀
  have hs : Continuous (fun t : ℝ => 1 - t ^ 2) := continuous_const.sub (continuous_id.pow 2)
  have hb : Continuous (fun t : ℝ => 6.3536 + 1.14 * (1 - t ^ 2)) :=
    continuous_const.add (continuous_const.mul hs)
  dsimp only [selfMGEnergy, C, ν]
  rw [self_ak_frobenius, self_lz_frobenius a ha hD _ hb, self_le_frobenius a ha hw,
    self_lz_frobenius a ha hw _ hs]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact self_mg_et a ha (self_le_mat_entry hw i j) (self_le_mat_entry hD i j)
    (fun t ht => congrArg (fun M : 𝕄 => M i j) (he t ht)) (fun t ht => hd t ht i j) (h₀ i j)

end HarmonicMap
