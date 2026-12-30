module

public import HarmonicMap.SixSphere.SelfLHCoordinate
public import HarmonicMap.SixSphere.SelfLHMem
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Summing the radial gap in the angular subspace

III.6B.1 of `main.tex`. An orthonormal basis restores the full
squared norm on each target coordinate, including the moment of Q.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The radial energy estimate of (EV3) for one vector-valued profile. -/
theorem self_lh_subspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hm : ∀ t, f t ∈ V) (hm' : ∀ t, D t ∈ V)
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    36 * (∫ t, ‖selfLHRem ν f t‖ ^ 2 ∂ν) ≤
      (∫ t, ‖D t‖ ^ 2 + (1 - 6 * t ^ 2) * ‖f t‖ ^ 2 ∂ν) - 14 * ‖selfLHQ ν f‖ ^ 2 := by
  intro ν
  let e := stdOrthonormalBasis ℝ V
  have hs (x : E) (hx : x ∈ V) : ‖x‖ ^ 2 = ∑ i, ⟪x, (e i : E)⟫ ^ 2 :=
    (e.sum_sq_inner_left ⟨x, hx⟩).symm
  obtain ⟨hr, hq⟩ := self_lh_mem V a ha hf hm
  have h (i : Fin (Module.finrank ℝ V)) := self_lh_coordinate a ha hf hD he hd (e i : E)
  change ∀ t, selfLHRem ν f t ∈ V at hr
  change selfLHQ ν f ∈ V at hq
  apply le_sub_iff_add_le.mpr
  simp_rw [fun t => hs _ (hr t), hs _ hq, fun t => hs _ (hm' t), fun t => hs _ (hm t),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [integral_finsetSum _ (fun i _ => (h i).1), integral_finsetSum _ (fun i _ => (h i).2.1),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (h i).2.2

end HarmonicMap
