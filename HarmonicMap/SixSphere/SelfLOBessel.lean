module

public import HarmonicMap.SixSphere.SelfLLCoeff
import HarmonicMap.SixSphere.SelfLKProjection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The low coefficient mass in the inverse estimate

III.6B.2 of `main.tex`, (EV6). In every angular coordinate the
residual outside the constant and quadratic modes has nonnegative
squared mass. Sum these inequalities in the angular subspace.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two low coefficient squares are bounded by the full radial mass. -/
theorem self_lo_bessel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → E} (hf : ContinuousOn f (Icc (-1) 1))
    (hm : ∀ t, f t ∈ V) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ‖selfLLCoeff ν f 0‖ ^ 2 + ‖selfLLCoeff ν f 2‖ ^ 2 ≤ ∫ t, ‖f t‖ ^ 2 ∂ν := by
  intro ν
  let e := stdOrthonormalBasis ℝ V
  have hs (x : E) (hx : x ∈ V) : ‖x‖ ^ 2 = ∑ i, ⟪x, (e i : E)⟫ ^ 2 :=
    (e.sum_sq_inner_left ⟨x, hx⟩).symm
  have hc (j : ℕ) : selfLLCoeff ν f j ∈ V := self_ll_mem V a ha hf hm j
  have hF (i : Fin (Module.finrank ℝ V)) :
      ContinuousOn (fun t => ⟪f t, (e i : E)⟫) (Icc (-1) 1) :=
    hf.inner (𝕜 := ℝ) continuousOn_const
  have hi (i : Fin (Module.finrank ℝ V)) : Integrable (fun t => ⟪f t, (e i : E)⟫ ^ 2) ν :=
    self_pair_integrable a ha ((hF i).pow 2)
  simp_rw [hs _ (hc 0), hs _ (hc 2), fun t => hs _ (hm t)]
  rw [← Finset.sum_add_distrib, integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [self_ll_coeff a ha hf (e i : E) 0, self_ll_coeff a ha hf (e i : E) 2,
    self_lk_mass a ha (hF i)]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

end HarmonicMap
