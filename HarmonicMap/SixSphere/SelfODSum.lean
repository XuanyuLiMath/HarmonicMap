module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import HarmonicMap.SixSphere.SelfMomentEightMean

/-!
# Summing the axis estimates for the symmetric source

III.7D.3 of `main.tex`. Keep the signed product for the midpoint of
the mixed coefficient interval and apply Cauchy to the remaining term.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Sum the six axis bounds and control the absolute mixed sum by the product of norms. -/
theorem self_od_sum (b v : 𝔽) (f : Fin 6 → ℝ) (X V L R : ℝ) (hl : L ≤ R)
    (hf : ∀ i, f i ≤ X * b i ^ 2 + V * v i ^ 2 + (R + L) * (b i * v i) +
      (R - L) * |b i * v i|) :
    (∑ i, f i) ≤ X * ‖b‖ ^ 2 + V * ‖v‖ ^ 2 + (R + L) * ⟪b, v⟫ +
      (R - L) * ‖b‖ * ‖v‖ := by
  have hi (x y : 𝔽) : (∑ i, x i * y i) = ⟪x, y⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial]
  have hs (x : 𝔽) : (∑ i, x i ^ 2) = ‖x‖ ^ 2 := by
    simpa only [sq, real_inner_self_eq_norm_sq] using hi x x
  have hc : (∑ i, |b i * v i|) ≤ ‖b‖ * ‖v‖ := by
    simpa only [hs, Real.sqrt_sq (norm_nonneg _)] using (self_moment_eight_mean b v).1
  apply (Finset.sum_le_sum fun i _ => hf i).trans
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs, hi, mul_assoc (R - L)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hl))

end HarmonicMap
