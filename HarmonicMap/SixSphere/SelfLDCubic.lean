module

public import HarmonicMap.SixSphere.SelfLBCubicMap
public import HarmonicMap.SixSphere.SelfLBGamma
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differentiating the varying cubic field

III.6A.5 of `main.tex`, (6A.3). The weighted derivative acts on
both the cubic multiplier and the matrix of the linear field.
-/

open Set
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ld_product {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b c : ℝ) (x y : V) :
    b • (a • y) + (a * c) • x = a • (c • x + b • y) := by
  rw [smul_add, smul_smul a c, smul_comm b a, add_comm]

/-- The varying cubic and its weighted derivative extend continuously to both poles. -/
theorem self_ld_cubic {S R : ℝ → 𝕄} (hs : ContinuousOn S (Icc (-1) 1))
    (hr : ContinuousOn R (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt S ((1 - t ^ 2)⁻¹ • R t) t) :
    let C := fun t => selfLBGammaVar t • selfLBCubic (S t)
    let E := fun t => selfLBGammaT t • selfLBCubic (S t) + selfLBGammaVar t • selfLBCubic (R t)
    ContinuousOn C (Icc (-1) 1) ∧ ContinuousOn E (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1) 1, HasDerivAt C ((1 - t ^ 2)⁻¹ • E t) t := by
  obtain ⟨Q, hQ⟩ := self_lb_cubic_map
  obtain ⟨-, hc, he, hg⟩ := self_lb_gamma
  rw [← hQ]
  intro C E
  have cs := Q.continuous.comp_continuousOn hs
  have cr := Q.continuous.comp_continuousOn hr
  refine ⟨hc.continuousOn.smul cs, (he.continuousOn.smul cs).add (hc.continuousOn.smul cr), ?_⟩
  intro t ht
  have dq : HasDerivAt (fun z => Q (S z)) ((1 - t ^ 2)⁻¹ • Q (R t)) t :=
    (Q.hasFDerivAt.comp_hasDerivAt t (hd t ht)).congr_deriv (map_smul Q _ _)
  refine ((hg t ht).2.smul dq).congr_deriv ?_
  exact ld_product ((1 - t ^ 2)⁻¹) (selfLBGammaVar t) (selfLBGammaT t) (Q (S t)) (Q (R t))

end HarmonicMap
