module

public import HarmonicMap.SixSphere.SelfDeltaPair
public import HarmonicMap.Sphere.Parseval
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Ring

/-!
# The diagonal angular series at a fixed height

III.4C.2, (4C.2) of `main.tex` lines 14687–14704. The two mass terms
lose their degree-zero contributions. The angular Dirichlet integral
is unchanged because the constant eigenvalue vanishes.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The diagonal contribution of the positive weak angular degrees in (4C.2). -/
theorem self_aw_diagonal {y : 𝔽 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    {D : 𝕋 → ℝ} (hd : Continuous D) (A B V : ℝ) :
    let Y := fun n => harmonicProj 5 (n + 1) (fun η : 𝕋 => y η)
    let X := fun n => harmonicProj 5 (n + 1) D
    HasSum (fun n : ℕ => B * ‖X n‖ ^ 2 +
      (V + ((n : ℝ) + 1) * ((n : ℝ) + 5) * A) * ‖Y n‖ ^ 2)
      (B * ((∫ η, D η ^ 2 ∂σ) - (∫ η, D η ∂σ) ^ 2) +
        A * (∫ η : 𝕋, gradNormSq (homExt y) η ∂σ) +
        V * ((∫ η : 𝕋, y η ^ 2 ∂σ) - (∫ η : 𝕋, y η ∂σ) ^ 2)) := by
  intro Y X
  have md := memLp_of_continuous_sphere hd
  have my := memLp_sphere_of_continuousOn_homExt 5 y hy.continuousOn
  have hx := self_delta_pair md md
  have hm := self_delta_pair my my
  simp only [real_inner_self_eq_norm_sq, ← sq] at hx hm
  have he := (hasSum_nat_add_iff' 1).mpr (sphere_dirichlet_parseval 5 y hy)
  have hz : sphericalEigenvalue 5 0 = 0 := by simp [sphericalEigenvalue]
  simp only [Finset.sum_range_one, hz, zero_mul, sub_zero, harmonicComponentSq_eq_normSq] at he
  refine (((hx.mul_left B).add (he.mul_left A)).add (hm.mul_left V)).congr_fun fun n => ?_
  simp only [X, Y, sphericalEigenvalue, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

end HarmonicMap
