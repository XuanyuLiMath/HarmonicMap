module

public import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Recovering angular projections from their two parities

III.4E.2–4, (4C.3) and (WH2) in `main.tex`. The reflected slice has
the sign of the angular degree. The parallelogram identity gives the
total mass of the two parity components.
-/

open Metric
open scoped ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

private theorem wh_reflect_split {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n : ℕ) (V W : H) :
    let E := (1 / 2 : ℝ) • V + (1 / 2 : ℝ) • ((-1 : ℝ) ^ n • W)
    let O := (1 / 2 : ℝ) • V + (-(1 / 2) : ℝ) • ((-1 : ℝ) ^ n • W)
    V = E + O ∧ W = (-1 : ℝ) ^ n • (E - O) ∧
      (‖V‖ ^ 2 + ‖W‖ ^ 2) / 2 = ‖E‖ ^ 2 + ‖O‖ ^ 2 := by
  intro E O
  have hv : V = E + O := by
    unfold E O
    module
  have hw : W = (-1 : ℝ) ^ n • (E - O) := by
    have hd : E - O = (-1 : ℝ) ^ n • W := by
      unfold E O
      module
    rw [hd, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  refine ⟨hv, hw, ?_⟩
  rw [hv, hw, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  linarith only [parallelogram_law_with_norm ℝ E O]

/-- The angular projections at opposite heights and the mean of their masses. -/
theorem self_wh_reflect {f g : 𝔽 → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (n : ℕ) :
    let E := harmonicProj 5 n (fun η : 𝕋 => (f η + g (-(η : 𝔽))) / 2)
    let O := harmonicProj 5 n (fun η : 𝕋 => (f η - g (-(η : 𝔽))) / 2)
    let V := harmonicProj 5 n (fun η : 𝕋 => f η)
    let W := harmonicProj 5 n (fun η : 𝕋 => g η)
    V = E + O ∧ W = (-1 : ℝ) ^ n • (E - O) ∧
      (‖V‖ ^ 2 + ‖W‖ ^ 2) / 2 = ‖E‖ ^ 2 + ‖O‖ ^ 2 := by
  intro E O V W
  have mf := memLp_sphere_of_continuousOn_homExt 5 f hf.continuousOn
  have mg := memLp_sphere_of_continuousOn_homExt 5 (fun ξ => g (-ξ))
    (contDiffOn_homExt_comp_neg hg).continuousOn
  have lin := fun t : ℝ => harmonicProj_linear_combo (j := n) (1 / 2) t
    mf.coeFn_toLp.symm mg.coeFn_toLp.symm
  have he : (fun η : 𝕋 => (f η + g (-(η : 𝔽))) / 2) =
      fun η : 𝕋 => 1 / 2 * f η + 1 / 2 * g (-(η : 𝔽)) := by
    funext η
    ring
  have ho : (fun η : 𝕋 => (f η - g (-(η : 𝔽))) / 2) =
      fun η : 𝕋 => 1 / 2 * f η + -(1 / 2) * g (-(η : 𝔽)) := by
    funext η
    ring
  unfold E O
  rw [he, ho, lin (1 / 2), lin (-(1 / 2)), harmonicProj_neg hg n]
  exact wh_reflect_split n V W

end HarmonicMap
