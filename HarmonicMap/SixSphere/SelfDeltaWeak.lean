module

public import HarmonicMap.SixSphere.SelfDeltaPair
import HarmonicMap.Sphere.Isometry
import HarmonicMap.SixSphere.ExteriorTail
import Mathlib.Tactic.Ring

/-!
# Weak part of the displacement residual

III.4B.4 and III.4C.2 of `main.tex`. Reflect the second latitude
in its angular variable to convert height parity to antipodal
parity. The integral of the product is unchanged because it is
a difference of squares.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Difference of the weak variances at opposite heights, in antipodal harmonics. -/
theorem self_delta_weak (f g : 𝔽 → ℝ) (hf : Continuous fun η : 𝕋 => f η)
    (hg : Continuous fun η : 𝕋 => g η) :
    let E := fun η : 𝕋 => (f η + g (-(η : 𝔽))) / 2
    let O := fun η : 𝕋 => (f η - g (-(η : 𝔽))) / 2
    let V := fun p : 𝔽 → ℝ => (∫ η : 𝕋, p η ^ 2 ∂σ) - (∫ η : 𝕋, p η ∂σ) ^ 2
    HasSum (fun n : ℕ => ⟪harmonicProj 5 (n + 1) E, harmonicProj 5 (n + 1) O⟫)
      ((V f - V g) / 4) := by
  intro E O V
  let F := fun η : 𝕋 => f η
  let G := fun η : 𝕋 => g (-(η : 𝔽))
  have cg : Continuous G := hg.comp continuous_neg
  have ce : Continuous E := (hf.add cg).div_const _
  have co : Continuous O := (hf.sub cg).div_const _
  have h := self_delta_pair (memLp_of_continuous_sphere ce) (memLp_of_continuous_sphere co)
  have hi : Integrable F σ := integrable_sphere_of_continuous 5 _ hf
  have hj : Integrable G σ := integrable_sphere_of_continuous 5 _ cg
  have hm : (∫ η, G η ∂σ) = (∫ η : 𝕋, g η ∂σ) :=
    sphere_integral_comp_isometry (LinearIsometryEquiv.neg ℝ) g
  have hn : (∫ η, G η ^ 2 ∂σ) = (∫ η : 𝕋, g η ^ 2 ∂σ) :=
    sphere_integral_comp_isometry (LinearIsometryEquiv.neg ℝ) (fun y => g y ^ 2)
  have hp (η) : E η * O η = (F η ^ 2 - G η ^ 2) / 4 := by
    unfold E O F G
    ring
  simp only [hp] at h
  have he : E = fun η => (F η + G η) / 2 := rfl
  have ho : O = fun η => (F η - G η) / 2 := rfl
  suffices (∫ η, (F η ^ 2 - G η ^ 2) / 4 ∂σ) -
      (∫ η, E η ∂σ) * (∫ η, O η ∂σ) = (V f - V g) / 4 by rw [← this]; exact h
  have iF : Integrable (fun η => F η ^ 2) σ := integrable_sphere_of_continuous 5 _ (hf.pow 2)
  have iG : Integrable (fun η => G η ^ 2) σ := integrable_sphere_of_continuous 5 _ (cg.pow 2)
  rw [he, ho, integral_div, integral_div, integral_div, integral_sub iF iG,
    integral_add hi hj, integral_sub hi hj, hm, hn]
  unfold F V
  ring

end HarmonicMap
