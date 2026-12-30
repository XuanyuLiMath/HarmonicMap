module

public import HarmonicMap.SixSphere.SelfPairTrace
import HarmonicMap.SixSphere.SelfPairAlgebra
import HarmonicMap.SixSphere.SelfModeFormIntegral
import Mathlib.Tactic.Ring

/-!
# The angular integrals before transferring radial derivatives

III.2B.3 and III.2C.4, `main.tex` lines 11117–11125 and 11465–11482.
Polarize the strong angular terms of (2B.2), counting an adjacent pair
once. Both trace integrals come from the current operator.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


private theorem raw_coefficients (i : ℕ) (J M d P : 𝔽) (x y : Fin 6 → 𝓛) :
    selfModeInteraction J (M + P - (2 * (i : ℝ) + 8) • d) (M + P + (2 * (i : ℝ) + 2) • d) x y =
      selfModeInteraction J (M + P - (8 : ℝ) • d) (M + P - (8 : ℝ) • d) x y +
        2 * (-(i : ℝ) * selfPairI d x y + ((i : ℝ) + 5) * selfPairI d y x) := by
  simp only [self_pair_form, self_pair_sub, self_pair_add, self_pair_smul]
  ring

/-- The raw adjacent integrand as the seven tested angular terms of (2B.2).
Here U and V represent the radial derivatives of B and C. -/
theorem self_pair_raw_angular {i : ℕ} {B C U V : 𝔽 → 𝔽} {x y X Y : Fin 6 → 𝓛}
    (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) (hC : ContDiffOn ℝ ∞ (homExt C) {0}ᶜ)
    (hx : ∀ k, x k ∈ sphericalHarmonic 5 i) (hy : ∀ k, y k ∈ sphericalHarmonic 5 (i + 1))
    (hX : ∀ k, ⇑(x k) =ᵐ[σ] fun η => B η k)
    (hY : ∀ k, ⇑(y k) =ᵐ[σ] fun η => C η k)
    (hU : ∀ k, ⇑(X k) =ᵐ[σ] fun η => U η k)
    (hV : ∀ k, ⇑(Y k) =ᵐ[σ] fun η => V η k) (t : ℝ) (J M d D P : 𝔽) :
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let T := fun (W : 𝔽 → 𝔽) (η : 𝕋) => ∑ j, ⟪fderiv ℝ (homExt W) η (e j), e j⟫
    let a := M + P - (8 : ℝ) • d
    selfPairRaw i t J M d D P x y X Y =
      (∫ η : 𝕋, ⟪(η : 𝔽), J⟫ * ⟪B η, C η⟫ ∂σ) +
      (∫ η : 𝕋, ⟪(η : 𝔽), B η⟫ * ⟪C η, a⟫ ∂σ) +
      (∫ η : 𝕋, ⟪(η : 𝔽), C η⟫ * ⟪B η, a⟫ ∂σ) +
      2 * ((∫ η : 𝕋, T B η * ⟪C η, d⟫ ∂σ) + (∫ η : 𝕋, T C η * ⟪B η, d⟫ ∂σ)) -
      2 * t * ((∫ η : 𝕋, ⟪(η : 𝔽), U η⟫ * ⟪C η, D⟫ ∂σ) +
        (∫ η : 𝕋, ⟪(η : 𝔽), V η⟫ * ⟪B η, D⟫ ∂σ)) := by
  intro e T a
  obtain ⟨h₁, h₂⟩ := self_pair_traces hB hC hx hy hX hY d
  have hu : selfPairI D X y = ∫ η : 𝕋, ⟪(η : 𝔽), U η⟫ * ⟪C η, D⟫ ∂σ :=
    self_mode_axis_pair hU hY D
  have hv : selfPairI D Y x = ∫ η : 𝕋, ⟪(η : 𝔽), V η⟫ * ⟪B η, D⟫ ∂σ :=
    self_mode_axis_pair hV hX D
  rw [selfPairRaw, raw_coefficients, self_mode_form_integral hX hY, hu, hv, h₁, h₂]

end HarmonicMap
