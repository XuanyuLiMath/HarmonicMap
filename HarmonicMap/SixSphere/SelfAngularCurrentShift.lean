module

public import HarmonicMap.SixSphere.SelfAngularIdentity
import HarmonicMap.Calculus.LinearHomExt
import HarmonicMap.Sphere.Measure

/-!
# The angular current of the displacement

III.2A.2, `main.tex` lines 10527–10547. Move the angular operator to
the position vector in the cross term. The weak component then accounts
for the difference between the strong norm and one.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem current_shift_point (p η R : 𝔽) (y : ℝ) (hu : ‖p‖ ^ 2 + y ^ 2 = 1) :
    ⟪p - η, R - (5 : ℝ) • η - (5 : ℝ) • (p - η)⟫ - 5 * y ^ 2 =
      ⟪p, R⟫ - 5 + ⟪p, (5 : ℝ) • η⟫ - ⟪η, R⟫ := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm η p]
  linarith only [hu]

/-- The shifted form on the displacement is the angular current of the
strong field minus the angular eigenvalue of the position vector. -/
theorem self_angular_current_shift {p : 𝔽 → 𝔽} (hp : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ)
    (y : 𝔽 → ℝ) (hu : ∀ η ∈ sphere (0 : 𝔽) 1, ‖p η‖ ^ 2 + y η ^ 2 = 1) :
    let b := fun η => p η - η
    (∫ η, ⟪p η, currentOperator p η⟫ ∂σ) - 5 =
      ∫ η, ⟪b η, currentOperator b η - (5 : ℝ) • b η⟫ - 5 * y η ^ 2 ∂σ := by
  intro b
  let I : 𝔽 → 𝔽 := fun η => η
  have hI : ContDiffOn ℝ ∞ (homExt I) {0}ᶜ :=
    contDiffOn_homExt_clm (d := 5) (ContinuousLinearMap.id ℝ 𝔽)
  have hi := (self_angular_current hp hp).1
  obtain ⟨hj, hjk⟩ := self_angular_current hp hI
  have hk := (self_angular_current hI hp).1
  have he (η : 𝕋) :
      ⟪b η, currentOperator b η - (5 : ℝ) • b η⟫ - 5 * y η ^ 2 =
      ⟪p η, currentOperator p η⟫ - 5 + ⟪p η, currentOperator I η⟫ -
        ⟪I η, currentOperator p η⟫ := by
    unfold b I
    rw [self_angular_current_sub hp η.property, self_angular_identity η.property]
    exact current_shift_point _ _ _ _ (hu η η.property)
  have hc : Integrable (fun _ : 𝕋 => (5 : ℝ)) σ := integrable_const _
  have h₁ : Integrable (fun η : 𝕋 => ⟪p η, currentOperator p η⟫ - 5) σ := hi.sub hc
  have h₂ : Integrable (fun η : 𝕋 => ⟪p η, currentOperator p η⟫ - 5 +
      ⟪p η, currentOperator I η⟫) σ := h₁.add hj
  rw [integral_congr_ae (Filter.Eventually.of_forall he),
    integral_sub h₂ hk, integral_add h₁ hj, integral_sub hi hc,
    hjk, add_sub_cancel_right, integral_const, probReal_univ, one_smul]

end HarmonicMap
