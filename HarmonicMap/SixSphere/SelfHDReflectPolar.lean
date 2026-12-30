module

public import HarmonicMap.Defs.SelfHD
import HarmonicMap.Sphere.Measure
import Mathlib.Tactic.Ring

/-!
# Reflection of the angular moment integrals

III.4G.4 and III.5B.2 of `main.tex`. Polarize the coordinate product
and the two scalar factors of each angular pairing.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem hd_reflect_integrals {f g p q : 𝕋 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : Continuous p) (hq : Continuous q)
    (h : ∀ η, f η + g η = 2 * (p η + q η)) :
    (∫ η, f η ∂σ) + (∫ η, g η ∂σ) = 2 * ((∫ η, p η ∂σ) + ∫ η, q η ∂σ) := by
  rw [← integral_add (integrable_sphere_of_continuous 5 _ hf)
      (integrable_sphere_of_continuous 5 _ hg),
    ← integral_add (integrable_sphere_of_continuous 5 _ hp)
      (integrable_sphere_of_continuous 5 _ hq), ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ h)

/-- Reflection of the scalar product in the trace and position terms. -/
theorem self_hd_reflect_product {f g p q : 𝕋 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : Continuous p) (hq : Continuous q) :
    (∫ η, f η * p η ∂σ) + (∫ η, g η * q η ∂σ) =
      2 * ((∫ η, (1 / 2 * (f η + g η)) * (1 / 2 * (p η + q η)) ∂σ) +
        ∫ η, (1 / 2 * (f η - g η)) * (1 / 2 * (p η - q η)) ∂σ) := by
  refine hd_reflect_integrals (hf.mul hp) (hg.mul hq)
    ((continuous_const.mul (hf.add hg)).mul (continuous_const.mul (hp.add hq)))
    ((continuous_const.mul (hf.sub hg)).mul (continuous_const.mul (hp.sub hq))) ?_
  intro η
  ring

/-- The coordinate-weighted norm obeys the same parallelogram identity. -/
theorem self_hd_reflect_norm {F G : 𝕋 → 𝔽} (hf : Continuous F) (hg : Continuous G) (J : 𝔽) :
    (∫ η : 𝕋, ⟪(η : 𝔽), J⟫ * ‖F η‖ ^ 2 ∂σ) +
      (∫ η : 𝕋, ⟪(η : 𝔽), J⟫ * ‖G η‖ ^ 2 ∂σ) =
      2 * ((∫ η : 𝕋, ⟪(η : 𝔽), J⟫ * ‖(1 / 2 : ℝ) • (F η + G η)‖ ^ 2 ∂σ) +
        ∫ η : 𝕋, ⟪(η : 𝔽), J⟫ * ‖(1 / 2 : ℝ) • (F η - G η)‖ ^ 2 ∂σ) := by
  have hj : Continuous (fun η : 𝕋 => (⟪(η : 𝔽), J⟫ : ℝ)) :=
    continuous_subtype_val.inner continuous_const
  refine hd_reflect_integrals (hj.mul (hf.norm.pow 2)) (hj.mul (hg.norm.pow 2))
    (hj.mul (((continuous_const (y := (1 / 2 : ℝ))).smul (hf.add hg)).norm.pow 2))
    (hj.mul (((continuous_const (y := (1 / 2 : ℝ))).smul (hf.sub hg)).norm.pow 2)) ?_
  intro η
  simp only [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

end HarmonicMap
