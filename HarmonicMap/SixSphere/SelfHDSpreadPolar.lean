module

public import HarmonicMap.Defs.SelfAK
import HarmonicMap.SixSphere.SelfAxesCoordinate
import HarmonicMap.SixSphere.SelfECTranslate
import HarmonicMap.Sphere.Measure
import Mathlib.Tactic.Ring

/-!
# The angular spread on two reflected latitudes

III.4G.4 and III.5B.1 of `main.tex`. Insert the multiplier 54 into
the test matrix. The linear pairing uses the sum of the fields,
and the quadratic pairing uses both height parities.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem hd_theta_scale (S : 𝕄) (w : 𝔽) :
    selfAKTheta ((54 : ℝ) • S) w = 54 * selfAKTheta S w := by
  simp only [selfAKTheta, map_smul, LinearMap.smul_apply, real_inner_smul_right]
  ring

/-- The two angular identities for the linear and quadratic parts of (AX5). -/
theorem self_hd_spread_polar {q g : 𝕋 → 𝔽} (hq : Continuous q) (hg : Continuous g)
    (S : 𝕄) (r : ℝ) :
    let T := (54 : ℝ) • S
    let F := fun (c : ℝ) η => (1 / 2 : ℝ) • (q η + c • g η)
    let Y := fun (f : 𝕋 → 𝔽) => ∫ η : 𝕋, r * ⟪f η, selfAKLower S η⟫ ∂σ
    let J := fun (f : 𝕋 → 𝔽) => ∫ η : 𝕋, r * (selfAKTheta S η * ‖f η‖ ^ 2) ∂σ
    let L := Real.sqrt 3 * r * (∫ η : 𝕋, ⟪F 1 η, selfAKLower T η⟫ ∂σ)
    let K := fun c => r * (∫ η : 𝕋, selfAKTheta T η * ‖F c η‖ ^ 2 ∂σ)
    2 * L = Real.sqrt 3 * 54 * (Y q + Y g) ∧
      2 * (K 1 + K (-1)) = 54 * (J q + J g) := by
  intro T F Y J L K
  have ch : Continuous (fun η : 𝕋 => selfAKLower S η) :=
    (self_axes_tests_continuous S).1.comp continuous_subtype_val
  have ct (U : 𝕄) : Continuous (fun η : 𝕋 => selfAKTheta U η) :=
    (self_axes_tests_continuous U).2.comp continuous_subtype_val
  have cf (c : ℝ) : Continuous (F c) :=
    (continuous_const (y := (1 / 2 : ℝ))).smul (hq.add ((continuous_const (y := c)).smul hg))
  have ik (c : ℝ) : Integrable (fun η : 𝕋 => selfAKTheta T η * ‖F c η‖ ^ 2) σ :=
    integrable_sphere_of_continuous 5 _ ((ct T).mul ((cf c).norm.pow 2))
  have ij {f : 𝕋 → 𝔽} (hf : Continuous f) :
      Integrable (fun η : 𝕋 => r * (selfAKTheta S η * ‖f η‖ ^ 2)) σ :=
    integrable_sphere_of_continuous 5 _ (continuous_const.mul ((ct S).mul (hf.norm.pow 2)))
  have iy {f : 𝕋 → 𝔽} (hf : Continuous f) :
      Integrable (fun η : 𝕋 => r * ⟪f η, selfAKLower S η⟫) σ :=
    integrable_sphere_of_continuous 5 _ (continuous_const.mul (hf.inner ch))
  constructor
  · unfold L Y
    rw [← integral_add (iy hq) (iy hg), ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [F, T, one_smul, self_ec_lower_smul, real_inner_smul_left,
      real_inner_smul_right, inner_add_left]
    ring
  · unfold K J
    rw [← mul_add, ← integral_add (ik 1) (ik (-1)), ← integral_add (ij hq) (ij hg),
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [F, T, one_smul, neg_one_smul, ← sub_eq_add_neg, hd_theta_scale,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_add_sq_real, norm_sub_sq_real]
    ring

end HarmonicMap
