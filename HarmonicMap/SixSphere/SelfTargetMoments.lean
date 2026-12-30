module

public import HarmonicMap.SixSphere.SelfTargetContinuous
import Mathlib.Tactic.Ring

/-!
# Three polynomial tests of the rotation identity

III.2A.2 and III.2B, `main.tex` lines 10582–10593 and 10920–10933.
Apply the smooth identity to the profiles r³z, r³ and r⁵.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem target_add_zero {f g h : 𝕊 → ℝ} (c : ℝ)
    (cg : Continuous g) (ch : Continuous h)
    (he : ∀ ξ, f ξ = g ξ + c * h ξ) (hz : (∫ ξ, h ξ ∂μ) = 0) :
    (∫ ξ, f ξ ∂μ) = ∫ ξ, g ξ ∂μ := by
  rw [integral_congr_ae (Filter.Eventually.of_forall he),
    integral_add (integrable_sphere_of_continuous 6 _ cg)
      ((integrable_sphere_of_continuous 6 _ ch).const_mul c),
    integral_const_mul, hz, mul_zero, add_zero]

/-- The weighted current (2A.3) and its two odd height moments. -/
theorem self_target_moments {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a b : 𝔼) (ha : ‖a‖ = 1)
    (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0) (b₀ : ℝ) :
    let z := fun x => (⟪x, a⟫ : ℝ)
    let τ := fun x => (⟪u x, T x⟫ : ℝ)
    let y := fun x => (⟪u x, b⟫ : ℝ)
    let Y := fun x => (⟪conformalField u a x, b⟫ : ℝ)
    let J := fun x => τ x * Y x - y x * ⟪conformalField u a x, T x⟫
    let L := fun x => 2 * (1 - z x ^ 2) * ⟪conformalField u (T.adjoint (u x)) x, b⟫ +
      2 * z x * τ x * Y x - 5 * τ x * y x
    (∫ ξ : 𝕊, (1 + b₀ * z ξ ^ 2) * J ξ ∂μ) =
      (1 + b₀ / 4) * (∫ ξ : 𝕊, J ξ ∂μ) + b₀ / 4 * (∫ ξ : 𝕊, z ξ * L ξ ∂μ) ∧
    (∫ ξ : 𝕊, z ξ * J ξ ∂μ) = (1 / 3 : ℝ) * ∫ ξ : 𝕊, L ξ ∂μ ∧
    (∫ ξ : 𝕊, (1 - z ξ ^ 2) * z ξ * J ξ ∂μ) =
      (1 / 5 : ℝ) * ∫ ξ : 𝕊, (1 - z ξ ^ 2) * L ξ ∂μ := by
  intro z τ y Y J L
  have cz : Continuous fun ξ : 𝕊 => z ξ := continuous_subtype_val.inner continuous_const
  have cs : Continuous fun ξ : 𝕊 => 1 - z ξ ^ 2 := continuous_const.sub (cz.pow 2)
  obtain ⟨cj, cl⟩ := self_target_continuous hu a b T
  change Continuous (fun ξ : 𝕊 => J ξ) at cj
  change Continuous (fun ξ : 𝕊 => L ξ) at cl
  have hp (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) :
      (∫ ξ : 𝕊, ((1 - z ξ ^ 2) * deriv w (z ξ) - 3 * z ξ * w (z ξ)) * J ξ +
        w (z ξ) * L ξ ∂μ) = 0 :=
    self_target_profile hu hharm a b ha T hT w hw
  have cp (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) :
      Continuous (fun ξ : 𝕊 => ((1 - z ξ ^ 2) * deriv w (z ξ) -
        3 * z ξ * w (z ξ)) * J ξ + w (z ξ) * L ξ) := by
    have cw := hw.continuous.comp cz
    have cd := (hw.continuous_deriv (by simp)).comp cz
    exact (((cs.mul cd).sub ((continuous_const.mul cz).mul cw)).mul cj).add (cw.mul cl)
  refine ⟨?_, ?_, ?_⟩
  · have iz : Integrable (fun ξ : 𝕊 => z ξ * L ξ) μ :=
      integrable_sphere_of_continuous 6 _ (cz.mul cl)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_sphere_of_continuous 6 _ cj).const_mul _)
        (iz.const_mul _)]
    refine target_add_zero (-(b₀ / 4)) ((continuous_const.mul cj).add
      (continuous_const.mul (cz.mul cl))) (cp id contDiff_id) (fun ξ => ?_) (hp id contDiff_id)
    simp only [deriv_id, id_eq]
    ring
  · rw [← integral_const_mul]
    refine target_add_zero (-(1 / 3)) (continuous_const.mul cl)
      (cp (fun _ => 1) contDiff_const) (fun ξ => ?_) (hp _ contDiff_const)
    rw [deriv_const']
    ring
  · let w := fun t : ℝ => 1 - t ^ 2
    have hw : ContDiff ℝ ∞ w := contDiff_const.sub (contDiff_id.pow 2)
    have dw (t : ℝ) : deriv w t = -(2 * t) := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2)
      rw [show deriv w t = _ from h.deriv]
      norm_num
    rw [← integral_const_mul]
    refine target_add_zero (-(1 / 5)) (continuous_const.mul (cs.mul cl))
      (cp w hw) (fun ξ => ?_) (hp w hw)
    rw [dw]
    unfold w
    ring

end HarmonicMap
