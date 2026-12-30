module

public import HarmonicMap.Defs.CurrentOperator
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Ring

/-!
# Pairing the cubic projection with a degree-three field

III.5A.1–2 of `main.tex`. Move the projection across the angular
pairing one coordinate at a time, then expand the shifted square.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem ak_lower_coord (F : 𝔽 → 𝔽) (hF : Continuous F) (i : Fin 6) :
    MemLp (fun η : 𝕋 => F η i) 2 σ :=
  memLp_of_continuous_sphere
    ((EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ).continuous.comp (hF.comp continuous_subtype_val))

private theorem ak_lower_point (x y : 𝔽) (a : ℝ) :
    ‖x + a • y‖ ^ 2 = ‖x‖ ^ 2 + 2 * a * ⟪x, y⟫ + a ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- Integrability of the two pairings and the three squares in the cubic expansion. -/
theorem self_ak_lower_integrable (F H : 𝔽 → 𝔽) (hF : Continuous F) (hH : Continuous H)
    (a : ℝ) :
    Integrable (fun η : 𝕋 => ⟪degreePart 5 3 F η, H η⟫) σ ∧
    Integrable (fun η : 𝕋 => ⟪F η, H η⟫) σ ∧
    Integrable (fun η : 𝕋 => ‖degreePart 5 3 F η‖ ^ 2) σ ∧
    Integrable (fun η : 𝕋 => ‖H η‖ ^ 2) σ ∧
    Integrable (fun η : 𝕋 => ‖degreePart 5 3 F η + a • H η‖ ^ 2) σ := by
  let P := fun i : Fin 6 => harmonicProj 5 3 (fun η : 𝕋 => F η i)
  have ip : Integrable (fun η : 𝕋 => ⟪degreePart 5 3 F η, H η⟫) σ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial]
    exact integrable_finsetSum _ fun i _ =>
      (Lp.memLp (P i)).integrable_mul (ak_lower_coord H hH i)
  have iq : Integrable (fun η : 𝕋 => ‖degreePart 5 3 F η‖ ^ 2) σ := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    exact integrable_finsetSum _ fun i _ => (Lp.memLp (P i)).integrable_sq
  have ch : Continuous fun η : 𝕋 => H η := hH.comp continuous_subtype_val
  have ih := integrable_sphere_of_continuous 5 _ (ch.norm.pow 2)
  refine ⟨ip, integrable_sphere_of_continuous 5 _ ((hF.comp continuous_subtype_val).inner ch),
    iq, ih, ?_⟩
  simp_rw [ak_lower_point]
  exact (iq.add (ip.const_mul _)).add (ih.const_mul _)

/-- Pairing against a pure cubic field removes the projection on the other factor. -/
theorem self_ak_lower (F H : 𝔽 → 𝔽) (hF : Continuous F) (hH : Continuous H)
    (hH₃ : degreePart 5 3 H =ᵐ[σ] fun η => H η) :
    (∫ η : 𝕋, ⟪degreePart 5 3 F η, H η⟫ ∂σ) = ∫ η : 𝕋, ⟪F η, H η⟫ ∂σ := by
  let P := fun i : Fin 6 => harmonicProj 5 3 (fun η : 𝕋 => F η i)
  let Q := fun i : Fin 6 => harmonicProj 5 3 (fun η : 𝕋 => H η i)
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial]
  change (∫ η : 𝕋, ∑ i, P i η * H η i ∂σ) = _
  have ip (i) : Integrable (fun η : 𝕋 => P i η * H η i) σ :=
    (Lp.memLp (P i)).integrable_mul (ak_lower_coord H hH i)
  have ih (i) : Integrable (fun η : 𝕋 => F η i * H η i) σ :=
    (ak_lower_coord F hF i).integrable_mul (ak_lower_coord H hH i)
  rw [integral_finsetSum _ fun i _ => ip i, integral_finsetSum _ fun i _ => ih i]
  refine sum_congr rfl fun i _ => ?_
  have hq : ⇑(Q i) =ᵐ[σ] fun η => H η i := by
    filter_upwards [hH₃] with η he
    exact congrArg (fun v : 𝔽 => v i) he
  have hp := ak_lower_coord F hF i
  have hm : Q i ∈ sphericalHarmonic 5 3 := harmonicProj_mem 5 3 _
  rw [← inner_eq_integral_of_aeeq (P i) (Q i) Filter.EventuallyEq.rfl hq,
    ← inner_eq_integral_of_aeeq _ (Q i) hp.coeFn_toLp hq]
  unfold P
  rw [harmonicProj_of_ae_eq hp.coeFn_toLp.symm, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hm]

/-- Expand the square after shifting the degree-three projection by a cubic field. -/
theorem self_ak_lower_square (F H : 𝔽 → 𝔽) (hF : Continuous F) (hH : Continuous H)
    (hH₃ : degreePart 5 3 H =ᵐ[σ] fun η => H η) (a : ℝ) :
    (∫ η : 𝕋, ‖degreePart 5 3 F η + a • H η‖ ^ 2 ∂σ) =
      (∫ η : 𝕋, ‖degreePart 5 3 F η‖ ^ 2 ∂σ) + 2 * a * (∫ η : 𝕋, ⟪F η, H η⟫ ∂σ) +
        a ^ 2 * (∫ η : 𝕋, ‖H η‖ ^ 2 ∂σ) := by
  obtain ⟨ip, -, iq, ih, -⟩ := self_ak_lower_integrable F H hF hH a
  have is : Integrable (fun η : 𝕋 =>
      ‖degreePart 5 3 F η‖ ^ 2 + 2 * a * ⟪degreePart 5 3 F η, H η⟫) σ :=
    iq.add (ip.const_mul _)
  simp_rw [ak_lower_point]
  rw [integral_add is (ih.const_mul _), integral_add iq (ip.const_mul _),
    integral_const_mul, integral_const_mul, self_ak_lower F H hF hH hH₃]

end HarmonicMap
