module

public import HarmonicMap.Defs.SelfLB
import HarmonicMap.SixSphere.SelfAxesCubic
import HarmonicMap.SixSphere.SelfMultiplierProjection
import HarmonicMap.SixSphere.SelfWHSixLift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Contraction of the lowering cubic

III.6A.5 of `main.tex`, (EC5). The cubic and the first angular
mode are expressed using the same trace-free quadratic.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lb_cubic_value (S : 𝕄) (η : 𝕋) :
    Real.sqrt 3 • selfAKLower S η =
      (4 * Real.sqrt 6 * ⟪(η : 𝔽), toEuclideanLin S η⟫) • (η : 𝔽) -
        Real.sqrt 6 • toEuclideanLin S η := by
  have hr : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [selfAKLower, smul_inv_smul₀ (by norm_num : Real.sqrt 3 ≠ 0),
    mem_sphere_zero_iff_norm.mp η.2, one_pow, mul_one, hr, ← mul_assoc,
    show (2 : ℝ) * 2 = 4 by norm_num]

private theorem lb_cubic_contract (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) :
    ⇑(selfModeContract (selfLBCubic S)) =ᵐ[σ] fun η => ⟪(η : 𝔽), selfAKLower S η⟫ := by
  let C := selfLBCubic S
  have hc : degreePart 5 3 (selfAKLower S) =ᵐ[σ] fun η => selfAKLower S η :=
    self_axes_cubic S hs ht
  have hm (k : Fin 6) : ⇑(sphereMul 5 (EuclideanSpace.single k 1) (C k)) =ᵐ[σ]
      fun η => (η : 𝔽) k * selfAKLower S η k := by
    filter_upwards [coeFn_sphereMul 5 (EuclideanSpace.single k 1) (C k), hc] with η h hη
    have he : C k η = selfAKLower S η k := congrArg (fun v : 𝔽 => v k) hη
    rw [h, he, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  unfold selfModeContract
  filter_upwards [Lp.coeFn_finsetSum univ fun k =>
    sphereMul 5 (EuclideanSpace.single k 1) (C k), ae_all_iff.mpr hm] with η h he
  change (∑ k, sphereMul 5 (EuclideanSpace.single k 1) (C k)) η = _
  rw [h, Finset.sum_apply, PiLp.inner_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [he, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem lb_field_coordinate (S : 𝕄) (k : Fin 6) :
    ⇑(selfLBField S k) =ᵐ[σ] fun η => Real.sqrt 6 * toEuclideanLin S (η : 𝔽) k := by
  let b : 𝔽 := WithLp.toLp 2 (S k)
  have hb (w : 𝔽) : ⟪w, b⟫ = (toEuclideanLin S w k : ℝ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  have he : ⇑(selfLALinear b) =ᵐ[σ] fun η => ⟪(η : 𝔽), b⟫ := (self_wh_six_lift b).2.1
  filter_upwards [Lp.coeFn_smul (Real.sqrt 6) (selfLALinear b), he] with η h hη
  exact h.trans (congrArg (Real.sqrt 6 * ·) (hη.trans (hb η)))

/-- The contraction and the coordinate formula for the degree-three lowering field. -/
theorem self_lb_cubic (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) :
    selfModeContract (selfLBCubic S) = (Real.sqrt 3 * Real.sqrt 6) • selfLAQuadratic S ∧
    ∀ k, Real.sqrt 3 • selfLBCubic S k =
      (4 * Real.sqrt 6) • sphereMul 5 (EuclideanSpace.single k 1) (selfLAQuadratic S) -
        selfLBField S k := by
  have hq : ⇑(selfLAQuadratic S) =ᵐ[σ] fun η => ⟪(η : 𝔽), toEuclideanLin S η⟫ :=
    (self_multiplier_projection S hs ht).1
  constructor
  · apply Lp.ext
    filter_upwards [lb_cubic_contract S hs ht,
      Lp.coeFn_smul (Real.sqrt 3 * Real.sqrt 6) (selfLAQuadratic S), hq] with η hc h hη
    rw [hc, h, Pi.smul_apply, smul_eq_mul, hη]
    apply mul_left_cancel₀ (by norm_num : Real.sqrt 3 ≠ 0)
    rw [← real_inner_smul_right, lb_cubic_value, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp η.2,
      ← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    ring
  · intro k
    let W := sphereMul 5 (EuclideanSpace.single k 1) (selfLAQuadratic S)
    have hc : degreePart 5 3 (selfAKLower S) =ᵐ[σ] fun η => selfAKLower S η :=
      self_axes_cubic S hs ht
    apply Lp.ext
    filter_upwards [hc, Lp.coeFn_smul (Real.sqrt 3) (selfLBCubic S k),
      Lp.coeFn_sub ((4 * Real.sqrt 6) • W) (selfLBField S k),
      Lp.coeFn_smul (4 * Real.sqrt 6) W,
      coeFn_sphereMul 5 (EuclideanSpace.single k 1) (selfLAQuadratic S), hq,
      lb_field_coordinate S k] with η he hl hr hw hm hη hf
    have h : selfLBCubic S k η = selfAKLower S η k := congrArg (fun v : 𝔽 => v k) he
    change W η = _ at hm
    rw [hl, Pi.smul_apply, h, hr, Pi.sub_apply, hw, Pi.smul_apply, hm, hη,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, hf]
    have hv := congrArg (fun v : 𝔽 => v k) (lb_cubic_value S η)
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hv
    simp only [smul_eq_mul, hv]
    ring

end HarmonicMap
