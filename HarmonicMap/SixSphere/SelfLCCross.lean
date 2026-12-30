module

public import HarmonicMap.SixSphere.SelfLCFixed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The mean–quadratic interaction in (6A.1)

III.6A.1 and III.6A.5 of `main.tex`. With the actual multiplier 54S₀, the last
term is the first contraction of the normalized linear field with
direction 216rF. This holds for both parts of the mean.
-/

open MeasureTheory Metric Set Matrix Finset
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lc_axis (a : 𝔽) (B : 𝔽 → 𝔽) :
    let y := fun k => harmonicProj 5 2 (fun η : 𝕋 => B η k)
    ⇑(selfModeAxis a y) =ᵐ[σ] fun η => ⟪a, degreePart 5 2 B η⟫ := by
  intro y
  let g := fun k => a k • y k
  filter_upwards [Lp.coeFn_fun_finsetSum univ g,
    ae_all_iff.mpr (fun k => Lp.coeFn_smul (a k) (y k))] with η hs he
  change (∑ k, g k) η = _
  rw [hs, PiLp.inner_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [show g k = a k • y k from rfl, he, Pi.smul_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial, mul_comm]
  rfl

/-- Identify the signed interaction for any mean vector. -/
theorem self_lc_cross (S : 𝕄) (r : ℝ) (a : 𝔽) (B : 𝔽 → 𝔽) :
    let y := fun k => harmonicProj 5 2 (fun η : 𝕋 => B η k)
    2 * r * (∫ η : 𝕋, selfAKTheta ((54 : ℝ) • S) η * ⟪a, degreePart 5 2 B η⟫ ∂σ) =
      216 * r * ⟪selfModeContract (selfLBField S), selfModeAxis a y⟫ := by
  intro y
  have h : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [inner_eq_integral_of_aeeq _ (selfModeAxis a y) (self_lb_field_normal S) (lc_axis a B),
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with η
  rw [selfAKTheta, h, map_smul, LinearMap.smul_apply, real_inner_smul_right]
  ring

/-- Isolate the high part of the mean without estimating its sign. -/
theorem self_lc_cross_sub (S : 𝕄) (r : ℝ) (a p : 𝔽) (B : 𝔽 → 𝔽) :
    let y := fun k => harmonicProj 5 2 (fun η : 𝕋 => B η k)
    2 * r * (∫ η : 𝕋, selfAKTheta ((54 : ℝ) • S) η * ⟪a, degreePart 5 2 B η⟫ ∂σ) =
      216 * r * ⟪selfModeContract (selfLBField S), selfModeAxis p y⟫ +
        216 * r * ⟪selfModeContract (selfLBField S), selfModeAxis (a - p) y⟫ := by
  intro y
  have h : selfModeAxis (a - p) y = selfModeAxis a y - selfModeAxis p y := by
    simp only [selfModeAxis, PiLp.sub_apply, sub_smul, sum_sub_distrib]
  rw [self_lc_cross S r a B, h, inner_sub_right]
  ring

end HarmonicMap
