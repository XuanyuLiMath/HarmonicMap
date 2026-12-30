module

public import HarmonicMap.Defs.SelfLI
public import HarmonicMap.SixSphere.SelfLIPoly
public import HarmonicMap.SixSphere.SelfLIRadius
public import HarmonicMap.SixSphere.SelfLICauchy
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# One radial coefficient in (EV4)

III.6B.1 and III.6C.2 of `main.tex`. The test vector is constant. Subtract
the affine approximations before applying Cauchy to the three
remaining moments of the high mean.
-/

open MeasureTheory Metric Set Matrix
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

private theorem li_combine {x y z M : ℝ} (C D E : ℝ)
    (hx : |x| ≤ 0.036 * M) (hy : |y| ≤ 0.11 * M) (hz : |z| ≤ 0.020 * M) :
    |C * x + D * y + E * z| ≤ (0.036 * |C| + 0.11 * |D| + 0.020 * |E|) * M := by
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_mul]
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg C))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg D))) (mul_le_mul_of_nonneg_left hz (abs_nonneg E))) ?_
  exact le_of_eq (by ring)

/-- The scalar projection and Cauchy bound for any of the four columns in (EV4). -/
theorem self_li_weight (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → 𝔽}
    (hf : ContinuousOn F (Icc (-1) 1)) (b : 𝔽) (A B C D E : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := fun t => selfLIWeight A B C D E t * ⟪b, F t⟫
    (∫ t, ⟪b, F t⟫ ∂ν) = 0 → (∫ t, (t ^ 2 - 1 / 7) * ⟪b, F t⟫ ∂ν) = 0 →
      Integrable H ν ∧ |∫ t, H t ∂ν| ≤ (0.036 * |C| + 0.11 * |D| + 0.020 * |E|) *
        (‖b‖ * Real.sqrt (∫ t, ‖F t‖ ^ 2 ∂ν)) := by
  intro ν H h₀ h₂
  let g := fun t => ⟪b, F t⟫
  let q := fun t : ℝ => t ^ 2 - 1 / 7
  let X := fun t : ℝ => (t ^ 2) ^ 2 - ((-1 / 33) + 6 / 11 * t ^ 2)
  let Y := fun t : ℝ => (t ^ 2) ^ 3
  let Z := fun t : ℝ => Real.sqrt (1 - t ^ 2) * (1 + 0.1 * t ^ 2) - (1.009 - 0.54 * t ^ 2)
  let U := A - C / 33 + 1.009 * E + (B + 6 / 11 * C - 0.54 * E) / 7
  let V := B + 6 / 11 * C - 0.54 * E
  have cg : ContinuousOn g (Icc (-1) 1) := continuousOn_const.inner hf
  have cx : ContinuousOn X (Icc (-1) 1) := by unfold X; fun_prop
  have cy : ContinuousOn Y (Icc (-1) 1) := by unfold Y; fun_prop
  have cz : ContinuousOn Z (Icc (-1) 1) := by unfold Z; fun_prop
  have ig : Integrable g ν := self_pair_integrable a ha cg
  have iq : Integrable (fun t => q t * g t) ν := self_pair_integrable a ha (by unfold q; fun_prop)
  have ix : Integrable (fun t => X t * g t) ν := self_pair_integrable a ha (cx.mul cg)
  have iy : Integrable (fun t => Y t * g t) ν := self_pair_integrable a ha (cy.mul cg)
  have iz : Integrable (fun t => Z t * g t) ν := self_pair_integrable a ha (cz.mul cg)
  have ip : Integrable (fun t => U * g t + V * (q t * g t)) ν :=
    (ig.const_mul U).add (iq.const_mul V)
  have ir : Integrable (fun t => C * (X t * g t) + D * (Y t * g t)) ν :=
    (ix.const_mul C).add (iy.const_mul D)
  have iz' : Integrable (fun t => C * (X t * g t) + D * (Y t * g t) + E * (Z t * g t)) ν :=
    ir.add (iz.const_mul E)
  have h (t : ℝ) : H t = (U * g t + V * (q t * g t)) +
      (C * (X t * g t) + D * (Y t * g t) + E * (Z t * g t)) := by
    unfold H selfLIWeight U V q X Y Z g
    ring
  refine ⟨self_pair_integrable a ha (by unfold H selfLIWeight; fun_prop), ?_⟩
  simp_rw [h]
  rw [integral_add ip iz',
    integral_add (ig.const_mul _) (iq.const_mul _), integral_add ir (iz.const_mul _),
    integral_add (ix.const_mul _) (iy.const_mul _)]
  simp only [integral_const_mul, g, q, h₀, h₂, mul_zero, zero_add]
  obtain ⟨hx, hy⟩ := self_li_poly a ha
  refine li_combine C D E ?_ ?_ ?_
  · rw [← mul_assoc]
    exact self_li_cauchy a ha hf cx b (by norm_num) hx
  · rw [← mul_assoc]
    exact self_li_cauchy a ha hf cy b (by norm_num) hy
  · rw [← mul_assoc]
    exact self_li_cauchy a ha hf cz b (by norm_num) (self_li_radius a ha)

end HarmonicMap
