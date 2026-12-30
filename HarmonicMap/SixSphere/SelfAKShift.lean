module

public import HarmonicMap.Defs.Sphere
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Completing the cubic squares

III.5A.1, (5A.2) of `main.tex`. At each height the cubic term
splits into a nonnegative square and the inverse-weight cost.
On the odd part the two angular components have different weights.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Stated once for its uses here and in `SelfAKLowerSplit`. -/
theorem self_ak_shift_inner {C B : 𝕋 → 𝔽} (hc : MemLp C 2 σ) (hb : MemLp B 2 σ) :
    Integrable (fun η => ⟪C η, B η⟫) σ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hc.toLp C) (hb.toLp B)).congr ?_
  filter_upwards [hc.coeFn_toLp, hb.coeFn_toLp] with η h₁ h₂
  exact congrArg₂ (inner ℝ) h₁ h₂

private theorem ak_shift_point (b c : 𝔽) (d : ℝ) (hd : 0 < d) :
    d * ‖b + d⁻¹ • c‖ ^ 2 = d * ‖b‖ ^ 2 + 2 * ⟪c, b⟫ + ‖c‖ ^ 2 / d := by
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm b c,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

/-- Retain the shifted square and subtract the exact cost for a positive weight. -/
theorem self_ak_shift (B C : 𝕋 → 𝔽) (hB : MemLp B 2 σ) (hC : MemLp C 2 σ)
    (d : ℝ) (hd : 0 < d) :
    let E := fun η => d * ‖B η‖ ^ 2 + 2 * ⟪C η, B η⟫
    let S := fun η => d * ‖B η + d⁻¹ • C η‖ ^ 2
    Integrable E σ ∧ Integrable S σ ∧ 0 ≤ (∫ η, S η ∂σ) ∧
      (∫ η, E η ∂σ) = (∫ η, S η ∂σ) - (∫ η, ‖C η‖ ^ 2 ∂σ) / d := by
  intro E S
  have iE : Integrable E σ :=
    (hB.norm.integrable_sq.const_mul d).add ((self_ak_shift_inner hC hB).const_mul 2)
  have iC := hC.norm.integrable_sq.div_const d
  have he : S = fun η => E η + ‖C η‖ ^ 2 / d :=
    funext fun η => ak_shift_point (B η) (C η) d hd
  refine ⟨iE, ?_, integral_nonneg (fun _ => mul_nonneg hd.le (sq_nonneg _)), ?_⟩
  · rw [he]
    exact iE.add iC
  · rw [he, integral_add iE iC, integral_div, add_sub_cancel_right]

/-- The two shifted squares for the orthogonal odd cubic components in (5A.2). -/
theorem self_ak_shift_split (B₁ B₂ C₁ C₂ : 𝕋 → 𝔽)
    (hB₁ : MemLp B₁ 2 σ) (hB₂ : MemLp B₂ 2 σ) (hC₁ : MemLp C₁ 2 σ) (hC₂ : MemLp C₂ 2 σ)
    (h₁₂ : (∫ η, ⟪C₁ η, B₂ η⟫ ∂σ) = 0) (h₂₁ : (∫ η, ⟪C₂ η, B₁ η⟫ ∂σ) = 0) :
    let E := fun η => 150 * ‖B₁ η‖ ^ 2 + 100 * ‖B₂ η‖ ^ 2 +
      2 * ⟪C₁ η + C₂ η, B₁ η + B₂ η⟫
    let S₁ := fun η => 150 * ‖B₁ η + (150 : ℝ)⁻¹ • C₁ η‖ ^ 2
    let S₂ := fun η => 100 * ‖B₂ η + (100 : ℝ)⁻¹ • C₂ η‖ ^ 2
    Integrable E σ ∧ Integrable S₁ σ ∧ Integrable S₂ σ ∧
      0 ≤ (∫ η, S₁ η ∂σ) ∧ 0 ≤ (∫ η, S₂ η ∂σ) ∧
      (∫ η, E η ∂σ) = (∫ η, S₁ η ∂σ) + (∫ η, S₂ η ∂σ) -
        ((∫ η, ‖C₁ η‖ ^ 2 ∂σ) / 150 + (∫ η, ‖C₂ η‖ ^ 2 ∂σ) / 100) := by
  intro E S₁ S₂
  obtain ⟨i₁, is₁, hs₁, he₁⟩ := self_ak_shift B₁ C₁ hB₁ hC₁ 150 (by norm_num)
  obtain ⟨i₂, is₂, hs₂, he₂⟩ := self_ak_shift B₂ C₂ hB₂ hC₂ 100 (by norm_num)
  let E₁ := fun η => 150 * ‖B₁ η‖ ^ 2 + 2 * ⟪C₁ η, B₁ η⟫
  let E₂ := fun η => 100 * ‖B₂ η‖ ^ 2 + 2 * ⟪C₂ η, B₂ η⟫
  let D := fun η => ⟪C₁ η, B₂ η⟫ + ⟪C₂ η, B₁ η⟫
  have iD : Integrable D σ := (self_ak_shift_inner hC₁ hB₂).add (self_ak_shift_inner hC₂ hB₁)
  have hD : (∫ η, D η ∂σ) = 0 := by
    unfold D
    rw [integral_add (self_ak_shift_inner hC₁ hB₂) (self_ak_shift_inner hC₂ hB₁), h₁₂, h₂₁,
      add_zero]
  have he : E = fun η => E₁ η + E₂ η + 2 * D η := by
    funext η
    unfold E E₁ E₂ D
    rw [inner_add_left, inner_add_right, inner_add_right]
    ring
  have iE : Integrable (fun η => E₁ η + E₂ η) σ := i₁.add i₂
  rw [he]
  refine ⟨iE.add (iD.const_mul _), is₁, is₂, hs₁, hs₂, ?_⟩
  rw [integral_add iE (iD.const_mul _), integral_const_mul, hD]
  unfold E₁ E₂ S₁ S₂
  rw [integral_add i₁ i₂, he₁, he₂]
  ring

end HarmonicMap
