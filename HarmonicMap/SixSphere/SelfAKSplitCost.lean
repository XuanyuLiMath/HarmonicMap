module

public import HarmonicMap.SixSphere.SelfAKLowerSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost of the shifted cubic

III.5A.1 of `main.tex`. Subtract the entire unshifted mass at rate 1/100. Only the
increment belongs to the shift at rate 1/150.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The two masses add when their integrated inner product vanishes. -/
theorem self_ak_perp_sq (C D : 𝕋 → 𝔽) (hc : MemLp C 2 σ) (hd : MemLp D 2 σ)
    (he : (∫ η, ⟪C η, D η⟫ ∂σ) = 0) :
    (∫ η, ‖C η + D η‖ ^ 2 ∂σ) = (∫ η, ‖C η‖ ^ 2 ∂σ) + ∫ η, ‖D η‖ ^ 2 ∂σ := by
  have hi := self_ak_inner_integrable hc hd
  have hj : Integrable (fun η => ‖C η‖ ^ 2 + 2 * ⟪C η, D η⟫) σ :=
    hc.norm.integrable_sq.add (hi.const_mul _)
  simp_rw [norm_add_sq_real]
  rw [integral_add hj hd.norm.integrable_sq,
    integral_add hc.norm.integrable_sq (hi.const_mul _), integral_const_mul, he,
    mul_zero, add_zero]

/-- The overestimate of the exact cost is the unshifted lowering mass divided by 300. -/
theorem self_ak_split_cost (L R C : 𝕋 → 𝔽)
    (hl : MemLp L 2 σ) (hr : MemLp R 2 σ) (hc : MemLp C 2 σ)
    (he : (∫ η, ⟪L η, R η⟫ ∂σ) = 0) (he' : (∫ η, ⟪C η, R η⟫ ∂σ) = 0) :
    let I := ∫ η, ‖L η + R η‖ ^ 2 ∂σ
    let G := ∫ η, ‖C η + R η‖ ^ 2 ∂σ
    I / 100 + (G - I) / 150 = (∫ η, ‖C η‖ ^ 2 ∂σ) / 150 +
      (∫ η, ‖R η‖ ^ 2 ∂σ) / 100 + (∫ η, ‖L η‖ ^ 2 ∂σ) / 300 := by
  dsimp only
  rw [self_ak_perp_sq L R hl hr he, self_ak_perp_sq C R hc hr he']
  ring

/-- Square completion with the excess term in the cost recorded as a positive remainder. -/
theorem self_ak_split_square (B₁ B₂ L R C : 𝕋 → 𝔽) (h₁ : MemLp B₁ 2 σ)
    (h₂ : MemLp B₂ 2 σ) (hl : MemLp L 2 σ) (hr : MemLp R 2 σ) (hc : MemLp C 2 σ)
    (he : (∫ η, ⟪L η, R η⟫ ∂σ) = 0) (he' : (∫ η, ⟪C η, R η⟫ ∂σ) = 0)
    (h₁₂ : (∫ η, ⟪C η, B₂ η⟫ ∂σ) = 0) (h₂₁ : (∫ η, ⟪R η, B₁ η⟫ ∂σ) = 0) :
    let I := ∫ η, ‖L η + R η‖ ^ 2 ∂σ
    let G := ∫ η, ‖C η + R η‖ ^ 2 ∂σ
    let E := fun η => 150 * ‖B₁ η‖ ^ 2 + 100 * ‖B₂ η‖ ^ 2 +
      2 * ⟪C η + R η, B₁ η + B₂ η⟫
    let S₁ := fun η => 150 * ‖B₁ η + (150 : ℝ)⁻¹ • C η‖ ^ 2
    let S₂ := fun η => 100 * ‖B₂ η + (100 : ℝ)⁻¹ • R η‖ ^ 2
    Integrable E σ ∧ Integrable S₁ σ ∧ Integrable S₂ σ ∧
      0 ≤ (∫ η, S₁ η ∂σ) ∧ 0 ≤ (∫ η, S₂ η ∂σ) ∧
      (∫ η, E η ∂σ) + (I / 100 + (G - I) / 150) =
        (∫ η, S₁ η ∂σ) + (∫ η, S₂ η ∂σ) + (∫ η, ‖L η‖ ^ 2 ∂σ) / 300 := by
  intro I G E S₁ S₂
  obtain ⟨i, i₁, i₂, l, l', h⟩ := self_ak_shift_split B₁ B₂ C R h₁ h₂ hc hr h₁₂ h₂₁
  have hq := self_ak_split_cost L R C hl hr hc he he'
  refine ⟨i, i₁, i₂, l, l', ?_⟩
  unfold E I G S₁ S₂
  rw [h, hq]
  ring

end HarmonicMap
