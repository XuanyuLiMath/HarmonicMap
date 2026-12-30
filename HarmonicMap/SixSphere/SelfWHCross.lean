module

public import HarmonicMap.SixSphere.SelfWHReflect
public import HarmonicMap.Defs.HarmonicLadder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Opposite parities in the adjacent interactions

III.4E.2 and III.4E.4 of `main.tex`. The multiplier in
(4C.3) is the same at the two reflected heights. The angular
sign changes between successive degrees.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

private theorem wh_cross_inner {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (L : X →L[ℝ] X) (n : ℕ) {a b c d e f g h : X}
    (ha : a = e + f) (hb : b = (-1 : ℝ) ^ n • (e - f))
    (hc : c = g + h) (hd : d = (-1 : ℝ) ^ (n + 1) • (g - h)) :
    (⟪L a, c⟫ + ⟪L b, d⟫) / 2 = ⟪L e, h⟫ + ⟪L f, g⟫ := by
  have hs : (-1 : ℝ) ^ n * (-1) ^ (n + 1) = -1 := by
    rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_succ, pow_mul]
    norm_num
  rw [ha, hb, hc, hd, map_add, map_smul, map_sub, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, hs]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

/-- Reflection cancels exactly the two same-parity pairings. -/
theorem self_wh_cross {f g : 𝔽 → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (J : 𝔽) (n : ℕ) :
    let E := fun i => harmonicProj 5 i (fun η : 𝕋 => (f η + g (-(η : 𝔽))) / 2)
    let O := fun i => harmonicProj 5 i (fun η : 𝕋 => (f η - g (-(η : 𝔽))) / 2)
    let T := fun (w : 𝔽 → ℝ) => ⟪sphereMul 5 J (harmonicProj 5 n (fun η : 𝕋 => w η)),
      harmonicProj 5 (n + 1) (fun η : 𝕋 => w η)⟫
    (T f + T g) / 2 =
      ⟪sphereMul 5 J (E n), O (n + 1)⟫ + ⟪sphereMul 5 J (O n), E (n + 1)⟫ := by
  intro E O T
  obtain ⟨h₁, h₂, -⟩ := self_wh_reflect hf hg n
  obtain ⟨h₃, h₄, -⟩ := self_wh_reflect hf hg (n + 1)
  exact wh_cross_inner (sphereMul 5 J) n h₁ h₂ h₃ h₄

end HarmonicMap
