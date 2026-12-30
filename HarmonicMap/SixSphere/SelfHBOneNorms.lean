module

public import HarmonicMap.SixSphere.SelfWGLinear
public import HarmonicMap.SixSphere.SelfWHSixLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two normalizations in (WH9)

III.4F.3 of `main.tex`. The mean and the degree-two lowering vector
use the same linear lift with opposite shifts.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))

private theorem hb_one_scale (u : 𝔽) :
    let X := harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), u⟫ : ℝ))
    ‖Real.sqrt 6 • X‖ = ‖u‖ ∧
      ‖(Real.sqrt 6 / Real.sqrt 5) • X‖ = ‖(Real.sqrt 5)⁻¹ • u‖ := by
  intro X
  have hx : ‖X‖ = ‖u‖ / Real.sqrt 6 := (self_wh_six_lift u).2.2
  have h₆ : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h₅ : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  simp only [norm_smul, hx, Real.norm_eq_abs, abs_of_pos h₆, abs_of_pos (div_pos h₆ h₅),
    abs_of_pos (inv_pos.mpr h₅)]
  constructor <;> field_simp

private theorem hb_one_vector (m b a d g h : 𝔽) (t : ℝ) :
    let v := m + (0.2 : ℝ) • b
    let P := m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let F := WithLp.toLp 2 (fun i : Fin 6 => (a i + d i) / 2)
    let W := WithLp.toLp 2 (fun i : Fin 6 => (a i - d i) / 2)
    let C := (1 / 2 : ℝ) • (g + h)
    P = (1 : ℝ) • v + (2.625 * t ^ 2 - 0.575) • b ∧
      F = (2 : ℝ)⁻¹ • a + (2 : ℝ)⁻¹ • d ∧
      W = (2 : ℝ)⁻¹ • a + (-(2 : ℝ)⁻¹) • d ∧
      (6 : ℝ) • C - F + P = (1 : ℝ) • ((2 : ℝ)⁻¹ • ((6 : ℝ) • g - a) +
        (2 : ℝ)⁻¹ • ((6 : ℝ) • h - d)) + (1 : ℝ) • P := by
  intro v P F W C
  have hf : F = (2 : ℝ)⁻¹ • a + (2 : ℝ)⁻¹ • d := by
    ext i
    simp only [F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hw : W = (2 : ℝ)⁻¹ • a + (-(2 : ℝ)⁻¹) • d := by
    ext i
    simp only [W, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, hf, hw, ?_⟩
  · unfold P v
    module
  · unfold C
    rw [hf]
    module

private theorem hb_one_maps (X : 𝔽 → 𝓛)
    (hx : ∀ x y : 𝔽, ∀ p q : ℝ, X (p • x + q • y) = p • X x + q • X y)
    (m b a d g h : 𝔽) (t : ℝ) :
    let v := m + (0.2 : ℝ) • b
    let Q := X v + (2.625 * t ^ 2 - 0.575) • X b
    let P := m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let F := WithLp.toLp 2 (fun i : Fin 6 => (a i + d i) / 2)
    let W := WithLp.toLp 2 (fun i : Fin 6 => (a i - d i) / 2)
    let C := (1 / 2 : ℝ) • (g + h)
    let Y := (Real.sqrt 5)⁻¹ • ((6 : ℝ) • C - F)
    let U := Y + (1 / Real.sqrt 5) • P
    let J := X ((6 : ℝ) • g - a)
    let K := X ((6 : ℝ) • h - d)
    let R := (6 : ℝ) • C - F + P
    X (F - P) = (2 : ℝ)⁻¹ • (X a + X d) - Q ∧
      X W = (2 : ℝ)⁻¹ • (X a - X d) ∧
      X R = (2 : ℝ)⁻¹ • (J + K) + Q ∧ U = (Real.sqrt 5)⁻¹ • R := by
  intro v Q P F W C Y U J K R
  obtain ⟨hP, hf, hw, hh⟩ := hb_one_vector m b a d g h t
  change P = _ at hP
  have hq : X P = Q := by rw [hP, hx, one_smul]
  change F = _ at hf
  change W = _ at hw
  have hp : X (F - P) = (2 : ℝ)⁻¹ • (X a + X d) - Q := by
    rw [show F - P = (1 : ℝ) • F + (-1 : ℝ) • P by module, hx, hf, hx, hq]
    rw [one_smul, neg_one_smul, smul_add _ (X a) (X d), sub_eq_add_neg]
  have ho : X W = (2 : ℝ)⁻¹ • (X a - X d) := by
    rw [hw, hx, neg_smul, smul_sub, sub_eq_add_neg]
  have hu : U = (Real.sqrt 5)⁻¹ • R := by unfold U Y R; rw [one_div, ← smul_add]
  have hr : X R = (2 : ℝ)⁻¹ • (J + K) + Q := by
    change R = _ at hh
    rw [hh, hx, hx, hq, one_smul, one_smul]
    exact congrArg (· + Q) (smul_add (2 : ℝ)⁻¹ J K).symm
  exact ⟨hp, ho, hr, hu⟩

/-- The three norm identities for the even shift and the odd mean in (WH9). -/
theorem self_hb_one_norms (m b a d g h : 𝔽) (t : ℝ) :
    let X := fun p : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), p⟫ : ℝ))
    let v := m + (0.2 : ℝ) • b
    let Q := X v + (2.625 * t ^ 2 - 0.575) • X b
    let P := m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let F := WithLp.toLp 2 (fun i : Fin 6 => (a i + d i) / 2)
    let W := WithLp.toLp 2 (fun i : Fin 6 => (a i - d i) / 2)
    let C := (1 / 2 : ℝ) • (g + h)
    let Y := (Real.sqrt 5)⁻¹ • ((6 : ℝ) • C - F)
    let U := Y + (1 / Real.sqrt 5) • P
    let J := X ((6 : ℝ) • g - a)
    let K := X ((6 : ℝ) • h - d)
    ‖Real.sqrt 6 • ((2 : ℝ)⁻¹ • (X a + X d) - Q)‖ = ‖F - P‖ ∧
      ‖Real.sqrt 6 • ((2 : ℝ)⁻¹ • (X a - X d))‖ = ‖W‖ ∧
      ‖(Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (J + K) + Q)‖ = ‖U‖ := by
  intro X v Q P F W C Y U J K
  have hx (x y : 𝔽) (p q : ℝ) :
      X (p • x + q • y) = p • X x + q • X y := self_wg_linear_add x y p q
  let R := (6 : ℝ) • C - F + P
  have he : X (F - P) = (2 : ℝ)⁻¹ • (X a + X d) - Q ∧
      X W = (2 : ℝ)⁻¹ • (X a - X d) ∧
      X R = (2 : ℝ)⁻¹ • (J + K) + Q ∧ U = (Real.sqrt 5)⁻¹ • R :=
    hb_one_maps X hx m b a d g h t
  exact ⟨(congrArg (fun z : 𝓛 => ‖Real.sqrt 6 • z‖) he.1.symm).trans (hb_one_scale (F - P)).1,
    (congrArg (fun z : 𝓛 => ‖Real.sqrt 6 • z‖) he.2.1.symm).trans (hb_one_scale W).1,
    (congrArg (fun z : 𝓛 => ‖(Real.sqrt 6 / Real.sqrt 5) • z‖) he.2.2.1.symm).trans
      ((hb_one_scale R).2.trans (congrArg norm he.2.2.2.symm))⟩

end HarmonicMap
