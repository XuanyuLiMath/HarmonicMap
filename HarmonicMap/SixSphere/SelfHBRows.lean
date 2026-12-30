module

public import HarmonicMap.Defs.SelfHBForm
public import HarmonicMap.SixSphere.SelfHBInput
public import HarmonicMap.SixSphere.SelfHBRotation
public import HarmonicMap.SixSphere.SelfHTModeRotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Combining all the degree-two deductions

III.5D.1 of `main.tex`. The kinetic expenditure on the even
lowering mode is part of (SC3). For the odd mode, (2D.1)
contributes the function term alongside the adjusted derivative.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))
local notation "𝓑" => (Fin 6 → 𝓛)

private theorem hb_rows_even {Y M U D s P Z A C W R b : ℝ}
    (hy : 0 ≤ Y) (hm : Y ≤ M) (hu : 0 ≤ U) (hb : 6.3536 ≤ b)
    (hp : P ≤ A - 0.42 - (26 + 5.28 * s)) (hz : Z ≤ C - 0.42)
    (hr : A * Y + C * (M - Y) + W ≤ R) :
    P * Y + Z * (M - Y) + W + (6.3536 + 1.14 * s) * U - 5.5 * D +
      0.42 * M + ((26 + 5.28 * s) * Y + 5.5 * D) ≤ R + (b + 1.14 * s) * U := by
  linarith only [hr, mul_le_mul_of_nonneg_right hp hy,
    mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hm), mul_le_mul_of_nonneg_right hb hu]

private theorem hb_rows_odd {Y M U s P Z A C W R b : ℝ}
    (hy : 0 ≤ Y) (hm : Y ≤ M) (hu : 0 ≤ U) (hb : 6.3536 ≤ b)
    (hp : P + 32.37 + 24.07 * s ≤ A - 10.81 * (1 - s) - 15 + (31.76 + 7.98 * s))
    (hz : Z + 21.37 + 18.79 * s ≤ C - 10.81 * (1 - s) + (31.76 + 7.98 * s))
    (hr : A * Y + C * (M - Y) + W ≤ R) :
    (P + (32.37 + 24.07 * s)) * Y + (Z + (21.37 + 18.79 * s)) * (M - Y) + W +
      (6.3536 + 1.14 * s) * U + 10.81 * (1 - s) * M + 15 * Y ≤
      R + (b + 1.14 * s) * U + (5 * b + 7 * 1.14 * s) * M := by
  have hb' : 31.76 ≤ 5 * b := by linarith only [hb]
  linarith only [hr, mul_le_mul_of_nonneg_right hp hy,
    mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hm), mul_le_mul_of_nonneg_right hb hu,
    mul_le_mul_of_nonneg_right hb' (hy.trans hm)]

/-- The two radial parities of (HB) with their respective charges from (4G.1)
and the low-mode deductions in (SC3) and (WH9). -/
theorem self_hb_rows (p : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {F : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ) (T : 𝓑) :
    let b := fun k => harmonicProj 5 2 fun η => F η k
    let c := fun k => harmonicProj 5 2 fun η => currentOperator F η k
    let d := fun k => harmonicProj 5 4 fun η => F η k
    let C := ∑ k, ⟪c k, b k⟫
    let L := (selfModeV 4)⁻¹ • ∑ k, degreeStep 5 3 k (d k)
    let Y := ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (b k)‖ ^ 2
    let D := ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (T k)‖ ^ 2
    let M := ∑ k, ‖b k‖ ^ 2
    let s := r ^ 2
    let W := selfWRBc + 1.14 * s
    let V := selfHBAngular p r C b L + W * (∑ k, ‖T k‖ ^ 2)
    selfHBForm false p r b T + 0.42 * M + ((26 + 5.28 * s) * Y + 5.5 * D) ≤ V ∧
    selfHBForm true p r b T + 10.81 * (1 - s) * M + 15 * Y ≤
      V + (5 * selfWRBc + 7 * 1.14 * s) * M := by
  intro b c d C L Y D M s W V
  let P := (selfModeU 2)⁻¹ • ∑ k, degreeStep 5 3 k (b k)
  obtain ⟨hm, hc⟩ := self_ht_mode_rotation 1 hf
  have hp : ‖P‖ ^ 2 + Y ≤ M := hm
  have hc' : C = M + 5 * Y - 3 * ‖P‖ ^ 2 := by
    simp only [Nat.cast_one, show (1 : ℝ) + 4 = 5 by norm_num,
      show (1 : ℝ) + 2 = 3 by norm_num] at hc
    exact hc
  have hrot := self_hb_rotation P L hr hr' hp hc' p
  have hy : 0 ≤ Y := sq_nonneg _
  have hM : Y ≤ M := (le_add_of_nonneg_left (sq_nonneg _)).trans hp
  have hu : 0 ≤ ∑ k, ‖T k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 6.3536 ≤ selfWRBc := by norm_num [selfWRBc]
  obtain ⟨-, h₁, h₂, h₃, h₄⟩ := self_hb_input hr hr' p
  constructor
  · simp only [selfHBForm, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact hb_rows_even (D := D) hy hM hu hb h₁ h₂ hrot
  · simp only [selfHBForm, ↓reduceIte, sub_zero]
    exact hb_rows_odd hy hM hu hb h₃ h₄ hrot

end HarmonicMap
