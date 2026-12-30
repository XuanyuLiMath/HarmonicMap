module

public import HarmonicMap.SixSphere.SelfAxesDual
import HarmonicMap.SixSphere.SelfAxesCoordinate
import HarmonicMap.SixSphere.SelfAngularMatrix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The second angular coordinate of the contraction

III.2C.1, `main.tex` lines 11249–11275. The same cubic coordinate Y
represents every cubic test and combines with the symmetric first mode
S to give the quadratic coordinate (S + √3 Y) / 2 in (2C.1).
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Dual formulas for the lowering cubic and the degree-two contraction,
with a common symmetric trace-free matrix Y. -/
theorem self_mode_second_coordinate {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η) :
    let M := Matrix.of (fun i j : Fin 6 => 6 * ∫ η, b η i * (η : 𝔽) j ∂σ)
    let t := M.trace / 6
    let K := M - t • (1 : 𝕄)
    let S := (2 * Real.sqrt 6)⁻¹ • (K + Kᵀ)
    ∃ Y : 𝕄, Yᵀ = Y ∧ Y.trace = 0 ∧
      ‖Y‖ ^ 2 ≤ (∫ η : 𝕋, ‖b η‖ ^ 2 ∂σ) ∧
      (∀ T : 𝕄, Tᵀ = T → T.trace = 0 →
        let L := Matrix.toEuclideanLin T
        let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
          ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
        (∫ η : 𝕋, ⟪b η, H η⟫ ∂σ) = ∑ i, ∑ j, T i j * Y i j) ∧
      (let W := (2 : ℝ)⁻¹ • (S + Real.sqrt 3 • Y)
       Wᵀ = W ∧ W.trace = 0 ∧
         ∀ T : 𝕄, Tᵀ = T → T.trace = 0 →
           (∫ η : 𝕋, (Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫) *
             ⟪(η : 𝔽), b η⟫ ∂σ) = ∑ i, ∑ j, T i j * W i j) := by
  intro M t K S
  obtain ⟨Y, hs, ht, hp, hn⟩ := self_axes_dual hb
  have hS : Sᵀ = S := (self_angular_matrix M).1
  have h₀ : S.trace = 0 := (self_angular_matrix M).2.1
  refine ⟨Y, hs, ht, hn, hp, ?_⟩
  intro W
  refine ⟨?_, ?_, fun T hT htr => ?_⟩
  · unfold W
    rw [transpose_smul, transpose_add, hS, transpose_smul, hs]
  · unfold W
    rw [trace_smul, trace_add, h₀, trace_smul, ht, smul_zero, add_zero, smul_zero]
  · have he := (self_axes_coordinate hb T hT htr).2.2
    have hy := hp T hT htr
    dsimp only at he hy
    rw [hy] at he
    apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    refine he.trans ?_
    change (∑ i, ∑ j, T i j * S i j) + Real.sqrt 3 * (∑ i, ∑ j, T i j * Y i j) = _
    simp only [W, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end HarmonicMap
