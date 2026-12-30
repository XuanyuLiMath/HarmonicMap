module

public import HarmonicMap.Defs.SelfFO
public import HarmonicMap.SixSphere.SelfZonalMass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The descending pivots for the odd average

III.5D.4 of `main.tex`. Complete each adjacent square keeping track of
the lower bound which passes to the preceding odd degree.
-/

public section

namespace HarmonicMap

private theorem step (a b A D G u v : ℝ) (hp : 0 < A * a ^ 2 + D)
    (hg : G * (A * a ^ 2 + D) ≤ A * b ^ 2 * D) :
    G * v ^ 2 ≤ A * (a * u - b * v) ^ 2 + D * u ^ 2 := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [sq_nonneg ((A * a ^ 2 + D) * u - A * a * b * v),
    mul_le_mul_of_nonneg_right hg (sq_nonneg v)]

private theorem row (x g q : ℝ) (F : ℕ → ℝ) (j : ℕ) (G H : ℝ)
    (h : let A := selfFOA x j
         let D := selfFOC x g q j + H
         0 < A * selfZonalA j ^ 2 + D ∧
           G * (A * selfZonalA j ^ 2 + D) ≤ A * selfZonalD j ^ 2 * D) :
    G * F (j - 2) ^ 2 ≤ selfFORow x g q F j + H * F j ^ 2 := by
  refine (step (selfZonalA j) (selfZonalD j) (selfFOA x j) (selfFOC x g q j + H)
    G (F j) (F (j - 2)) h.1 h.2).trans_eq ?_
  unfold selfFORow selfZonalH
  ring

/-- Certificate with the four printed lower bounds on the pivots, in descending order. -/
theorem self_fo_certificate (x g q : ℝ) (F : ℕ → ℝ) (hf : F 1 = 0) (U V W T : ℝ)
    (h : let test := fun (j : ℕ) (G H : ℝ) =>
           let A := selfFOA x j
           let D := selfFOC x g q j + H
           0 < A * selfZonalA j ^ 2 + D ∧
             G * (A * selfZonalA j ^ 2 + D) ≤ A * selfZonalD j ^ 2 * D
         test 11 U 0 ∧ test 9 V U ∧ test 7 W V ∧ test 5 T W ∧
           0 ≤ selfFOA x 3 * selfZonalA 3 ^ 2 + selfFOC x g q 3 + T) :
    0 ≤ selfFOForm x g q F := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have h₀ : 0 ≤ selfFORow x g q F 3 + T * F 3 ^ 2 := by
    have hv := mul_nonneg h₅ (sq_nonneg (F 3))
    unfold selfFORow selfZonalH
    rw [show 3 - 2 = (1 : ℕ) by rfl, hf]
    linarith only [hv]
  have r₁ := row x g q F 11 U 0 h₁
  have r₂ := row x g q F 9 V U h₂
  have r₃ := row x g q F 7 W V h₃
  have r₄ := row x g q F 5 T W h₄
  norm_num only [Nat.reduceSub] at r₁ r₂ r₃ r₄
  unfold selfFOForm
  linarith only [h₀, r₁, r₂, r₃, r₄]

end HarmonicMap
