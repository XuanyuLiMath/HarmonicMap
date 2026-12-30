module

public import HarmonicMap.Defs.SixSphere
import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.SelfG8Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The strong diagonal interval in (JC)

In `main.tex` lines 11064–11083 each of the first six entries is
estimated about their mean using the six-coordinate moment bound.
-/

open Finset

public section

namespace HarmonicMap

/-- The interval for each strong diagonal depends only on the residual variance. -/
theorem self_jc_interval {x : Fin 7 → ℝ} (hx : ∑ i, x i = 7)
    (hl : 0 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) ≤ 0.10) (i : Fin 6) :
    let d := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    1.15 - 2.416 * Real.sqrt d ≤ x i.castSucc ∧
      x i.castSucc ≤ 7 / 6 + 2.416 * Real.sqrt d := by
  intro d
  let y := (7 - x (Fin.last 6)) / 6
  let r := fun j : Fin 6 => x j.castSucc - y
  have hr : ∑ j, r j = 0 := by
    rw [Fin.sum_univ_castSucc] at hx
    simp only [r, y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [hx]
  have hr' : ∑ j, r j ^ 2 = 7 * d := (self_ea_split hx (hl'.trans (by norm_num))).1
  have h := (self_g_eight_moments hr hr').2.2 i
  have hd : 0 ≤ d := by linarith only [h, sq_nonneg (r i)]
  have hi : |r i| ≤ 2.416 * Real.sqrt d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt hd]
    linarith only [h, hd]
  obtain ⟨h₁, h₂⟩ := abs_le.mp hi
  unfold r y at h₁ h₂
  constructor <;> linarith only [h₁, h₂, hl, hl']

end HarmonicMap
