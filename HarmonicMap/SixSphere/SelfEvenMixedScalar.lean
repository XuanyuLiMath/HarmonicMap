module

public import HarmonicMap.SixSphere.SelfEvenFourth
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Scalar fourth projection of an angular-linear quadratic

III.3C.3, `main.tex` lines 12534–12580. The trace term in (3C.2)
vanishes. Pairing the last row with the last column averages the two
squared diagonal weights in the first mixed trace.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_mixed_scalar_sum (T : Fin 7 → Fin 7 → ℝ) (c : Fin 7 → ℝ) (D : ℝ)
    (hs : ∀ i j, T i j = T j i)
    (hm : ∀ i j, (i = Fin.last 6 ↔ j = Fin.last 6) → T i j = 0) :
    let d := c (Fin.last 6)
    2 / 143 * D * (∑ i, ∑ j, T i j ^ 2) +
      (4 / 143 - 2 / 63 + 16 / 847) * (∑ i, c i * T i i) ^ 2 +
      (16 / 143 - 8 / 121) * (∑ i, c i ^ 2 * ∑ j, T i j ^ 2) +
      (8 / 143 - 8 / 121) * (∑ i, ∑ j, c i * c j * T i j ^ 2) =
      ∑ i : Fin 6, (2 / 143 * D + (16 / 143 - 8 / 121) * (c i.castSucc ^ 2 + d ^ 2) / 2 +
        (8 / 143 - 8 / 121) * c i.castSucc * d) * (2 * T i.castSucc (Fin.last 6) ^ 2) := by
  intro d
  have hz (i j : Fin 6) : T i.castSucc j.castSucc = 0 :=
    hm _ _ (by simp only [Fin.castSucc_ne_last])
  have hlast (i : Fin 6) : T (Fin.last 6) i.castSucc = T i.castSucc (Fin.last 6) := hs _ _
  have ht (i) : T i i = 0 := hm _ _ Iff.rfl
  simp only [Fin.sum_univ_castSucc (n := 6), hz, ht, hlast, zero_pow (by decide : 2 ≠ 0),
    mul_zero, sum_const_zero, zero_add, add_zero]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold d
  ring

/-- The exact scalar raising cost per mixed column in (RE9). -/
theorem self_even_mixed_scalar (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2)
    (hm : ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e φ i j = 0) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) c
    let d := c (Fin.last 6)
    let D := ∑ i, c i ^ 2
    ‖(sphericalHarmonic 6 4).starProjection (Q φ)‖ ^ 2 =
      ∑ i : Fin 6, (2 / 143 * D + (16 / 143 - 8 / 121) * (c i.castSucc ^ 2 + d ^ 2) / 2 +
        (8 / 143 - 8 / 121) * c i.castSucc * d) *
        (2 * selfEvenEntry e φ i.castSucc (Fin.last 6) ^ 2) := by
  intro Q d D
  unfold Q
  rw [self_even_fourth e hc hφ, ← self_even_entry_mass e hφ]
  exact even_mixed_scalar_sum (selfEvenEntry e φ) c D (self_even_entry_symm e φ) hm

end HarmonicMap
