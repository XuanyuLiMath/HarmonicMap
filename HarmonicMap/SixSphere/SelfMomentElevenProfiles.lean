module

public import HarmonicMap.SixSphere.SelfMomentNineSum

/-!
# Pairing the strong cubic profiles

III.3E.6, `main.tex` lines 13469–13486. Orthonormality identifies
the mass of the six profile combinations with the squared Frobenius
norm of G. A zero last row puts this field in the full target frame.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The profile pairing in the cubic term of (M.11) is controlled by the Frobenius norm. -/
theorem self_moment_eleven_profiles (G : Fin 6 → Fin 6 → ℝ) (U : Fin 6 → 𝓛)
    (W : Fin 7 → 𝓛) (ho : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0) :
    |∑ r : Fin 6, ∑ i, G r i * ⟪U i, W r.castSucc⟫| ≤
      Real.sqrt (∑ r, ∑ i, G r i ^ 2) * Real.sqrt (selfOddMass W) := by
  let A := fun r => ∑ i, G r i • U i
  have ha (r) : ‖A r‖ ^ 2 = ∑ i, G r i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [A, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, ho, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, sq]
  let P : Fin 7 → 𝓛 := Fin.lastCases 0 A
  have hp : selfOddMass P = ∑ r, ∑ i, G r i ^ 2 := by
    rw [selfOddMass, Fin.sum_univ_castSucc (n := 6)]
    simp only [P, Fin.lastCases_castSucc, Fin.lastCases_last, ha, norm_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero]
  have h := self_moment_nine_inner P W
  rw [hp, Fin.sum_univ_castSucc (n := 6)] at h
  simpa only [P, Fin.lastCases_castSucc, Fin.lastCases_last, inner_zero_left, add_zero,
    A, sum_inner, real_inner_smul_left] using h

end HarmonicMap
