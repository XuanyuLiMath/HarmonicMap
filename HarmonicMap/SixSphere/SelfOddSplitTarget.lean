module

public import HarmonicMap.Defs.SelfOdd
import HarmonicMap.SixSphere.SelfREPairing

/-!
# Splitting the odd comparison by target coordinates

III.3B, `main.tex` lines 12142–12161. The last target component
decouples because both the last row and the last column of the skew
array vanish.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The mass and both multiplier pairings split across the strong and weak targets. -/
theorem self_odd_split_target (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (w : Fin 7 → ℝ) (δ : Fin 6 → ℝ) (h : ℝ) (V W : Fin 7 → 𝓛) :
    let A := selfStrongTarget
    let B := selfWeakTarget
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) w
    let F := selfREField e (Matrix.diagonal w) (selfREArray δ) h
    selfOddMass V = selfOddMass (A V) + selfOddMass (B V) ∧
    (∑ i, ⟪Q (V i), V i⟫) = (∑ i, ⟪Q (A V i), A V i⟫) + ∑ i, ⟪Q (B V i), B V i⟫ ∧
    (∑ i, ⟪F V i, W i⟫) = (∑ i, ⟪F (A V) i, A W i⟫) + ∑ i, ⟪F (B V) i, B W i⟫ := by
  intro A B Q F
  have ha (i) : selfRESkew e (selfREArray δ) (A V) i =
      selfRESkew e (selfREArray δ) V i := by
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k = Fin.last 6
    · subst k
      simp only [selfREArray, Fin.lastCases_last, zero_smul]
    · rw [show A V k = V k from ite_eq_right hk]
  have hb (U : Fin 7 → 𝓛) : selfRESkew e (selfREArray δ) U (Fin.last 6) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    induction k using Fin.lastCases <;>
      simp only [selfREArray, Fin.lastCases_last, Fin.lastCases_castSucc, zero_smul]
  refine ⟨?_, ?_, ?_⟩
  · unfold selfOddMass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold A B selfStrongTarget selfWeakTarget
    split <;> simp
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold A B selfStrongTarget selfWeakTarget
    split <;> simp
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [F, self_re_field_diagonal, ha]
    by_cases hi : i = Fin.last 6
    · subst i
      simp only [hb, A, B, selfStrongTarget, selfWeakTarget, ite_true, inner_zero_right, zero_add]
    · simp only [A, B, selfStrongTarget, selfWeakTarget, ite_eq_right hi,
        inner_zero_right, add_zero]

end HarmonicMap
