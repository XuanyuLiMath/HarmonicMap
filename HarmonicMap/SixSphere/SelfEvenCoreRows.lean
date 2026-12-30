module

public import HarmonicMap.Defs.SelfEvenCore
public import HarmonicMap.SixSphere.SelfEvenEntry

/-!
# Splitting each row into the zonal and strong matrices

III.3C.4, `main.tex` lines 12620–12639. Extract the trace-free
strong matrix directly from the trace identity.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The diagonal entries give the decomposition and the strong matrix is trace-free. -/
theorem self_even_core (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2) (r : Fin 7) :
    let T := selfEvenEntry e (V r)
    let a := selfEvenAxis e V r
    let F := selfEvenCore e V r
    T (Fin.last 6) (Fin.last 6) = 6 * a ∧
      (∀ i : Fin 6, T i.castSucc i.castSucc = F i i - a) ∧
      (∀ i j : Fin 6, i ≠ j → T i.castSucc j.castSucc = F i j) ∧
      (∑ i, F i i) = 0 ∧ (∀ i j, F i j = F j i) := by
  intro T a F
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold T a selfEvenAxis
    ring
  · intro i
    simp only [T, F, selfEvenCore, a, ite_true, add_sub_cancel_right]
  · intro i j hij
    simp only [T, F, selfEvenCore, hij, ite_false, add_zero]
  · have ht := self_even_entry_trace e (hV r)
    rw [Fin.sum_univ_castSucc] at ht
    simp only [F, selfEvenCore, ite_true, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, selfEvenAxis]
    linarith only [ht]
  · intro i j
    unfold F selfEvenCore
    rw [self_even_entry_symm e (V r) i.castSucc]
    simp only [eq_comm (a := j) (b := i)]

end HarmonicMap
