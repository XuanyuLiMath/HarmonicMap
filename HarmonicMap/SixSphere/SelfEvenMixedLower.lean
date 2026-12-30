module

public import HarmonicMap.SixSphere.SelfEvenMixedPair
import HarmonicMap.Sphere.DirStep

/-!
# The column cost on the angular-linear block

III.3C.3, `main.tex` lines 12527–12580. After the first raising the
lowering in the output coordinate tests just one column, corrected
by the trace. The output row of the coefficient matrix vanishes.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Upper bound for lowering the cubic in the output direction. -/
theorem self_even_mixed_lower (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 6 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 2)
    (hm : ∀ r, ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    (b : Fin 6 → ℝ) (i : Fin 6) (hb : b i = 0) :
    let R := fun j (k : Fin 6) => b j * selfEvenEntry e (V j) k.castSucc (Fin.last 6)
    let U := ∑ j : Fin 6, b j • dirStep 6 3 (e j.castSucc) (V j)
    let t := ∑ j, R j j
    ‖dirStep 6 2 (e i.castSucc) U‖ ^ 2 ≤
      2 / 121 * ((∑ j, R j i ^ 2) + 4 / 81 * t ^ 2) := by
  intro R U t
  let ψ := dirStep 6 2 (e i.castSucc) U
  have hψ : ψ ∈ sphericalHarmonic 6 2 := dirStep_mem _ _ _
  let P := fun j : Fin 6 => selfEvenEntry e ψ j.castSucc (Fin.last 6)
  let a := fun j => R j i - if i = j then 2 / 9 * t else 0
  have he : ‖ψ‖ ^ 2 = 2 / 11 * ∑ j, a j * P j := by
    rw [← real_inner_self_eq_norm_sq]
    have hp : ⟪ψ, ψ⟫ = 2 / 11 * ((∑ j, R j i * P j) - 2 / 9 * (t * P i)) :=
      (self_even_mixed_pair e V hV hm b i hb hψ).2
    rw [hp]
    simp only [a, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
    ring
  have hz : R i i = 0 := by simp only [R, hb, zero_mul]
  have ha (j) : a j ^ 2 = R j i ^ 2 + if i = j then 4 / 81 * t ^ 2 else 0 := by
    unfold a
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, hz]
      ring
    · rw [ite_eq_right h, ite_eq_right h, sub_zero, add_zero]
  refine (self_even_mixed_bound e hψ a he).trans_eq ?_
  simp only [ha, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]

end HarmonicMap
