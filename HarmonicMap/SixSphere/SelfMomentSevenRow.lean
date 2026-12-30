module

public import HarmonicMap.Defs.SelfMomentPair
import Mathlib.Tactic.Ring

/-!
# Contractions of diagonal moment matrices

III.3E.4, `main.tex` lines 13309–13339. The leading pairings all
have one diagonal target factor. Sum the two skew terms separately
before collecting the scalar coefficient.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Evaluate a diagonal row contraction for the three leading degree pairs. -/
theorem self_moment_seven_row (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (gap a : ℝ) (t d b α : Fin 6 → ℝ) (U V : Fin 7 → 𝓛)
    (h : ∀ i j k : Fin 6, ⟪sphereMul 6 (e i.castSucc) (U j.castSucc), V k.castSucc⟫ =
      if i = k then b j * α k else 0)
    (hz : ∀ i : Fin 6, ⟪sphereMul 6 (e i.castSucc) (U (Fin.last 6)), V (Fin.last 6)⟫ = 0) :
    selfMomentPair e gap a t d U V =
      gap * (∑ i, α i) * (∑ i, t i * b i) +
        ∑ i, ((8 - gap) * t i + a * d i) * b i * α i := by
  let s := ∑ i, t i * b i
  have h₁ (i : Fin 6) :
      (∑ j : Fin 6, t j *
        (⟪sphereMul 6 (e i.castSucc) (U j.castSucc), V i.castSucc⟫ -
        ⟪sphereMul 6 (e i.castSucc) (U i.castSucc), V j.castSucc⟫)) =
        s * α i - t i * (b i * α i) := by
    simp only [h, ite_true, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq,
      mem_univ, s, sum_mul, mul_assoc]
  have h₂ (i : Fin 6) :
      (∑ r, ⟪sphereMul 6 (e i.castSucc) (U r), V r⟫) = b i * α i := by
    rw [Fin.sum_univ_castSucc, hz, add_zero]
    simp only [h, sum_ite_eq, mem_univ, ite_true]
  unfold selfMomentPair
  change _ = gap * (∑ i, α i) * s + _
  conv_rhs => rw [mul_sum _ α gap, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h₁, h₂]
  ring

end HarmonicMap
