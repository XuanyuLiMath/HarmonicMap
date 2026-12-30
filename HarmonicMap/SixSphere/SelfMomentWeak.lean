module

public import HarmonicMap.Defs.SelfOdd
import HarmonicMap.SixSphere.SelfREPairing
import HarmonicMap.Analysis.QuadraticLadder
import Mathlib.Tactic.Ring

/-!
# The weak mean pairing in (M.2)

III.3E.2, `main.tex` lines 13134–13168. Only the last target
coordinate survives the weak projection. The skew array vanishes
on this input, leaving the diagonal multiplier with weight 36δ.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem moment_weak_scale {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : Fin 7 → H →L[ℝ] H) (a c : Fin 7 → ℝ) (hc : ∀ i, -2 * a i = c i) (v w : H) :
    -2 * ⟪quadraticOp T a v, w⟫ = ⟪quadraticOp T c v, w⟫ := by
  rw [← real_inner_smul_left, quadraticOp_apply, quadraticOp_apply, Finset.smul_sum]
  simp only [smul_smul, hc]

private theorem moment_weak_skew (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (δ : Fin 6 → ℝ) (U : Fin 7 → 𝓛) (r : Fin 7) :
    selfRESkew e (selfREArray δ) (selfWeakTarget U) r = 0 := by
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : k = Fin.last 6
  · subst k
    simp only [selfREArray, Fin.lastCases_last, zero_smul]
  · rw [show selfWeakTarget U k = 0 from ite_eq_right hk, map_zero, map_zero, smul_zero]

/-- The weak target contributes only the diagonal part of the signed mean interaction. -/
theorem self_moment_weak (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (δ : Fin 6 → ℝ) (U G : Fin 7 → 𝓛) :
    let cW : Fin 7 → ℝ := Fin.lastCases 0 fun i => -18 * δ i
    let B := selfREField e (Matrix.diagonal cW) (selfREArray δ) (112 / 9) (selfWeakTarget U)
    let c : Fin 7 → ℝ := Fin.lastCases 0 fun i => 36 * δ i
    (-2 : ℝ) * (∑ r, ⟪B r, G r⟫) =
      ∑ r, ⟪quadraticOp (fun i => sphereMul 6 (e i)) c (selfWeakTarget U r), G r⟫ := by
  intro cW B c
  have hc (i : Fin 7) : -2 * cW i = c i := by
    induction i using Fin.lastCases
    · simp only [cW, c, Fin.lastCases_last, mul_zero]
    · simp only [cW, c, Fin.lastCases_castSucc]
      ring
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  unfold B
  rw [self_re_field_diagonal, moment_weak_skew, smul_zero, sub_zero]
  exact moment_weak_scale (fun i => sphereMul 6 (e i)) cW c hc (selfWeakTarget U r) (G r)

end HarmonicMap
