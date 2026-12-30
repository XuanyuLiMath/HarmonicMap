module

public import HarmonicMap.Defs.SelfOH
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Radial derivatives of the two trace weights

III.5E.3 of `main.tex`. The derivative with respect to height
has a factor of inverse radius. Multiplication by the squared
radius gives a continuous weight up to both poles.
-/

open Set

public section

namespace HarmonicMap

private theorem oh_weights_q (r : ℝ) : HasDerivAt selfOHQ (selfOHQ' r) r := by
  have h₂ := hasDerivAt_pow 2 r
  have h₃ := hasDerivAt_pow 3 r
  have h₄ := hasDerivAt_pow 4 r
  have h₆ := hasDerivAt_pow 6 r
  have b₁ := ((hasDerivAt_id' r).const_mul 311.355).const_add 1097.2275
  have b₃ := (b₁.sub (h₂.const_mul 1327.186975)).sub (h₃.const_mul 28.305)
  have b := (b₃.add (h₄.const_mul 82.56065)).add (h₆.const_mul 0.406725)
  have v₁ := ((hasDerivAt_id' r).const_mul 1788.1875).const_sub 782.4
  have v₃ := (v₁.sub (h₂.const_mul 820.71625)).add (h₃.const_mul 162.5625)
  have v := (v₃.sub (h₄.const_mul 83.72075)).sub (h₆.const_mul 0.2805)
  have c := ((h₂.const_mul 6).const_sub 19).neg
  refine (((c.mul b).div_const 72).sub (v.div_const 63)).congr_deriv ?_
  simp only [selfOHQ', selfOHB, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Both weights in the polarized trace estimate and their scaled height derivatives. -/
theorem self_oh_weights :
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let Q := fun t => selfOHQ (r t)
    let Z := fun t => Q t + (19 - 6 * r t ^ 2) * 487 / 72 - 1155 / 63
    let D := fun t => -t * r t * selfOHQ' (r t)
    let E := fun t => D t + 12 * t * r t ^ 2 * 487 / 72
    ContinuousOn Q (Icc (-1) 1) ∧ ContinuousOn Z (Icc (-1) 1) ∧
    ContinuousOn D (Icc (-1) 1) ∧ ContinuousOn E (Icc (-1) 1) ∧
    (∀ t ∈ Ioo (-1) 1, HasDerivAt Q (D t / s t) t) ∧
    ∀ t ∈ Ioo (-1) 1, HasDerivAt Z (E t / s t) t := by
  intro s r Q Z D E
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have cq : Continuous Q := (continuous_iff_continuousAt.mpr
    (fun x => (oh_weights_q x).continuousAt)).comp cr
  have cz : Continuous Z := by unfold Z; fun_prop
  have cp : Continuous selfOHQ' := by unfold selfOHQ' selfOHB; fun_prop
  have cd : Continuous D := (continuous_id.neg.mul cr).mul (cp.comp cr)
  have ce : Continuous E := by unfold E; fun_prop
  have dr (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt r (-t * r t / s t) t := by
    have hs : 0 < s t := by
      unfold s
      linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
    have hr : r t ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hr₂ : r t ^ 2 = s t := Real.sq_sqrt hs.le
    rw [← hr₂, sq, mul_div_mul_right _ _ hr]
    have ds : HasDerivAt s (-(2 * t)) t := by
      simpa using ((hasDerivAt_id' t).pow 2).const_sub 1
    refine (ds.sqrt hs.ne').congr_deriv ?_
    unfold r
    ring
  have dq (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt Q (D t / s t) t := by
    refine ((oh_weights_q (r t)).comp t (dr t ht)).congr_deriv ?_
    unfold D
    ring
  refine ⟨cq.continuousOn, cz.continuousOn, cd.continuousOn, ce.continuousOn, dq, ?_⟩
  intro t ht
  have h := (((((dr t ht).pow 2).const_mul 6).const_sub 19).mul_const 487).div_const 72
  refine (((dq t ht).add h).sub_const (1155 / 63)).congr_deriv ?_
  simp only [E, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

end HarmonicMap
