module

public import HarmonicMap.Defs.SelfLG
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted height derivative of the three linear rows

III.6B.1 and III.6C.1 of `main.tex`, (EV1) and (6C.1). Differentiate
the polynomial in the radius before passing to the signed height.
-/

open Set

public section

namespace HarmonicMap

private theorem lg_u_derivative (B V s : ℝ) :
    HasDerivAt (fun x => selfLAUB x * B + selfLAUV x * V)
      (((-194.686975) - 2 * 247.43935 * s + 3 * 0.406725 * s ^ 2) * B +
        ((-100.71625) - 2 * 83.72075 * s - 3 * 0.2805 * s ^ 2) * V) s := by
  have h₁ := ((((hasDerivAt_id' s).const_mul 194.686975).const_sub 289.7275).sub
    ((hasDerivAt_pow 2 s).const_mul 247.43935)).add ((hasDerivAt_pow 3 s).const_mul 0.406725)
  have h₂ := ((((hasDerivAt_id' s).const_mul 100.71625).const_sub 102.4).sub
    ((hasDerivAt_pow 2 s).const_mul 83.72075)).sub ((hasDerivAt_pow 3 s).const_mul 0.2805)
  refine ((h₁.mul_const B).add (h₂.mul_const V)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private theorem lg_radius_derivative (i j k B V r : ℝ) :
    HasDerivAt (selfLGC i j k B V) (selfLGPrime i j k B V r) r := by
  have ds : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have du := (lg_u_derivative B V (r ^ 2)).comp r ds
  have db := ((hasDerivAt_id' r).const_mul 51.8925).sub ((hasDerivAt_pow 3 r).const_mul 4.7175)
  have dv := ((hasDerivAt_id' r).const_mul (-298.03125)).add
    ((hasDerivAt_pow 3 r).const_mul 27.09375)
  have dm := (db.mul_const B).add (dv.mul_const V)
  have dg₁ := ((ds.const_mul 188.5).const_sub 161.5).add ((ds.pow 2).const_mul 54)
  have dg₂ := (ds.const_mul 112).const_sub 136
  have dg := (dg₁.mul_const B).add (dg₂.mul_const V)
  refine (((du.const_mul i).add (dm.const_mul j)).add (dg.const_mul k)).congr_deriv ?_
  simp only [selfLGPrime, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- The weighted derivative extends continuously across both poles. -/
theorem self_lg_derivative (i j k B V : ℝ) :
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let c := fun t => selfLGC i j k B V (r t)
    let C := fun t => -(t * r t) * selfLGPrime i j k B V (r t)
    ContinuousOn c (Icc (-1) 1) ∧ ContinuousOn C (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1) 1, HasDerivAt c (C t / (1 - t ^ 2)) t := by
  intro r c C
  have cr : Continuous r := by unfold r; fun_prop
  have cc : Continuous (selfLGC i j k B V) := by
    unfold selfLGC selfLAUB selfLAUV selfOCFiveMB selfOCFiveMV
    fun_prop
  have cp : Continuous (selfLGPrime i j k B V) := by
    unfold selfLGPrime
    fun_prop
  refine ⟨(cc.comp cr).continuousOn,
    ((continuous_id.mul cr).neg.mul (cp.comp cr)).continuousOn, ?_⟩
  intro t ht
  have hs : 0 < 1 - t ^ 2 := by
    linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
  have dr : HasDerivAt r (-t * r t / (1 - t ^ 2)) t := by
    have ds : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub 1
    have hr := (Real.sqrt_pos.mpr hs).ne'
    refine (ds.sqrt hs.ne').congr_deriv ?_
    unfold r
    field_simp
    rw [Real.sq_sqrt hs.le]
  refine ((lg_radius_derivative i j k B V (r t)).comp t dr).congr_deriv ?_
  unfold C
  ring

end HarmonicMap
