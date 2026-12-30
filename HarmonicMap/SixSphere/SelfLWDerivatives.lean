module

public import HarmonicMap.Defs.SelfLW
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
# Derivatives of the multipliers in the six rows

III.6C.3 of `main.tex`. Start in the radius coordinate.
For the signed height use the resulting derivative
multiplied by −zr.
-/

open Set

public section

namespace HarmonicMap

/-- Derivatives of ν, H and A on the radius axis. -/
theorem self_lw_derivatives (B V r : ℝ) :
    HasDerivAt selfLWNu (selfLWNuPrime r) r ∧
    HasDerivAt (selfLWH B V) (selfLWHPrime B V r) r ∧
    HasDerivAt (selfLWA B V) (selfLWAPrime B V r) r := by
  have h := hasDerivAt_id' r
  have h₂ := hasDerivAt_pow 2 r
  have h₃ := hasDerivAt_pow 3 r
  have h₅ := hasDerivAt_pow 5 r
  have h₇ := hasDerivAt_pow 7 r
  refine ⟨?_, ?_, ?_⟩
  · refine (((h.const_mul 0.45230625).sub (h₃.const_mul 0.0485775)).sub
      (h₅.const_mul 0.00210375)).congr_deriv ?_
    simp only [selfLWNuPrime, Nat.cast_ofNat, Nat.reduceSub]
    ring
  · have hb := ((h₂.const_mul 170.5).const_add (-47.5)).sub
      ((hasDerivAt_pow 4 r).const_mul 54)
    have hv := (h₂.const_mul 112).const_add (-40)
    refine ((hb.mul_const B).add (hv.mul_const V)).congr_deriv ?_
    simp only [selfLWHPrime, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  · have hb := ((((h.const_mul 107.422734375).sub (h₃.const_mul 125.817924375)).add
      (h₅.const_mul 45.767750625)).sub (h₇.const_mul 3.436858125)).sub
      ((hasDerivAt_pow 9 r).const_mul 0.2398275)
    have hv := (((h.const_mul 90.46125).sub (h₃.const_mul 77.95656)).add
      (h₅.const_mul 9.41409)).add (h₇.const_mul 0.57222)
    refine ((hb.mul_const B).add (hv.mul_const V)).congr_deriv ?_
    simp only [selfLWAPrime, Nat.cast_ofNat, Nat.reduceSub]
    ring

/-- The derivative of D includes the derivative of the cubic multiplier. -/
theorem self_lw_d (d e B V r : ℝ) :
    HasDerivAt (selfLWD d e B V) (selfLWDPrime d e B V r) r := by
  have h := ((self_lw_derivatives B V r).1.const_mul e).const_add d
  have h' := ((((hasDerivAt_pow 2 r).const_mul 6).const_sub 19).mul_const B).add_const (16 * V)
  refine (h.mul h').congr_deriv ?_
  simp only [selfLWDPrime, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Chain rule in the signed height variable. -/
theorem self_lw_height {p q : ℝ → ℝ} (hp : ∀ r, HasDerivAt p (q r) r)
    (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    HasDerivAt (fun z => p (r z)) (-(t * r t) * q (r t) / (1 - t ^ 2)) t := by
  intro r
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
  refine ((hp (r t)).comp t dr).congr_deriv ?_
  ring

end HarmonicMap
