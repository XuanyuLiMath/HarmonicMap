module

public import HarmonicMap.Defs.SelfLBRadial
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The common derivative of the cubic weights

III.6A.5 of `main.tex`, before (EV9). The two weights differ by a
constant. Their weighted height derivative is continuous at both poles.
-/

open Set

public section

namespace HarmonicMap

/-- The cubic shifts and their weighted derivative on the meridian. -/
theorem self_lb_gamma :
    Continuous selfLBGamma ∧ Continuous selfLBGammaVar ∧ Continuous selfLBGammaT ∧
      ∀ z ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt selfLBGamma ((1 - z ^ 2)⁻¹ * selfLBGammaT z) z ∧
        HasDerivAt selfLBGammaVar ((1 - z ^ 2)⁻¹ * selfLBGammaT z) z := by
  have h : selfLBGamma = fun z => 54 * Real.sqrt 3 / 300 + selfLBGammaVar z := by
    funext z
    unfold selfLBGamma selfLBGammaVar
    ring
  have hc : Continuous selfLBGammaVar := by unfold selfLBGammaVar selfAKRatio; fun_prop
  rw [h]
  refine ⟨continuous_const.add hc, hc, by unfold selfLBGammaT; fun_prop, ?_⟩
  intro z hz
  have hs : 0 < 1 - z ^ 2 := by
    linarith only [mul_pos (sub_pos.mpr hz.2) (sub_pos.mpr hz.1)]
  have dr : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      (-z * Real.sqrt (1 - z ^ 2) / (1 - z ^ 2)) z := by
    have ds : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).const_sub 1
    have hr := (Real.sqrt_pos.mpr hs).ne'
    refine (ds.sqrt hs.ne').congr_deriv ?_
    field_simp
    rw [Real.sq_sqrt hs.le]
  let p := fun t : ℝ => 26.775 + 3.519 * t ^ 2 - 0.14025 * (t ^ 2) ^ 2
  have dx : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have dp : HasDerivAt p (2 * z * (3.519 - 0.2805 * z ^ 2)) z := by
    refine (((dx.const_mul 3.519).const_add 26.775).sub
      ((dx.pow 2).const_mul 0.14025)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have dv : HasDerivAt selfLBGammaVar ((1 - z ^ 2)⁻¹ * selfLBGammaT z) z := by
    refine ((dr.mul dp).const_mul (-Real.sqrt 3 / 600)).congr_deriv ?_
    dsimp only [selfLBGammaT, p]
    field_simp
    ring
  exact ⟨dv.const_add _, dv⟩

end HarmonicMap
