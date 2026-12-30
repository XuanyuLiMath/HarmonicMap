module

public import HarmonicMap.SixSphere.SelfLWDerivatives
public import HarmonicMap.SixSphere.SelfLGDerivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Weighted derivatives of the six radial pairs

III.6C.2–3 of `main.tex`. The weighted derivatives extend
continuously to the poles. The ordinary derivatives are
needed only on the open height interval.
-/

open Set

public section

namespace HarmonicMap

/-- Weighted height derivative of the coefficient C. -/
theorem self_lw_c (i j k l m n B V : ℝ) :
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let c := fun t => selfLWC i j k l m n B V (r t)
    let C := fun t => -(t * r t) * selfLWCPrime i j k l m n B V (r t)
    ContinuousOn c (Icc (-1) 1) ∧ ContinuousOn C (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1) 1, HasDerivAt c (C t / (1 - t ^ 2)) t := by
  intro r c C
  obtain ⟨hi, -, di⟩ := self_lg_derivative i k 0 B V
  obtain ⟨hj, -, dj⟩ := self_lg_derivative j l 0 B V
  have cr : Continuous r := by unfold r; fun_prop
  have hν : Continuous selfLWNu := by unfold selfLWNu; fun_prop
  have hh : Continuous (selfLWH B V) := by unfold selfLWH; fun_prop
  have ha : Continuous (selfLWA B V) := by unfold selfLWA; fun_prop
  have cp : Continuous (selfLWCPrime i j k l m n B V) := by
    unfold selfLWCPrime selfLGPrime selfLGC selfLWNuPrime selfLWHPrime selfLWAPrime
      selfLAUB selfLAUV selfOCFiveMB selfOCFiveMV
    fun_prop
  refine ⟨((hi.add ((hν.comp cr).continuousOn.mul hj)).add
    ((hh.comp cr).continuousOn.const_mul m)).add ((ha.comp cr).continuousOn.const_mul n),
    ((continuous_id.mul cr).neg.mul (cp.comp cr)).continuousOn, ?_⟩
  intro t ht
  have dv := self_lw_height (p := selfLWNu) (q := selfLWNuPrime)
    (fun r => (self_lw_derivatives B V r).1) t ht
  have dh := self_lw_height (p := selfLWH B V) (q := selfLWHPrime B V)
    (fun r => (self_lw_derivatives B V r).2.1) t ht
  have da := self_lw_height (p := selfLWA B V) (q := selfLWAPrime B V)
    (fun r => (self_lw_derivatives B V r).2.2) t ht
  refine ((((di t ht).add (dv.mul (dj t ht))).add (dh.const_mul m)).add
    (da.const_mul n)).congr_deriv ?_
  dsimp only [C, r, selfLWCPrime]
  ring

/-- Weighted height derivative of the multiplier D. -/
theorem self_lw_multiplier (d e B V : ℝ) :
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let f := fun t => selfLWD d e B V (r t)
    let F := fun t => -(t * r t) * selfLWDPrime d e B V (r t)
    ContinuousOn f (Icc (-1) 1) ∧ ContinuousOn F (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1) 1, HasDerivAt f (F t / (1 - t ^ 2)) t := by
  intro r f F
  refine ⟨?_, ?_, self_lw_height (self_lw_d d e B V)⟩
  · unfold f r selfLWD selfLWNu
    fun_prop
  · unfold F r selfLWDPrime selfLWNu selfLWNuPrime
    fun_prop

end HarmonicMap
