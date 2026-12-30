module

public import HarmonicMap.Defs.SelfOCFiveRows
import HarmonicMap.SixSphere.SelfAKFrame
import Mathlib.Tactic.FunProp

/-!
# Continuity of the odd zero-to-one coefficients

III.5E.2 of `main.tex`. Both matrix rows use the same combination
of the profile and its weighted derivative. The coefficient maps
and the trace extend continuously to the poles.
-/

open Set
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The symmetric and skew rows of (OC5) and both scalar trace profiles are continuous. -/
theorem self_oc_five_continuous {O E : ℝ → 𝕄}
    (co : ContinuousOn O (Icc (-1) 1)) (ce : ContinuousOn E (Icc (-1) 1)) :
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    ContinuousOn (fun t => selfOCFiveSB t (r t) (O t) (E t)) (Icc (-1) 1) ∧
    ContinuousOn (fun t => selfOCFiveSV t (r t) (O t) (E t)) (Icc (-1) 1) ∧
    ContinuousOn (fun t => selfOCFiveNB t (r t) (O t) (E t)) (Icc (-1) 1) ∧
    ContinuousOn (fun t => selfOCFiveNV t (r t) (O t) (E t)) (Icc (-1) 1) ∧
    ContinuousOn (fun t => selfAKTrace (O t)) (Icc (-1) 1) ∧
    ContinuousOn (fun t => selfAKTrace (E t)) (Icc (-1) 1) := by
  intro r
  obtain ⟨A, B, C, hA, hB, hC⟩ := self_ak_frame_maps
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have cb : Continuous selfWJCoeffB := by unfold selfWJCoeffB selfWJD; fun_prop
  have cv : Continuous selfWJCoeffV := by unfold selfWJCoeffV selfWJD; fun_prop
  have row (P : 𝕄 →L[ℝ] 𝕄) {u d : ℝ → ℝ} (cu : Continuous u) (cd : Continuous d) :
      ContinuousOn (fun t => u t • P (O t) +
        (2 * d t) • (t • P (E t) - (1 - t ^ 2) • P (O t))) (Icc (-1) 1) := by
    have cO := P.continuous.comp_continuousOn co
    have cE := P.continuous.comp_continuousOn ce
    exact (cu.continuousOn.smul cO).add (((continuous_const.mul cd).continuousOn).smul
      ((continuousOn_id.smul cE).sub ((continuousOn_const.sub (continuousOn_id.pow 2)).smul cO)))
  rw [← hC]
  refine ⟨?_, ?_, ?_, ?_, C.continuous.comp_continuousOn co, C.continuous.comp_continuousOn ce⟩
  · unfold selfOCFiveSB selfOCFiveS selfOCFiveMB selfOCFiveGB
    rw [← hA]
    apply row A <;> fun_prop
  · unfold selfOCFiveSV selfOCFiveS selfOCFiveMV selfOCFiveGV
    rw [← hA]
    apply row A <;> fun_prop
  · unfold selfOCFiveNB selfOCFiveN selfOCFiveMB selfOCFiveGB
    rw [← hB]
    apply row B <;> fun_prop
  · unfold selfOCFiveNV selfOCFiveN selfOCFiveMV selfOCFiveGV
    rw [← hB]
    apply row B <;> fun_prop

end HarmonicMap
