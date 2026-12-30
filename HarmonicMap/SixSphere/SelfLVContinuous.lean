module

public import HarmonicMap.Defs.SelfLV
import HarmonicMap.SixSphere.SelfAKDiagonalSplit
import HarmonicMap.SixSphere.SelfLBGamma
import Mathlib.Tactic.FunProp

/-!
# Continuity of the six rows of the varying source

III.6A.5 and III.6B.3 of `main.tex`. The same row operations apply
to the continuous input fields and their weighted derivatives.
-/

open Set
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lv_rows_continuous {h U M H A c : ℝ → ℝ} {S N : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hs : ContinuousOn S (Icc (-1) 1))
    (hn : ContinuousOn N (Icc (-1) 1)) (hu : Continuous U) (hm : Continuous M)
    (hh₁ : Continuous H) (ha : Continuous A) (hc : Continuous c) :
    ContinuousOn (fun t => selfLVRows (h t) (S t) (N t) (U t) (M t) (H t) (A t) (c t))
      (Icc (-1) 1) := by
  unfold selfLVRows
  fun_prop

/-- The full column in (6A.3) extends continuously to both poles. -/
theorem self_lv_continuous (B V : ℝ) {h h' : ℝ → ℝ} {S N S' N' : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hs : ContinuousOn S (Icc (-1) 1))
    (hn : ContinuousOn N (Icc (-1) 1)) (hh' : ContinuousOn h' (Icc (-1) 1))
    (hs' : ContinuousOn S' (Icc (-1) 1)) (hn' : ContinuousOn N' (Icc (-1) 1)) :
    ContinuousOn (fun t => selfLVColumn B V t (h t) (S t) (N t) (h' t) (S' t) (N' t))
      (Icc (-1) 1) := by
  have hc : Continuous selfLCNu := continuous_const.mul self_ak_ratio.1
  have hc' : Continuous selfLCNuT := continuous_const.mul self_lb_gamma.2.2.1
  have hu : Continuous (selfLFU B V) := by unfold selfLFU selfLAUB selfLAUV; fun_prop
  have hm : Continuous (selfLFM B V) := by unfold selfLFM selfOCFiveMB selfOCFiveMV; fun_prop
  have hd : Continuous (selfLFD B V) := by unfold selfLFD; fun_prop
  have hH : Continuous (selfLVH B V) := by unfold selfLVH; fun_prop
  have ha : Continuous (selfLVA B V) := by unfold selfLVA; fun_prop
  have h₀ := lv_rows_continuous hh hs hn hu hm hH ha hc
  have h₁ := lv_rows_continuous hh' hs' hn' (continuous_const (y := (0 : ℝ)))
    (continuous_const (y := (0 : ℝ))) ((continuous_const (y := (2 : ℝ))).mul hd)
    (((continuous_const (y := (-2 : ℝ))).mul hc).mul hd) hc
  exact h₀.add (continuousOn_id.smul h₁)

end HarmonicMap
