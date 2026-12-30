module

public import HarmonicMap.Defs.SelfLZ
import Mathlib.Tactic.FunProp

/-!
# Continuity of the radial charges

III.6B.3 and III.6C.2–3 of `main.tex`. All coefficients for these
bounds are polynomials in the radius.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Continuous multipliers for the constant and full radial tests. -/
theorem self_lz_continuous (i j k l m n d e B V : ℝ) :
    Continuous (selfLWPotential i j k l m n d e B V) ∧
    Continuous (selfLWD d e B V) ∧ Continuous (selfLWC i j k l m n B V) := by
  have hc : Continuous (selfLWC i j k l m n B V) := by
    unfold selfLWC selfLGC selfLWNu selfLWH selfLWA selfLAUB selfLAUV selfOCFiveMB selfOCFiveMV
    fun_prop
  have hd : Continuous (selfLWD d e B V) := by unfold selfLWD selfLWNu; fun_prop
  have hp : Continuous (selfLWCPrime i j k l m n B V) := by
    unfold selfLWCPrime selfLGPrime selfLGC selfLWNu selfLWNuPrime selfLWHPrime selfLWAPrime
      selfLAUB selfLAUV selfOCFiveMB selfOCFiveMV
    fun_prop
  have hq : Continuous (selfLWDPrime d e B V) := by
    unfold selfLWDPrime selfLWNu selfLWNuPrime
    fun_prop
  refine ⟨?_, hd, hc⟩
  unfold selfLWPotential selfLWJ
  fun_prop

/-- The potential for both directions is continuous in the radius. -/
theorem self_lz_price (i j k l m n d e : ℝ) :
    Continuous (selfLWPrice i j k l m n d e) :=
  (self_lz_continuous i j k l m n d e 1 0).1.add
    ((self_lz_continuous i j k l m n d e 0 1).1.div_const 14)

end HarmonicMap
