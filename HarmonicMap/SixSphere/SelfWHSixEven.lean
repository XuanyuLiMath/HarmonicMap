module

public import HarmonicMap.SixSphere.SelfWHSixSplit
public import HarmonicMap.SixSphere.SelfWHOneGram
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# Even source in angular degree one

III.4F.2 of `main.tex`. Use the quadratic profile for the low term
and charge the residual against degrees at least four.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Use both entries for a single even source in the tables for (WH6). -/
theorem self_wh_six_even (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ} {V : ℝ → 𝓗}
    (hf : ContinuousOn f (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1))
    (w v : 𝓗) {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let h := fun t => r t * t
    let U := fun t => h t • v
    let R := fun t => V t - U t
    let M := ∫ t, ‖U t‖ ^ 2 ∂ν
    let q := ∫ t, h t * f t ∂ν
    (21 / 2 * q ^ 2 ≤ l ^ 2 ∧ (∫ t, f t ^ 2 ∂ν) - 21 / 2 * q ^ 2 ≤ d ^ 2) →
    (∫ t, h t * ⟪R t, w⟫ ∂ν) = 0 →
    (∫ t, h t * ⟪R t, v⟫ ∂ν) = 0 →
    |∫ t, f t * ⟪V t, w⟫ ∂ν| ≤
      (l * Real.sqrt M + d * Real.sqrt ((∫ t, ‖V t‖ ^ 2 ∂ν) - M)) * ‖w‖ := by
  intro ν r h U R M q hs hw ho
  have hh : ContinuousOn h (Icc (-1) 1) := by unfold h r; fun_prop
  have he := self_wh_six_split a ha hh hv v ho
  rw [← he]
  have hp := (self_wh_one_gram a ha).2.1
  refine self_wh_six_pair (g := fun _ => 0) a ha hf continuousOn_const hh hv w v 0
    (21 / 2) hl hd (by simp) ?_ (by simp) (by simp) hw hs.1 ?_
  · rw [hp]
    norm_num
  · simpa only [zero_mul, sub_zero] using hs.2

end HarmonicMap
