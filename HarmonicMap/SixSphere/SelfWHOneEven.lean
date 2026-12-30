module

public import HarmonicMap.SixSphere.SelfWHOneDiff
public import HarmonicMap.SixSphere.SelfWHOneIntegrable
public import HarmonicMap.SixSphere.SelfWHOneBoundary
public import HarmonicMap.SixSphere.SelfWHOneComparison
public import HarmonicMap.SixSphere.SelfWHOnePhi
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first radial bound for angular degree one

III.4F.1 of `main.tex`. Integrate the completed square separately on the two
sides of the equator in (WH4). Only the boundary primitive has to
be continuous across the equator.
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

private theorem wh_one_primitive {V D : ℝ → 𝓗} {z : ℝ}
    (hd : HasDerivAt V ((1 - z ^ 2)⁻¹ • D z) z) (hz : z ≠ 0) (hs : 0 < 1 - z ^ 2) :
    let W := fun t => selfWHOneD t * selfWHOneL t
    let F := fun t => (1 - t ^ 2) ^ 3 * W t * ‖V t‖ ^ 2
    ∃ d : ℝ, HasDerivAt F d z ∧ d ≤ (1 - z ^ 2) ^ 2 *
      (selfWHOneForm z ‖D z‖ ‖V z‖ - selfWHOnePhi (1 - z ^ 2) * ‖V z‖ ^ 2) := by
  intro W F
  have hw : HasDerivAt W (deriv W z) z := (self_wh_one_derivative z hz hs).hasDerivAt
  have ds := ((hasDerivAt_pow 2 z).const_sub 1).pow 3
  refine ⟨_, (ds.mul hw).mul hd.norm_sq, ?_⟩
  have he := self_wh_one_diff z hz hs (D z) (V z)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [real_inner_smul_right]
  norm_num
  unfold W
  field_simp
  ring

/-- The even antipodal estimate of (WH4) with the full lower potential. -/
theorem self_wh_one_even (a : 𝔼) (ha : ‖a‖ = 1) {V D : ℝ → 𝓗}
    (hv : ContinuousOn V (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (hdv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt V ((1 - t ^ 2)⁻¹ • D t) t)
    (h₀ : V 0 = 0) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun z => selfWHOneForm z ‖D z‖ ‖V z‖
    let P := fun z => selfWHOnePhi (1 - z ^ 2) * ‖V z‖ ^ 2
    Integrable F ν ∧ Integrable P ν ∧ (∫ z, P z ∂ν) ≤ ∫ z, F z ∂ν := by
  intro ν F P
  obtain ⟨iF, iP, hG⟩ := self_wh_one_integrable a ha hv hd
  obtain ⟨cf, hl, hr⟩ := self_wh_one_boundary hv h₀
    (hdv 0 ⟨by norm_num, by norm_num⟩).differentiableAt
  have hc := self_wh_one_comparison a ha (G := fun z => F z - P z) cf hl hr hG
    (fun t ht hn => wh_one_primitive (V := V) (D := D) (hdv t ht) hn
      (by linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]))
  change Integrable F ν at iF
  change Integrable P ν at iP
  change 0 ≤ ∫ z, F z - P z ∂ν at hc
  rw [integral_sub iF iP] at hc
  exact ⟨iF, iP, sub_nonneg.mp hc⟩

end HarmonicMap
