module

public import HarmonicMap.SixSphere.SelfSCIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Variances in the weighted height law

III.5F.4 of `main.tex`. The centered radius and the centered quarter
of the squared height control the two mixed terms in the remainder.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two weighted variances used to estimate the mixed coefficient in III.5F.4. -/
theorem self_os_moments (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let w := fun t : ℝ => 4 * t ^ 2 / (1 - t ^ 2)
    let m := 15 * Real.pi / 64
    let F := fun t => w t * (r t - m) ^ 2
    let G := fun t => w t * (t ^ 2 / 4 - 3 / 28) ^ 2
    Integrable F ν ∧ Integrable G ν ∧
      (∫ t, F t ∂ν) < 0.172 ^ 2 ∧ (∫ t, G t ∂ν) < 0.0585 ^ 2 := by
  intro ν r w m F G
  let P := fun x : ℝ => 4 * (1 - x ^ 2) * (x - m) ^ 2
  let Q := fun x : ℝ => 4 * (1 - x ^ 2) * (1 / 7 - x ^ 2 / 4) ^ 2
  let c : ℕ → ℝ
    | 0 => 4 - 4 * m ^ 2
    | 1 => 8 * m
    | 2 => -4
    | _ => 0
  let d : ℕ → ℝ
    | 0 => -18 / 49
    | 2 => 15 / 28
    | 4 => -1 / 4
    | _ => 0
  obtain ⟨iP, hP⟩ := self_sc_integral a ha P (4 * m ^ 2) (-8 * m) 3 c
    (fun M => 4 / 7 + m ^ 2 - 8 / 5 * m * M) (by
      intro x
      norm_num [Finset.sum_range_succ, c, P]
      ring) (by
      intro M
      norm_num [Finset.sum_range_succ, c, selfWRMoment]
      ring)
  obtain ⟨iQ, hQ⟩ := self_sc_integral a ha Q (4 / 49) 0 5 d (fun _ => 1 / 294) (by
    intro x
    norm_num [Finset.sum_range_succ, d, Q]
    ring) (by
    intro M
    norm_num [Finset.sum_range_succ, d, selfWRMoment])
  have hs : ∀ᵐ t ∂ν, r t ^ 2 = 1 - t ^ 2 :=
    (self_even_radius a ha).2.2.2.2.2.2.mono fun _ ht => ht.1
  have he : F =ᵐ[ν] fun t => P (r t) / (1 - t ^ 2) := by
    filter_upwards [hs] with t ht
    unfold F w P
    rw [ht]
    ring
  have hg : G =ᵐ[ν] fun t => Q (r t) / (1 - t ^ 2) := by
    filter_upwards [hs] with t ht
    unfold G w Q
    rw [ht]
    ring
  refine ⟨iP.congr he.symm, iQ.congr hg.symm, ?_, ?_⟩
  · rw [(integral_congr_ae he).trans hP]
    unfold m
    linarith only [Real.pi_gt_d6, sq_nonneg (Real.pi - 3.1415)]
  · rw [(integral_congr_ae hg).trans hQ]
    norm_num

end HarmonicMap
