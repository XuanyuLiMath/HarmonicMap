module

public import HarmonicMap.SixSphere.SelfWHSixEntryEven
public import HarmonicMap.SixSphere.SelfWHSixCost
public import HarmonicMap.SixSphere.SelfWHSixContinuous
public import HarmonicMap.SixSphere.SelfWHSixCapEB
public import HarmonicMap.SixSphere.SelfWHSixCapEV
import Mathlib.Tactic.NormNum

/-!
# The even low moment source in (WH7)

III.4F.2 of `main.tex`. Sum the entries against the same low mode
and the same orthogonal complement.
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

local notation "𝓚" => sphericalHarmonic 5 1

/-- The full even source including the low and high charges. -/
theorem self_wh_six_sum_even (a : 𝔼) (ha : ‖a‖ = 1)
    {V : ℝ → 𝓗} (hv : ContinuousOn V (Icc (-1) 1)) {v : 𝓗} (hv' : v ∈ 𝓚)
    (b m : 𝔽) (α s : ℝ) (hs : 12 * ‖b‖ ^ 2 + 160 * ‖m‖ ^ 2 ≤ s) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let h := fun t => r t * t
    let w := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let R := fun t => V t - h t • v
    let M := ∫ t, ‖h t • v‖ ^ 2 ∂ν
    let A := fun t => t * selfWHSixEB (r t) * ⟪V t, w b⟫
    let B := fun t => t * selfWHSixEV (r t) * ⟪V t, w m⟫
    let F := fun t => α * (A t + B t)
    (∀ u ∈ 𝓚, (∫ t, r t * ⟪R t, u⟫ ∂ν) = 0 ∧
      (∫ t, h t * ⟪R t, u⟫ ∂ν) = 0) →
    Integrable F ν ∧ |∫ t, F t ∂ν| ≤
      M + 32.35 * s * ((∫ t, ‖V t‖ ^ 2 ∂ν) - M) +
        α ^ 2 * (1.7 * ‖b‖ + 56.5 * ‖m‖) ^ 2 / 24 + 0.20 * α ^ 2 := by
  intro ν r h w R M A B F ho
  obtain ⟨ca, cb, -⟩ := self_wh_six_continuous
  obtain ⟨hn, ia, ha₁⟩ := self_wh_six_entry_even a ha hv hv' b
    ca.continuousOn (by norm_num : (0 : ℝ) ≤ 1.7) (by norm_num : (0 : ℝ) ≤ 43)
    (self_wh_six_cap_eb a ha) ho
  obtain ⟨-, ib, hb₁⟩ := self_wh_six_entry_even a ha hv hv' m
    cb.continuousOn (by norm_num : (0 : ℝ) ≤ 56.5) (by norm_num : (0 : ℝ) ≤ 11.5)
    (self_wh_six_cap_ev a ha) ho
  have hm : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hp := self_wh_six_cost_even _ _ α _ _ _ _ _ hs ha₁ hb₁
  rw [Real.sq_sqrt hm, Real.sq_sqrt hn] at hp
  refine ⟨(ia.add ib).const_mul α, ?_⟩
  unfold F
  rw [integral_const_mul, integral_add ia ib]
  exact hp

end HarmonicMap
