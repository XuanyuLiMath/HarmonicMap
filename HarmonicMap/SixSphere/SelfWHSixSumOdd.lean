module

public import HarmonicMap.SixSphere.SelfWHSixEntryOdd
public import HarmonicMap.SixSphere.SelfWHSixCost
public import HarmonicMap.SixSphere.SelfWHSixContinuous
public import HarmonicMap.SixSphere.SelfWHSixCapOBB
public import HarmonicMap.SixSphere.SelfWHSixCapOBV
public import HarmonicMap.SixSphere.SelfWHSixCapOVB
public import HarmonicMap.SixSphere.SelfWHSixCapOVV
import Mathlib.Tactic.NormNum

/-!
# The odd low moment source in (WH8)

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

/-- The full odd source including the low and high charges. -/
theorem self_wh_six_sum_odd (a : 𝔼) (ha : ‖a‖ = 1)
    {V : ℝ → 𝓗} (hv : ContinuousOn V (Icc (-1) 1)) {v : 𝓗} (hv' : v ∈ 𝓚)
    (b m : 𝔽) (β γ s : ℝ) (hs : 12 * ‖b‖ ^ 2 + 160 * ‖m‖ ^ 2 ≤ s) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let h := fun t => r t * (t ^ 2 - 1 / 9)
    let w := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let R := fun t => V t - h t • v
    let M := ∫ t, ‖h t • v‖ ^ 2 ∂ν
    let A := fun t => selfWHSixOBB (r t) * ⟪V t, w b⟫
    let B := fun t => selfWHSixOBV (r t) * ⟪V t, w b⟫
    let C := fun t => selfWHSixOVB (r t) * ⟪V t, w m⟫
    let D := fun t => selfWHSixOVV (r t) * ⟪V t, w m⟫
    let F := fun t => β * A t + γ * B t + β * C t + γ * D t
    (∀ u ∈ 𝓚, (∫ t, r t * ⟪R t, u⟫ ∂ν) = 0 ∧
      (∫ t, h t * ⟪R t, u⟫ ∂ν) = 0) →
    Integrable F ν ∧ |∫ t, F t ∂ν| ≤
      (15 + 8 * s) * M + (25 + 13.25 * s) * ((∫ t, ‖V t‖ ^ 2 ∂ν) - M) +
        s / (1 + 0.53 * s) * (Real.sqrt 0.8 * |β| + Real.sqrt 0.83 * |γ|) ^ 2 := by
  intro ν r h w R M A B C D F ho
  obtain ⟨-, -, ca, cb, cc, cd⟩ := self_wh_six_continuous
  obtain ⟨hn, ia, ha₁⟩ := self_wh_six_entry_odd a ha hv hv' b
    ca.continuousOn (by norm_num : (0 : ℝ) ≤ 29) (by norm_num : (0 : ℝ) ≤ 51)
    (self_wh_six_cap_obb a ha) ho
  obtain ⟨-, ib, hb₁⟩ := self_wh_six_entry_odd a ha hv hv' b
    cb.continuousOn (by norm_num : (0 : ℝ) ≤ 50) (by norm_num : (0 : ℝ) ≤ 31)
    (self_wh_six_cap_obv a ha) ho
  obtain ⟨-, ic, hc₁⟩ := self_wh_six_entry_odd a ha hv hv' m
    cc.continuousOn (by norm_num : (0 : ℝ) ≤ 142) (by norm_num : (0 : ℝ) ≤ 33)
    (self_wh_six_cap_ovb a ha) ho
  obtain ⟨-, id, hd₁⟩ := self_wh_six_entry_odd a ha hv hv' m
    cd.continuousOn (by norm_num : (0 : ℝ) ≤ 65) (by norm_num : (0 : ℝ) ≤ 60)
    (self_wh_six_cap_ovv a ha) ho
  have hm : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hp := self_wh_six_cost_odd _ _ β γ _ _ _ _ _ _ _ hs ha₁ hb₁ hc₁ hd₁
  rw [Real.sq_sqrt hm, Real.sq_sqrt hn] at hp
  have i₁ : Integrable (fun t => β * A t + γ * B t) ν :=
    (ia.const_mul β).add (ib.const_mul γ)
  have i₂ : Integrable (fun t => β * A t + γ * B t + β * C t) ν :=
    i₁.add (ic.const_mul β)
  refine ⟨i₂.add (id.const_mul γ), ?_⟩
  unfold F
  rw [integral_add i₂ (id.const_mul γ), integral_add i₁ (ic.const_mul β),
    integral_add (ia.const_mul β) (ib.const_mul γ), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]
  exact hp

end HarmonicMap
