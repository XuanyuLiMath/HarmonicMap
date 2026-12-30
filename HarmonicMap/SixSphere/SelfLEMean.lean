module

public import HarmonicMap.SixSphere.SelfLEProj
public import HarmonicMap.SixSphere.SelfSCProfiles
import HarmonicMap.SixSphere.SelfFEProfiles
import HarmonicMap.SixSphere.SelfXOIntegrable
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-!
# Orthogonality of the high mean

III.6B.1 of `main.tex`, (EV1). The polynomial subtracted from each
strong coordinate is precisely its projection onto the two low even
modes. Both vanishing moments therefore hold in every direction.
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

private theorem le_mean_inner {ν : Measure ℝ} {Y : ℝ → 𝔽} (hi : Integrable Y ν)
    (hz : ∀ i, (∫ t, Y t i ∂ν) = 0) (p : 𝔽) : (∫ t, ⟪p, Y t⟫ ∂ν) = 0 := by
  have h : (∫ t, Y t ∂ν) = 0 := by
    ext i
    rw [eval_integral_piLp hi.eval_piLp]
    exact hz i
  rw [integral_inner hi, h, inner_zero_right]

/-- The residual of the actual even angular mean annihilates both projection tests in (EV1). -/
theorem self_le_mean {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let Z := fun t (w : 𝔽) => B (Real.sqrt (s t) • w) + t • a
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let m := J (sphereAverage u)
    let b := J ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ)
    let F := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let Y := fun t => F t - P t
    ContinuousOn Y (Icc (-1) 1) ∧ ∀ p : 𝔽, (∫ t, ⟪p, Y t⟫ ∂ν) = 0 ∧
      (∫ t, (t ^ 2 - 1 / 7) * ⟪p, Y t⟫ ∂ν) = 0 := by
  intro B a ν s Z J m b V F P Y
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  let q := fun t : ℝ => t ^ 2 - 1 / 7
  have cq : Continuous q := (continuous_id.pow 2).sub continuous_const
  have cf : ContinuousOn F (Icc (-1) 1) := (self_sc_profiles hu e f).1
  have cp : Continuous P := continuous_const.add ((continuous_const.mul cq).smul continuous_const)
  have cy : ContinuousOn Y (Icc (-1) 1) := cf.sub cp.continuousOn
  have h (i : Fin 6) : (∫ t, Y t i ∂ν) = 0 ∧ (∫ t, q t * Y t i ∂ν) = 0 := by
    obtain ⟨ci, -, -, -, hm, hb⟩ := self_fe_profiles hu e f i
    change (∫ t, F t i ∂ν) = m i at hm
    change 14 * (∫ t, (t ^ 2 - 1 / 7) * F t i ∂ν) = b i at hb
    have he (t : ℝ) : Y t i = F t i - selfLEProj ν (fun z => F z i) t := by
      simp only [Y, P, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, selfLEProj]
      rw [hm, ← hb]
      ring
    have hi := self_le_residual a ha (f := fun t => F t i) ci
    simp_rw [he]
    exact ⟨hi.1, hi.2.1⟩
  refine ⟨cy, fun p => ⟨le_mean_inner (self_xo_integrable a ha cy) (fun i => (h i).1) p, ?_⟩⟩
  have hq : Integrable (fun t => q t • Y t) ν :=
    self_xo_integrable a ha (cq.continuousOn.smul cy)
  have he := le_mean_inner hq (fun i => (h i).2) p
  simp only [real_inner_smul_right] at he
  exact he

end HarmonicMap
