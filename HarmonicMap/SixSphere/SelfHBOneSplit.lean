module

public import HarmonicMap.Defs.SelfWS
public import HarmonicMap.SixSphere.SelfHBOnePoint
public import HarmonicMap.SixSphere.SelfHBOddCorrection
public import HarmonicMap.SixSphere.SelfSCProfiles
public import HarmonicMap.SixSphere.SelfHBContinuous
public import HarmonicMap.SixSphere.SelfECProfile
public import HarmonicMap.SixSphere.SelfHBAdjusted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# The four integrated charges of (WH9)

III.4F.3 of `main.tex`. The even terms are those used in (SC3).
The odd terms are the charges on the mean and lowering
mass in the odd comparison.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))
local notation "𝓑" => (Fin 6 → 𝓛)

/-- Split the correction in the retained inequality using just one copy of (WH9). -/
theorem self_hb_one_split {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let n := e (Fin.last 6)
    let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let m := π₀ (sphereAverage u)
    let b := π₀ B₀
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 =>
      ∫ η : 𝕋, (⟪u₀ t η, f i.castSucc⟫ : ℝ) ∂σ)
    let L := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), p₀ t η⟫ : ℝ) • (η : 𝔽) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let W := fun t => WithLp.toLp 2 (fun i => (V t i - V (-t) i) / 2)
    let C := fun t => (1 / 2 : ℝ) • (L t + L (-t))
    let Y := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • C t - F t)
    let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let p := fun t => F t - P t
    let U := fun t => Y t + (1 / Real.sqrt 5) • P t
    let q₀ := fun t w => p₀ t w - w
    let D := fun t w => (1 / 2 : ℝ) • (q₀ t w + (-1 : ℝ) • q₀ (-t) w)
    let D₂ := fun z k => harmonicProj 5 2 (fun η : 𝕋 => D z η k)
    let U₂ := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (D₂ t k))
    let I := fun t => (2 + 10 * (1 - t ^ 2)) * ‖p t‖ ^ 2
    let J := fun t => (1 + 6 * (1 - t ^ 2)) * ‖W t‖ ^ 2
    selfWSOne u e f =
      ((∫ t, I t ∂ν) + 12 * (∫ t, ‖U t‖ ^ 2 ∂ν)) +
        ((∫ t, J t ∂ν) + 15 * (∫ t, ‖U₂ t‖ ^ 2 ∂ν)) := by
  intro n B₀ π₀ m b G r u₀ p₀ ν V L F W C Y P p U q₀ D D₂ U₂ I J
  have hn : ‖n‖ = 1 := e.norm_eq_one _
  obtain ⟨cf, -, cy, -⟩ := self_sc_profiles hu e f
  have cp : ContinuousOn P (Icc (-1) 1) := by unfold P; fun_prop
  have ck : ContinuousOn (fun t : ℝ => 2 + 10 * (1 - t ^ 2)) (Icc (-1) 1) := by fun_prop
  have ii : Integrable I ν := self_pair_integrable n hn (ck.mul ((cf.sub cp).norm.pow 2))
  have iu : Integrable (fun t => ‖U t‖ ^ 2) ν := self_pair_integrable n hn
    ((cy.add (cp.const_smul (1 / Real.sqrt 5))).norm.pow 2)
  have ij : Integrable J ν := (self_hb_odd_correction hu hA 0 0).1
  have c₂ : ContinuousOn D₂ (Icc (-1) 1) := (self_ec_profile hu e f (-1) 2).1
  have i₂ : Integrable (fun t => ‖U₂ t‖ ^ 2) ν := self_pair_integrable n hn
    ((self_hb_step_continuous 1 (selfModeV 2)⁻¹ c₂).norm.pow 2)
  have iA : Integrable (fun t => I t + 12 * ‖U t‖ ^ 2) ν := ii.add (iu.const_mul _)
  have iB : Integrable (fun t => J t + 15 * ‖U₂ t‖ ^ 2) ν := ij.add (i₂.const_mul _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ii (iu.const_mul 12),
    ← integral_add ij (i₂.const_mul 15), ← integral_add iA iB]
  unfold selfWSOne
  refine integral_congr_ae ?_
  filter_upwards [(self_angular_poles n hn).1] with t ht
  exact self_hb_one_point hu e f t (abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht).le))

end HarmonicMap
