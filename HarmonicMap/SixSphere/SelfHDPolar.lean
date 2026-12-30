module

public import HarmonicMap.SixSphere.SelfHDTrialLink
public import HarmonicMap.SixSphere.SelfHDInteractionLink
public import HarmonicMap.SixSphere.SelfHDParity
public import HarmonicMap.SixSphere.SelfHDReflect
public import HarmonicMap.SixSphere.SelfAngularReflect
import Mathlib.Tactic.Linarith

/-!
# Restoring the original trial and adjacent integrals

III.4G.4 and III.5B of `main.tex`. The mixed terms cancel in
the sum over reflected heights. The weighted derivative has reversed parity.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)

/-- Sum both parities before integrating. This recovers the two original strong terms. -/
theorem self_hd_polar {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let p := fun t w => P (u (Z t w))
    let q := fun t w => p t w - w
    let d := fun t w => P (conformalField u a (Z t w))
    let b := P ((14 : ℝ) • (∫ ξ : 𝕊, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let m := P (sphereAverage u)
    let v := m + (0.2 : ℝ) • b
    let F := fun (c : ℝ) t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun (c : ℝ) t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let T := fun c t => selfHDTrial (F c t) (D c t) t + selfHDInteraction (F c t) (D c t) t b v
    Integrable (fun t => T 1 t + T (-1) t) ν ∧
      selfWSTrial u e f + selfWSAdjacent u e f = ∫ t, T 1 t + T (-1) t ∂ν := by
  intro B a r Z P p q d b m v F D ν T
  let A := fun t => selfHDTrial (q t) (d t) t
  let J := fun t => selfHDInteraction (q t) (d t) t b v
  let U := fun t => A t + J t
  let V := fun t => T 1 t + T (-1) t
  have hA : Integrable A ν ∧ selfWSTrial u e f = ∫ t, A t ∂ν := self_hd_trial_link hu e f
  have hJ : Integrable J ν ∧ selfWSAdjacent u e f = ∫ t, J t ∂ν :=
    self_hd_interaction_link hu e f
  have iU : Integrable U ν := hA.1.add hJ.1
  have hr : MeasurePreserving (fun t : ℝ => -t) ν ν := self_angular_reflect a
  have iU' : Integrable (fun t => U (-t)) ν := hr.integrable_comp_of_integrable iU
  have he : (∫ t, U (-t) ∂ν) = ∫ t, U t ∂ν :=
    hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding U
  have h : ∀ᵐ t ∂ν, 2 * V t = U t + U (-t) := by
    filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t ht
    have ht' := abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht).le)
    have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht'.2, neg_le.mp ht'.1⟩
    obtain ⟨hf, hd, -⟩ := self_hd_original hu e f t ht'
    obtain ⟨hg, he, -⟩ := self_hd_original hu e f (-t) hn
    have hf₀ : F 1 t = (1 / 2 : ℝ) • (q t + q (-t)) := by
      funext w; simp only [F, one_smul, Pi.smul_apply, Pi.add_apply]
    have hg₀ : F (-1) t = (1 / 2 : ℝ) • (q t - q (-t)) := by
      funext w; simp only [F, neg_one_smul, ← sub_eq_add_neg, Pi.smul_apply, Pi.sub_apply]
    have hd₀ : D 1 t = (1 / 2 : ℝ) • (d t - d (-t)) := by
      funext w; simp only [D, one_smul, Pi.smul_apply, Pi.sub_apply]
    have he₀ : D (-1) t = (1 / 2 : ℝ) • (d t + d (-t)) := by
      funext w; simp only [D, neg_one_smul, sub_neg_eq_add, Pi.smul_apply, Pi.add_apply]
    have ha : (A t + A (-t)) / 2 = selfHDTrial (F 1 t) (D 1 t) t +
        selfHDTrial (F (-1) t) (D (-1) t) t := by
      rw [hf₀, hg₀, hd₀, he₀]
      exact self_hd_parity hf hg hd he t
    have hj : (J t + J (-t)) / 2 = selfHDInteraction (F 1 t) (D 1 t) t b v +
        selfHDInteraction (F (-1) t) (D (-1) t) t b v := by
      rw [hf₀, hg₀, hd₀, he₀]
      exact self_hd_reflect hf hg hd he t b v
    unfold V T U
    linarith only [ha, hj]
  obtain ⟨iV, hV⟩ := self_pair_mean iU iU' rfl he h
  refine ⟨iV, ?_⟩
  rw [hA.2, hJ.2, ← integral_add hA.1 hJ.1]
  exact hV.symm

end HarmonicMap
