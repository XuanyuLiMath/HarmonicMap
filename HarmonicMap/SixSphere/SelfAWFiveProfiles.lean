module

public import HarmonicMap.SixSphere.SelfAWFiveSlice
public import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith

/-!
# Integrating the weak part of the translation terms

III.4C.2, (4C.5) of `main.tex`. The angular mean term is kept
separate for the comparison of the two averages in Chapter 4D.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- The two angular terms of (4C.5) and the weak average for the next comparison. -/
theorem self_aw_five_profiles (a : 𝔼) (ha : ‖a‖ = 1)
    {y : ℝ → 𝕋 → ℝ} {p : ℝ → 𝕋 → 𝔽}
    (hy : ContinuousOn y.uncurry 𝕂) (hp : ContinuousOn p.uncurry 𝕂)
    (j : 𝔽) {c d : ℝ → ℝ} (hc : ContinuousOn c (Icc (-1) 1)) (hd : ContinuousOn d (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := fun z => ∫ η, y z η ∂σ
    let F := fun z => ∫ η, p z η ∂σ
    let g := fun η : 𝕋 => (⟪(η : 𝔽), j⟫ : ℝ)
    let J := fun z => c z * Y z * ⟪F z, j⟫
    let K := fun z => c z * (∫ η, (y z η - Y z) * ⟪p z η, j⟫ ∂σ)
    let L := fun z => d z * ⟪harmonicProj 5 1 g, harmonicProj 5 1 (y z)⟫
    Integrable J ν ∧ Integrable K ν ∧ Integrable L ν ∧
      (∫ z, ∫ η, c z * y z η * ⟪p z η, j⟫ + d z * g η * y z η ∂σ ∂ν) =
        (∫ z, J z ∂ν) + (∫ z, K z ∂ν) + ∫ z, L z ∂ν := by
  intro ν Y F g J K L
  have hY : ContinuousOn Y (Icc (-1) 1) := self_aw_mean hy
  have hF : ContinuousOn F (Icc (-1) 1) := self_aw_mean hp
  have hj : Integrable J ν := self_pair_integrable a ha
    ((hc.mul hY).mul (hF.inner (𝕜 := ℝ) (continuousOn_const (c := j))))
  have h₀ : ContinuousOn (fun q : ℝ × 𝕋 => Y q.1) 𝕂 :=
    hY.comp continuous_fst.continuousOn fun _ h => h.1
  have hk : Integrable K ν := self_pair_integrable a ha
    (hc.mul (self_aw_mean (g := fun z η => (y z η - Y z) * ⟪p z η, j⟫)
      ((hy.sub h₀).mul (hp.inner (𝕜 := ℝ) (continuousOn_const (c := j))))))
  have ht : ∀ᵐ z ∂ν, z ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [(self_angular_poles a ha).1] with z hz
    exact ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
  have hl : Integrable L ν := by
    have cg : Continuous (fun q : ℝ × 𝕋 => g q.2) :=
      (continuous_subtype_val.comp continuous_snd).inner (𝕜 := ℝ) continuous_const
    have cm := self_aw_mean (g := fun z η => g η * y z η) (cg.continuousOn.mul hy)
    refine (self_pair_integrable a ha (hd.mul cm)).congr ?_
    filter_upwards [ht] with z hz
    exact congrArg (d z * ·) (self_aw_five_first (y z) (self_aw_slice hy hz) j).1
  refine ⟨hj, hk, hl, ?_⟩
  have hi : Integrable (fun z => J z + K z) ν := hj.add hk
  rw [← integral_add hj hk, ← integral_add hi hl]
  apply integral_congr_ae
  filter_upwards [ht] with z hz
  exact self_aw_five_slice (y z) (p z) (self_aw_slice hy hz) (self_aw_slice hp hz) j (c z) (d z)

end HarmonicMap
