module

public import HarmonicMap.Defs.RoundHarmonics
public import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAWMean
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The two retained even mean residuals

III.4G.4 and III.5H of `main.tex`. The change of variables from the
shifted mean in (XO) to the ordinary mean in (SC3) preserves both costs.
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

/-- The weighted and ordinary even residuals in the two mean conventions. -/
theorem self_hj_mean_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (s t) • (η : 𝔽)) + t • a
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η, (⟪u (X t η), f i.castSucc⟫ : ℝ) ∂σ)
    let F := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let P := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
    let m := P (sphereAverage u)
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let bs := P b
    let w := m + (0.2 : ℝ) • bs
    let Fs := fun t => ∫ η, P (u (X t η)) ∂σ
    let Us := fun z => (2 : ℝ)⁻¹ • (Fs z + Fs (-z))
    let Db := fun z : ℝ => (1 - z ^ 2)⁻¹ - 1.45
    let ηs := fun z => Us z - (Db z • bs + w)
    let Δ := ∫ z, (1 - z ^ 2) * ‖ηs z‖ ^ 2 ∂ν
    let fs := fun z => Us z - ((2.625 * z ^ 2 - 0.575) • bs + w)
    let p := fun t => F t - (m + (21 / 8 * (t ^ 2 - 1 / 7)) • bs)
    Δ = (∫ t, s t * ‖F t - (m + ((s t)⁻¹ - 5 / 4) • bs)‖ ^ 2 ∂ν) ∧
      (∫ t, ‖fs t‖ ^ 2 ∂ν) = ∫ t, ‖p t‖ ^ 2 ∂ν := by
  intro B a ν s X V F P m b bs w Fs Us Db ηs Δ fs p
  have hV (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : Fs t = V t := by
    let q := fun z η => P (u (X z η))
    have cp : Continuous (q t) := self_aw_slice (g := q) (self_aw_coordinates hu e f).2 ht
    have hi : Integrable (q t) σ := integrable_sphere_of_continuous 5 _ cp
    ext i
    unfold Fs
    rw [eval_integral_piLp hi.eval_piLp]
  have hF : Us =ᵐ[ν] F := by
    filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t ht
    have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
    have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht'.2, neg_le.mp ht'.1⟩
    unfold Us
    rw [hV t ht', hV (-t) hn]
    ext i
    change (2 : ℝ)⁻¹ * (V t i + V (-t) i) = (V t i + V (-t) i) / 2
    ring
  constructor
  · refine integral_congr_ae ?_
    filter_upwards [hF] with t ht
    have h : Db t • bs + w = m + ((s t)⁻¹ - 5 / 4) • bs := by
      unfold Db w s
      module
    unfold ηs
    rw [ht, h]
  · refine integral_congr_ae ?_
    filter_upwards [hF] with t ht
    have h : (2.625 * t ^ 2 - 0.575) • bs + w = m + (21 / 8 * (t ^ 2 - 1 / 7)) • bs := by
      unfold w
      module
    unfold fs p
    rw [ht, h]

end HarmonicMap
