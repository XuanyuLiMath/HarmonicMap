module

public import HarmonicMap.SixSphere.SelfCylMeanParity
public import HarmonicMap.SixSphere.SelfCylZonalLow
import HarmonicMap.SixSphere.SelfWRLow
import HarmonicMap.SixSphere.SelfWRRegular
import HarmonicMap.SixSphere.SelfWRMean

/-!
# The even angular mean beyond degree two

III.2A.1 and III.4E.3 of `main.tex`. The residual is precisely η
from III.4A.2, in the same normalization as the weak radial bound.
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
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Subtracting the zonal degrees zero and two leaves the squared norm of η. -/
theorem self_cyl_eta {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let E := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Z := fun j => (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, a'⟫ ∂μ) ^ 2
    let F := fun z => ∫ η : 𝕋, y z η ∂σ
    let p := fun z => (F z + F (-z)) / 2
    let m := ⟪sphereAverage u, a'⟫
    let B := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let b := ⟪B, a'⟫
    let η := fun z => p z - (m + 21 / 8 * (z ^ 2 - 1 / 7) * b)
    (∫ z, ‖E 0 z‖ ^ 2 ∂ν) - Z 0 - Z 2 = ∫ z, η z ^ 2 ∂ν := by
  intro I a a' ρ y E ν Z F p m B b η
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hf : ContinuousOn F (Icc (-1) 1) := (self_wr_regular hu e f).1
  have hp : ContinuousOn p (Icc (-1) 1) := by
    have hn : MapsTo (fun z : ℝ => -z) (Icc (-1) 1) (Icc (-1) 1) :=
      fun z hz => ⟨neg_le_neg hz.2, neg_le.mp hz.1⟩
    exact (hf.add (hf.comp continuousOn_id.neg hn)).div_const 2
  obtain ⟨-, hm, hb⟩ := self_wr_mean hu hA hf
  change (∫ t, p t ∂ν) = m at hm
  change 14 * (∫ t, (t ^ 2 - 1 / 7) * p t ∂ν) = b at hb
  obtain ⟨h₀, -, h₂, h⟩ := self_wr_low a ha hp
  rw [h₀, h₂, hm, hb] at h
  have he : (∫ z, ‖E 0 z‖ ^ 2 ∂ν) = ∫ z, p z ^ 2 ∂ν := (self_cyl_mean_parity hu e f).2
  obtain ⟨hz, hz'⟩ := self_cyl_zonal_low hu a a'
  change Z 0 = m ^ 2 at hz
  change Z 2 = 3 / 16 * b ^ 2 at hz'
  rw [he, hz, hz', sub_sub]
  exact h.symm

end HarmonicMap
