module

public import HarmonicMap.SixSphere.SelfWZRadial
import HarmonicMap.SixSphere.SelfWHLowContinuous
import HarmonicMap.SixSphere.SelfWDParityContinuous
import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfAWMean

/-!
# Source identity in the smooth-link frame

III.4G.4 of `main.tex`. The argument v is the shifted mean. All five terms are
integrable against the normalized height distribution.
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

/-- Restoring the two sources in (WH6) from the mean, model and rotation shifts. -/
theorem self_wz_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b v : 𝔽) (β Y α : ℝ) :
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let n := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let Λ := 5 - 2.25 * 0.68 / (1 + 0.10 / 4)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let d := fun z : ℝ => 37.5 * h + (18.5 / 7 - 38.5 * z ^ 2) * K - (3.5 + 7 * Λ) * α * z
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let X := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let y := fun z η => (⟪u₀ z η, f (Fin.last 6)⟫ : ℝ)
    let V := fun z => harmonicProj 5 1 (fun η : 𝕋 => y z η)
    let E := fun z => harmonicProj 5 1 (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun z => harmonicProj 5 1 (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let y₀ := fun z => ∫ η : 𝕋, y z η ∂σ
    let W := fun z : ℝ => X v + (2.625 * z ^ 2 - 0.575) • X b
    let T := fun z => y₀ z * ⟪V z, X (J z)⟫ +
      (62.5 * (α * z - w z) * ⟪V z, X j⟫ + 2 * r z * d z * ⟪X j, V z⟫)
    let e₀ := fun z => (y₀ z - y₀ (-z)) / 2 - α * z
    let η₀ := fun z => (y₀ z + y₀ (-z)) / 2 - selfWRSixF β Y (z ^ 2)
    let I := fun z => e₀ z * ⟪E z, X (J z)⟫ + η₀ z * ⟪O z, X (J z)⟫
    let L := fun z => 2 * (α * z) * r z * (selfAWU 6 (z ^ 2) - selfAWU 0 (z ^ 2)) * ⟪E z, W z⟫ +
      2 * r z * (selfAWC 0 β Y (z ^ 2) - selfAWC 6 β Y (z ^ 2)) * ⟪O z, W z⟫
    let B := fun (p : ℝ → 𝓗) z => (⟪p z, X b⟫ : ℝ)
    let U := fun (p : ℝ → 𝓗) z => (⟪p z, X v⟫ : ℝ)
    let P := fun p z => U p z + (2.625 * z ^ 2 - 0.575) * B p z
    let Q := fun p z => 0.74 * B p z - 4.25 * U p z
    let H := fun p z => selfWJCoeffB (r z) * B p z + selfWJCoeffV (r z) * U p z
    let A := fun z => α * z * (H E z +
      2 * r z * (selfAWU 6 (z ^ 2) - selfAWU 0 (z ^ 2)) * P E z +
      (62.5 - (7 + 14 * Λ) * r z) * Q E z)
    let D := fun z => H O z * selfWRSixF β Y (z ^ 2) +
      2 * r z * (selfAWC 0 β Y (z ^ 2) - selfAWC 6 β Y (z ^ 2)) * P O z +
      selfWHSixL (r z) h K * Q O z
    Integrable T ν ∧ Integrable L ν ∧ Integrable I ν ∧ Integrable A ν ∧ Integrable D ν ∧
    (∫ z, T z ∂ν) + (∫ z, L z ∂ν) = (∫ z, I z ∂ν) + (∫ z, A z ∂ν) + ∫ z, D z ∂ν := by
  intro G n ν r h K Λ w d j J X u₀ y V E O y₀ W T e₀ η₀ I L B U P Q H A D
  have cv : ContinuousOn V (Icc (-1) 1) := (self_wh_low_continuous hu e f).2.2
  obtain ⟨ce, co, hpar⟩ := self_wd_parity_continuous hu e f 1
  have cy : ContinuousOn y₀ (Icc (-1) 1) := self_aw_mean (self_aw_four_profiles hu e f).2.1
  refine self_wz_radial n (e.norm_eq_one _) b v β Y α cy cv ce co ?_
  intro z hz
  simpa only [pow_one, neg_one_smul, sub_neg_eq_add, ← sub_eq_add_neg, one_div] using hpar z hz

end HarmonicMap
