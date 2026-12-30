module

public import HarmonicMap.SixSphere.SelfWZDiagonal
public import HarmonicMap.SixSphere.SelfWDParityContinuous
import HarmonicMap.SixSphere.SelfWHOneIntegrable

/-!
# The first diagonal summand for a smooth link

III.4G.4 of `main.tex`. Restore the degree-one summand of (4C.2)
using the same weak profile and conformal derivative as in (WH4).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼

/-- The first angular energy less its parity costs equals the first diagonal integral. -/
theorem self_wz_diagonal_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (β Y α : ℝ) :
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let n := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let y := fun z η => (⟪u₀ z η, f (Fin.last 6)⟫ : ℝ)
    let V := fun z => harmonicProj 5 1 (fun η : 𝕋 => y z η)
    let E := fun z => harmonicProj 5 1 (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun z => harmonicProj 5 1 (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let N := fun z => selfWRSixD β Y (z ^ 2) * (‖E z‖ ^ 2 + ‖O z‖ ^ 2) -
      2 * (α * z) * selfWRFourC β Y (z ^ 2) * ⟪E z, O z⟫
    let V₁ := fun z => harmonicProj 5 1 (fun η : 𝕋 =>
      (⟪conformalField u n (G (r z • (η : 𝔽)) + z • n), f (Fin.last 6)⟫ : ℝ))
    let R₁ := fun z => selfWHOneForm z ‖V₁ z‖ ‖V z‖
    let X₁ := ∫ z, ‖E z‖ ^ 2 ∂ν
    let Y₁ := ∫ z, ‖O z‖ ^ 2 ∂ν
    let s := fun z : ℝ => 1 - z ^ 2
    let B := fun z => selfWRBc + 1.14 * s z
    let A := fun z : ℝ =>
      5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) + 1.14 * (1 - 7 * z ^ 2)
    let W := fun z : ℝ => selfWRSixD β Y (z ^ 2)
    let C := fun z : ℝ => selfWRFourC β Y (z ^ 2)
    let k := fun z => 2 * α * z * C z
    let T := fun z => (B z + selfWRSigma / s z) * ‖V₁ z‖ ^ 2 +
      (selfWRPotential z + 5 * (A z + selfWRSigma / s z) - W z - 2.625 - 2.15) * ‖V z‖ ^ 2 +
      k z * ⟪E z, O z⟫
    (∫ z, R₁ z ∂ν) - ((∫ z, N z ∂ν) + (2.625 + 2.15) * (X₁ + Y₁)) = ∫ z, T z ∂ν := by
  intro G n ν r u₀ y V E O N V₁ R₁ X₁ Y₁ s B A W C k T
  have hn : ‖n‖ = 1 := e.norm_eq_one _
  obtain ⟨hv, hd, -⟩ := self_aw_projection hu e (f (Fin.last 6)) 1
  obtain ⟨he, ho, hp⟩ := self_wd_parity_continuous hu e f 1
  have hi : Integrable R₁ ν := (self_wh_one_integrable n hn hv hd).1
  refine self_wz_diagonal n hn β Y α (D := V₁) hv he ho ?_ hi
  intro z h
  simpa only [pow_one, neg_one_smul, sub_neg_eq_add, ← sub_eq_add_neg, one_div] using hp z h

end HarmonicMap
