module

public import HarmonicMap.SixSphere.SelfWHLowRadial
public import HarmonicMap.SixSphere.SelfWHLowContinuous
public import HarmonicMap.SixSphere.SelfWDParityContinuous
import Mathlib.Tactic.FunProp

/-!
# The first mixed term for a smooth link

III.4F.3 of `main.tex`. Apply the signed estimate to the two
degree-step contractions. The shifted strong moment is m.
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

/-- The low angular summand of (4C.4), with the two shifts from (WH6). -/
theorem self_wh_low_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b m : 𝔽) (β Y α : ℝ) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (I (r z • w) + z • a)
    let p := fun z w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U z w, f i.castSucc⟫ : ℝ))
    let g := fun z i (η : 𝕋) => p z η i - (η : 𝔽) i
    let D := fun n i z => harmonicProj 5 n (g z i)
    let V := fun n z => harmonicProj 5 n (fun η : 𝕋 => ⟪U z η, f (Fin.last 6)⟫)
    let Z := fun n j z => ∑ k, degreeStep 5 (n + 1) k (D j k z)
    let y := fun z w => (⟪U z w, f (Fin.last 6)⟫ : ℝ)
    let E := fun z => harmonicProj 5 1 (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun z => harmonicProj 5 1 (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let A := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let W := fun z : ℝ => A m + (2.625 * z ^ 2 - 0.575) • A b
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun z : ℝ => z ^ 2
    let s := fun z => 1 - x z
    let C := fun i z => selfAWC i β Y (x z) - α * z * selfAWU i (x z)
    let R := selfWRSixR β Y
    let f₀ := fun z => Real.sqrt 6 • ((2 : ℝ)⁻¹ • (Z 0 0 z + Z 0 0 (-z)) - W z)
    let g₀ := fun z => Real.sqrt 6 • ((2 : ℝ)⁻¹ • (Z 0 0 z - Z 0 0 (-z)))
    let U₀ := fun z => (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z 0 2 z + Z 0 2 (-z)) + W z)
    let T := fun z => (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z 0 2 z - Z 0 2 (-z)))
    let J := fun z => (10 * s z + 2) * ‖f₀ z‖ ^ 2 + (6 * s z + 1) * ‖g₀ z‖ ^ 2 +
      12 * ‖U₀ z‖ ^ 2 + 15 * ‖T z‖ ^ 2
    let M := fun z => 2 * r z * (C 0 z * ⟪Z 0 0 z, V 1 z⟫ + C 6 z * ⟪Z 0 2 z, V 1 z⟫)
    let N := fun z => selfWRSixD β Y (x z) * (‖E z‖ ^ 2 + ‖O z‖ ^ 2) -
      2 * (α * z) * selfWRFourC β Y (x z) * ⟪E z, O z⟫
    let L := fun z => 2 * (α * z) * r z * (selfAWU 6 (x z) - selfAWU 0 (x z)) * ⟪E z, W z⟫ +
      2 * r z * (selfAWC 0 β Y (x z) - selfAWC 6 β Y (x z)) * ⟪O z, W z⟫
    let K := fun z => selfWHTenD false (x z) R (α ^ 2) * ‖E z‖ ^ 2 +
      selfWHTenD true (x z) R (α ^ 2) * ‖O z‖ ^ 2 +
      2 * selfWHTenK (x z) R (α ^ 2) * ‖E z‖ * ‖O z‖
    Integrable J ν ∧ Integrable M ν ∧ Integrable N ν ∧ Integrable L ν ∧ Integrable K ν ∧
    (∫ z, N z ∂ν) - (∫ z, M z ∂ν) + (∫ z, L z ∂ν) ≤ (∫ z, J z ∂ν) + ∫ z, K z ∂ν := by
  intro I a r U p g D V Z y E O A W ν x s C R f₀ g₀ U₀ T J M N L K
  obtain ⟨hd, hz, hv⟩ := self_wh_low_continuous hu e f
  obtain ⟨he, ho, hp⟩ := self_wd_parity_continuous hu e f 1
  have hw : Continuous W := by unfold W; fun_prop
  refine self_wh_low_radial a (e.norm_eq_one _) β Y α hd hz hv hw.continuousOn he ho ?_
  intro z h
  simpa only [pow_one, neg_one_smul, sub_neg_eq_add, ← sub_eq_add_neg, one_div] using hp z h

end HarmonicMap
