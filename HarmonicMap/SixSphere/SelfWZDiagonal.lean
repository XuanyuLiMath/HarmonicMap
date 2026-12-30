module

public import HarmonicMap.SixSphere.SelfWZParity
public import HarmonicMap.Defs.SelfWHForm
public import HarmonicMap.Defs.SelfWRSix
public import HarmonicMap.Defs.SelfWRFour
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Degree-one diagonal in the full angular sum

III.4G.4 of `main.tex`. The signed part uses the original two parity projections.
Only the potential is averaged at opposite heights.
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

/-- The diagonal in (4C.2) at n = 1 with the two constant fees restored. -/
theorem self_wz_diagonal (n : 𝔼) (hn : ‖n‖ = 1) (β Y α : ℝ)
    {V E O D : ℝ → 𝓗} (hv : ContinuousOn V (Icc (-1) 1))
    (he : ContinuousOn E (Icc (-1) 1)) (ho : ContinuousOn O (Icc (-1) 1))
    (hp : ∀ z ∈ Icc (-1 : ℝ) 1, E z = (2 : ℝ)⁻¹ • (V z - V (-z)) ∧
      O z = (2 : ℝ)⁻¹ • (V z + V (-z))) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let s := fun z : ℝ => 1 - z ^ 2
    let B := fun z => selfWRBc + 1.14 * s z
    let A := fun z : ℝ => 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * z ^ 2)
    let W := fun z : ℝ => selfWRSixD β Y (z ^ 2)
    let C := fun z : ℝ => selfWRFourC β Y (z ^ 2)
    let R := fun z => selfWHOneForm z ‖D z‖ ‖V z‖
    let N := fun z => W z * (‖E z‖ ^ 2 + ‖O z‖ ^ 2) - 2 * (α * z) * C z * ⟪E z, O z⟫
    let T := fun z => (B z + selfWRSigma / s z) * ‖D z‖ ^ 2 +
      (selfWRPotential z + 5 * (A z + selfWRSigma / s z) - W z - 2.625 - 2.15) * ‖V z‖ ^ 2 +
      2 * α * z * C z * ⟪E z, O z⟫
    Integrable R ν →
    (∫ z, R z ∂ν) - ((∫ z, N z ∂ν) +
      (2.625 + 2.15) * ((∫ z, ‖E z‖ ^ 2 ∂ν) + ∫ z, ‖O z‖ ^ 2 ∂ν)) = ∫ z, T z ∂ν := by
  intro ν s B A W C R N T iR
  have hw : Continuous (selfWRSixD β Y) := by unfold selfWRSixD; fun_prop
  have h := self_wz_parity n hn hv he ho hp hw (2.625 + 2.15)
  let L := fun z => 2 * (α * z) * C z * ⟪E z, O z⟫
  have iL : Integrable L ν := by
    apply self_pair_integrable n hn
    unfold L C selfWRFourC selfWRFourB
    fun_prop
  have iP : Integrable (fun z => W z * (‖E z‖ ^ 2 + ‖O z‖ ^ 2)) ν := by
    apply self_pair_integrable n hn
    unfold W
    fun_prop
  have iV : Integrable (fun z => (W z + (2.625 + 2.15)) * ‖V z‖ ^ 2) ν := by
    apply self_pair_integrable n hn
    unfold W
    fun_prop
  have heq (a b c d : ℝ) : a - (b - c + d) = a + c - (b + d) := by ring
  unfold N
  rw [integral_sub iP iL, heq, h,
    ← integral_add iR iL, ← integral_sub (show Integrable (fun z => R z + L z) ν from iR.add iL) iV]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  unfold R selfWHOneForm L T A B s
  dsimp only
  ring

end HarmonicMap
