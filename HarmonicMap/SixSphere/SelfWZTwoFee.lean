module

public import HarmonicMap.SixSphere.SelfWDParityContinuous
public import HarmonicMap.Defs.SelfWRSix
public import HarmonicMap.Defs.SelfWRFour
import HarmonicMap.SixSphere.SelfCylParityIntegral
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp

/-!
# The degree-two rotation cost

III.4G.4 of `main.tex`, (4C.2). The diagonal weight is even in height.
The mixed term is unchanged when the diagonal mass is split by parity.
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

/-- Replacing the degree-two mass by the sum of the parity masses preserves the cost. -/
theorem self_wz_two_fee {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (β Y α : ℝ) :
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let n := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let y := fun z η => (⟪u₀ z η, f (Fin.last 6)⟫ : ℝ)
    let V := fun z => harmonicProj 5 2 (fun η : 𝕋 => y z η)
    let E := fun z => harmonicProj 5 2 (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun z => harmonicProj 5 2 (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let A := fun z => (selfWRSixD β Y (z ^ 2) + 2.625 + 2.15) * ‖V z‖ ^ 2 -
      2 * α * z * selfWRFourC β Y (z ^ 2) * ⟪E z, O z⟫
    let B := fun z => (selfWRSixD β Y (z ^ 2) + 2.625 + 2.15) * (‖E z‖ ^ 2 + ‖O z‖ ^ 2) -
      2 * α * z * selfWRFourC β Y (z ^ 2) * ⟪E z, O z⟫
    Integrable A ν ∧ Integrable B ν ∧ (∫ z, A z ∂ν) = ∫ z, B z ∂ν := by
  intro G n ν r u₀ y V E O A B
  have hn : ‖n‖ = 1 := e.norm_eq_one _
  have hv : ContinuousOn V (Icc (-1) 1) := (self_aw_projection hu e (f (Fin.last 6)) 2).1
  have he : ContinuousOn E (Icc (-1) 1) := (self_wd_parity_continuous hu e f 2).1
  have ho : ContinuousOn O (Icc (-1) 1) := (self_wd_parity_continuous hu e f 2).2.1
  let w := fun z : ℝ => selfWRSixD β Y (z ^ 2) + 2.625 + 2.15
  let C := fun z => 2 * α * z * selfWRFourC β Y (z ^ 2) * ⟪E z, O z⟫
  have ic : Integrable C ν := by
    apply self_pair_integrable n hn
    unfold C selfWRFourC selfWRFourB
    fun_prop
  have iv : Integrable (fun z => w z * ‖V z‖ ^ 2) ν := by
    apply self_pair_integrable n hn
    unfold w selfWRSixD
    fun_prop
  have hw (z : ℝ) : w (-z) = w z := by unfold w; rw [neg_sq]
  obtain ⟨ip, h⟩ := self_cyl_parity_integral hu e f 2 w hw iv
  refine ⟨iv.sub ic, ip.sub ic, ?_⟩
  exact (integral_sub iv ic).trans
    ((congrArg (fun x : ℝ => x - ∫ z, C z ∂ν) h.symm).trans (integral_sub ip ic).symm)

end HarmonicMap
