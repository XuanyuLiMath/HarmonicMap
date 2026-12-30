module

public import HarmonicMap.SixSphere.SelfWDRadial
public import HarmonicMap.SixSphere.SelfWDFrame
public import HarmonicMap.SixSphere.SelfWJRadial
import HarmonicMap.SixSphere.SelfWZTwoFee
import Mathlib.Tactic.FunProp

/-!
# The three costs at angular degree two

III.4G.4 of `main.tex`. Separate the angular charge in (4C.7) from the
rotation and vector charges in (WH12) before combining the integrals.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼

/-- The matched degree-two cost is the sum of three integrable terms. -/
theorem self_wz_cost {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (d₀ : Fin 7 → ℝ) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, d₀ i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => d₀ i.castSucc - ρ₀)
    let p := 52 * ‖S₀‖ / 6.85
    let B := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let b := P B
    let m := P (sphereAverage u)
    let β := (⟪B, a'⟫ : ℝ)
    let Y := 10 * (⟪sphereAverage u, a'⟫ + 0.2 * β)
    let α := d₀ (Fin.last 6)
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun z : ℝ => z ^ 2
    let R := selfWRSixR β Y
    let l := α ^ 2
    let D := fun z => selfWRSixD β Y (x z)
    let C := fun z => selfWRFourC β Y (x z)
    let qE := fun z => (31 - 20 * x z + 18 * x z ^ 2 - 6.5 * x z ^ 3) * R +
      (395 - 76.5 * x z) * l * x z
    let qO := fun z => (70 - 47 * x z + 29 * x z ^ 2 - 6 * x z ^ 3) * R +
      (417 - 134.5 * x z) * l * x z
    let Q := fun z => 62.5 * ‖j‖ * (Real.sqrt (α ^ 2 * z ^ 2) + 0.369 * Real.sqrt R)
    let Z := fun z => Q z ^ 2 / 8
    let E := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let A := fun z => ρ z * ((qE z + 37 * p ^ 2) * ‖E 2 z‖ ^ 2 +
      (qO z + 52 * p ^ 2) * ‖O 2 z‖ ^ 2)
    let M := fun z => ‖E 2 z‖ ^ 2 + ‖O 2 z‖ ^ 2
    let L := fun z => A z + (D z + 2.625 + 2.15) * M z -
      2 * α * z * C z * ⟪E 2 z, O 2 z⟫ + Z z * M z
    let B₂ := fun z => (D z + 2.625 + 2.15) * M z - 2 * α * z * C z * ⟪E 2 z, O 2 z⟫
    let Q₂ := fun z => Z z * M z
    Integrable A ν ∧ Integrable B₂ ν ∧ Integrable Q₂ ν ∧
      (∫ z, L z ∂ν) = (∫ z, A z ∂ν) + (∫ z, B₂ z ∂ν) + ∫ z, Q₂ z ∂ν := by
  intro I a a' ρ y M₀ ρ₀ S₀ p B P b m β Y α v j ν x R l D C qE qO Q Z E O A M L B₂ Q₂
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have he : ContinuousOn (E 2) (Icc (-1) 1) := (self_wd_parity_continuous hu e f 2).1
  have ho : ContinuousOn (O 2) (Icc (-1) 1) := (self_wd_parity_continuous hu e f 2).2.1
  have cx : Continuous x := continuous_id.pow 2
  have cr : Continuous ρ := by unfold ρ; fun_prop
  have ce : Continuous qE := by unfold qE; fun_prop
  have co : Continuous qO := by unfold qO; fun_prop
  have cz : Continuous Z := by unfold Z Q; fun_prop
  have ia : Integrable A ν := by
    apply self_pair_integrable a ha
    unfold A
    fun_prop
  have ib : Integrable B₂ ν := (self_wz_two_fee hu e f β Y α).2.1
  have iq : Integrable Q₂ ν := self_pair_integrable a ha
    (cz.continuousOn.mul ((he.norm.pow 2).add (ho.norm.pow 2)))
  have iab : Integrable (fun z => A z + B₂ z) ν := ia.add ib
  refine ⟨ia, ib, iq, ?_⟩
  rw [← integral_add ia ib, ← integral_add iab iq]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change L z = A z + B₂ z + Q₂ z
  unfold L B₂ Q₂
  rw [add_sub_assoc]

end HarmonicMap
