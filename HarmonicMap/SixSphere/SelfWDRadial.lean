module

public import HarmonicMap.SixSphere.SelfWDLink
public import HarmonicMap.SixSphere.SelfWDReflectIntegral
public import HarmonicMap.SixSphere.SelfWDWeightedIntegral
public import HarmonicMap.SixSphere.SelfWDParityContinuous
public import HarmonicMap.SixSphere.SelfWDSeriesIntegral
public import HarmonicMap.SixSphere.SelfWDCostIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The integrated adjacent interactions

III.4E.2–4 of `main.tex`. Keep the degree-zero pair separate.
The estimate includes the mixed charge on weak degree two,
the weak part of (4C.7), and the signed rotation.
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

private theorem wd_move {a b c d e w : ℝ} (h : a + b + c - d + e ≤ w) :
    a + (b + c - d + e) ≤ w := by
  linarith only [h]

/-- The integrated (WH12) estimate for smooth link slices, including all higher pairs. -/
theorem self_wd_radial {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (m b : 𝔽) (β Y α p : ℝ)
    (hl : α ^ 2 ≤ 0.10) (hp : p ^ 2 ≤ 1) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let J := fun t => selfWJCoeffB (ρ t) • b + selfWJCoeffV (ρ t) • v
    let S := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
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
    let V := fun n t => harmonicProj 5 n (fun η : 𝕋 => y t η)
    let T := fun t => 1 / 2 * (∫ η : 𝕋, ⟪(η : 𝔽), J t⟫ * y t η ^ 2 ∂σ) -
      ⟪sphereMul 5 (J t) (V 0 t), V 1 t⟫
    let H := fun t => (27.5 + 34 * τ) * ‖V 4 t‖ ^ 2 +
      (45 + 34 * τ) * (∑' i, ‖V (i + 5) t‖ ^ 2)
    let A := fun z => ρ z * ((qE z + 37 * p ^ 2) * ‖E 2 z‖ ^ 2 +
      (qO z + 52 * p ^ 2) * ‖O 2 z‖ ^ 2)
    let M := fun z => ‖E 2 z‖ ^ 2 + ‖O 2 z‖ ^ 2
    let L := fun z => A z + (D z + 2.625 + 2.15) * M z -
      2 * α * z * C z * ⟪E 2 z, O 2 z⟫ + Z z * M z
    let U := fun z => selfWDHO (x z) τ * ‖E 1 z‖ ^ 2 + selfWDHE (x z) * ‖O 1 z‖ ^ 2 +
      (22.49 + 53.31 * (1 - x z) + 9.34 / (1 - x z) - 14 * ρ z) * M z + 36 * ‖O 2 z‖ ^ 2 +
      τ * ((12 / ρ z ^ 2 - 11.26) * ‖E 2 z‖ ^ 2 + (8 / ρ z ^ 2 - 2) * ‖O 2 z‖ ^ 2) +
      (16.85 + 36 * τ) * ‖E 3 z‖ ^ 2 + (16.85 + 14 * τ) * ‖O 3 z‖ ^ 2
    S + R ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α ^ 2 →
    Integrable T ν ∧ Integrable L ν ∧ Integrable U ν ∧ Integrable H ν ∧
      |∫ z, T z ∂ν| + (∫ z, L z ∂ν) ≤ (∫ z, U z ∂ν) + ∫ z, H z ∂ν := by
  intro I a a' ρ y v j J S τ ν x R l D C qE qO Q Z E O V T H A M L U hb
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hs : 0 ≤ τ := by unfold τ; positivity
  have ce (n) : ContinuousOn (E n) (Icc (-1) 1) := (self_wd_parity_continuous hu e f n).1
  have co (n) : ContinuousOn (O n) (Icc (-1) 1) := (self_wd_parity_continuous hu e f n).2.1
  have ht : Integrable T ν ∧ Integrable H ν := self_wd_series_integral hu e f m b
  have hL : Integrable L ν := self_wd_cost_integral a ha β Y α p ‖j‖ (ce 2) (co 2)
  have hU : Integrable U ν :=
    self_wd_weighted_integral a ha hs (E := fun n z => ‖E n z‖ ^ 2) (O := fun n z => ‖O n z‖ ^ 2)
      (fun n => (ce n).norm.pow 2) (fun n => (co n).norm.pow 2)
  refine ⟨ht.1, hL, hU, ht.2, self_wd_reflect_integral a ht.1 ht.2 hL hU ?_⟩
  filter_upwards [(self_angular_poles a ha).1] with z hz
  exact wd_move (self_wd_link hu e f m b β Y α z p (sub_pos.mp hz) hl hp hb)

end HarmonicMap
