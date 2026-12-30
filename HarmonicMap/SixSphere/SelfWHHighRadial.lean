module

public import HarmonicMap.SixSphere.SelfWHHighIntegrate
public import HarmonicMap.SixSphere.SelfWHHighUpper
public import HarmonicMap.SixSphere.SelfWHStrongIntegral
public import HarmonicMap.SixSphere.SelfWHVectorIntegral
public import HarmonicMap.SixSphere.SelfCylTailFour
import HarmonicMap.SixSphere.SelfAWProjection
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp

/-!
# High interactions in the integrated angular form

III.4E.2 of `main.tex`. The two absolute values leave the
low interactions of (4C.4) and (4C.5) available with their signs.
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

/-- Estimate the high pairings with the stronger charge on the second weak degree. -/
theorem self_wh_high_radial {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b m : 𝔽) (β Y α : ℝ) (hl : α ^ 2 ≤ 0.10) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (B (r z • w) + z • a)
    let p := fun z w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U z w, f i.castSucc⟫ : ℝ))
    let g := fun z i (η : 𝕋) => p z η i - (η : 𝔽) i
    let D := fun n i z => harmonicProj 5 n (g z i)
    let V := fun n z => harmonicProj 5 n (fun η : 𝕋 => ⟪U z η, f (Fin.last 6)⟫)
    let Z := fun n j z => ∑ k, degreeStep 5 (n + 1) k (D j k z)
    let A := fun n z => (selfModeU n)⁻¹ • Z n n z
    let C := fun i (z : ℝ) => selfAWC i β Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let T := fun (n : ℕ) z => C (-(n : ℝ)) z * ⟪Z n n z, V (n + 1) z⟫ +
      C ((n : ℝ) + 6) z * ⟪Z n (n + 2) z, V (n + 1) z⟫
    let M := fun n z => ∑ i : Fin 6, ‖D n i z‖ ^ 2
    let S := fun z => 4.42 * r z * ‖A 2 z‖ ^ 2 + 5.6 * ‖A 3 z‖ ^ 2 +
      2 * M 2 z + 2 * M 3 z + 15.3 * (∑' i, M (i + 4) z)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let R := selfWRSixR β Y
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • (m + (0.2 : ℝ) • b)
    let w := fun z : ℝ => 0.69 * β - 3.5 * (Y / 10) + (z ^ 2 - 1 / 7) * (0.45 * β + 1.5 * (Y / 10))
    let Q := fun z => 62.5 * ‖j‖ * (Real.sqrt (α ^ 2 * z ^ 2) + 0.369 * Real.sqrt R)
    let c := fun z => 62.5 * (α * z - w z)
    let y := fun z (η : 𝕋) => (⟪U z η, f (Fin.last 6)⟫ : ℝ)
    let J := fun z => ∑ i : Fin 6, j i • harmonicProj 5 1 (fun η => p z η i)
    let K := fun z => c z * (∫ η, (y z η - ∫ ξ, y z ξ ∂σ) * ⟪p z η, j⟫ ∂σ)
    let v := fun n z => ‖V n z‖ ^ 2
    let H := fun k z => ∑' i, v (i + k) z
    let δ := fun n : ℕ => (n : ℝ) * (n + 4)
    let W := fun i z => 3 * δ (i + 4) * v (i + 4) z
    let T₀ := fun z => 2 * r z * (∑' n, T n z) - 2 * r z * T 0 z - 2 * r z * T 1 z
    let K₀ := fun z => K z - c z * ⟪V 1 z, J z⟫
    let Q₂ := fun z => Q z ^ 2 / 8 * v 2 z
    P + R ≤ 1 - 1.63 * α ^ 2 →
    Integrable T₀ ν ∧ Integrable K₀ ν ∧ Integrable S ν ∧ Integrable Q₂ ν ∧
    |∫ z, T₀ z ∂ν| + |∫ z, K₀ z ∂ν| + 15.15 * (∫ z, H 3 z ∂ν) +
      (16.85 * (∫ z, v 3 z ∂ν) + 27.5 * (∫ z, v 4 z ∂ν) + 45 * (∫ z, H 5 z ∂ν)) ≤
      (∫ z, S z ∂ν) + (∫ z, Q₂ z ∂ν) + 82 * (∫ z, v 3 z ∂ν) + ∑' i, ∫ z, W i z ∂ν := by
  intro B a r U p g D V Z A C T M S ν P R j w Q c y J K v H δ W T₀ K₀ Q₂ h
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cc : Continuous c := by unfold c w; fun_prop
  have cq : Continuous (fun z => Q z ^ 2 / 8) := by unfold Q; fun_prop
  have cv (n) : ContinuousOn (v n) (Icc (-1) 1) :=
    (self_aw_projection hu e (f (Fin.last 6)) n).1.norm.pow 2
  have iv (n) : Integrable (v n) ν := self_pair_integrable a ha (cv n)
  have iq : Integrable Q₂ ν := self_pair_integrable a ha (cq.continuousOn.mul (cv 2))
  obtain ⟨is, it, it'⟩ := self_wh_strong_integral hu e f β Y α
  obtain ⟨ik, ij⟩ := self_wh_vector_integral hu e f j cc
  have iT : Integrable T₀ ν := (it'.sub (it 0)).sub (it 1)
  have iK : Integrable K₀ ν := ik.sub ij
  obtain ⟨ih, -⟩ := self_cyl_tail_four hu e f
  obtain ⟨iw, hw⟩ := self_wh_high_upper hu e f
  change (∑' i, ∫ z, W i z ∂ν) = ∫ z, ∑' i, W i z ∂ν at hw
  refine ⟨iT, iK, is, iq, ?_⟩
  rw [hw]
  refine self_wh_high_integrate iT iK (ih 2) (iv 3) (iv 4) (ih 4) is iq iw ?_
  filter_upwards [(self_angular_poles a ha).1] with z hz
  exact self_wh_high_link hu e f b m β Y α z hl (sub_pos.mp hz).le h

end HarmonicMap
