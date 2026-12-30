module

public import HarmonicMap.SixSphere.SelfWHHighRadial
public import HarmonicMap.SixSphere.SelfWHRotationIntegral
public import HarmonicMap.SixSphere.SelfCylParityIntegral
import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAWProjection
import HarmonicMap.SixSphere.SelfWDTailContinuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Higher weak costs after the rotation estimate

III.4E.2 of `main.tex`. Use the signed high diagonal
of (4C.2). Express the remaining cost at degree two with the
same parity components as in (WH12).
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

private theorem wh_high_change {A B C D F G J N P X : ℝ}
    (h : A + B + 15.15 * C + D ≤ F + G + J + N)
    (hp : P ≤ (13 + 2.15) * C) (hx : X = G) :
    A + B + P + D ≤ F + X + J + N := by
  linarith only [h, hp, hx]

/-- Integrated high costs with the signed variance term of (4C.2). -/
theorem self_wh_high_total {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    let y₀ := fun z (w : 𝔽) => (⟪U z w, f (Fin.last 6)⟫ : ℝ)
    let E := fun z => harmonicProj 5 2 (fun η : 𝕋 => (y₀ z η + y₀ (-z) (-(η : 𝔽))) / 2)
    let O := fun z => harmonicProj 5 2 (fun η : 𝕋 => (y₀ z η - y₀ (-z) (-(η : 𝔽))) / 2)
    let Q₂ := fun z => Q z ^ 2 / 8 * (‖E z‖ ^ 2 + ‖O z‖ ^ 2)
    let D₃ := fun z => (selfWRSixD β Y (z ^ 2) + 2.625 + 2.15) * H 3 z -
      2 * α * z * selfWRFourC β Y (z ^ 2) * ((H 3 z - H 3 (-z)) / 4)
    P + R ≤ 1 - 1.63 * α ^ 2 →
    Integrable T₀ ν ∧ Integrable K₀ ν ∧ Integrable S ν ∧ Integrable Q₂ ν ∧ Integrable D₃ ν ∧
    |∫ z, T₀ z ∂ν| + |∫ z, K₀ z ∂ν| + (∫ z, D₃ z ∂ν) +
      (16.85 * (∫ z, v 3 z ∂ν) + 27.5 * (∫ z, v 4 z ∂ν) + 45 * (∫ z, H 5 z ∂ν)) ≤
      (∫ z, S z ∂ν) + (∫ z, Q₂ z ∂ν) + 82 * (∫ z, v 3 z ∂ν) + ∑' i, ∫ z, W i z ∂ν := by
  intro B a r U p g D V Z A C T M S ν P R j w Q c y J K v H δ W T₀ K₀ y₀ E O Q₂ D₃ h
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨it, ik, is, iq, hb⟩ := self_wh_high_radial hu e f b m β Y α hl h
  have hQ (z) : Q (-z) ^ 2 / 8 = Q z ^ 2 / 8 := by unfold Q; rw [neg_sq]
  obtain ⟨iq', he⟩ := self_cyl_parity_integral hu e f 2 (fun z => Q z ^ 2 / 8) hQ iq
  have hv (n) : ContinuousOn (V n) (Icc (-1) 1) := (self_aw_projection hu e (f (Fin.last 6)) n).1
  have ch : ContinuousOn (H 3) (Icc (-1) 1) :=
    self_wd_tail_continuous (self_aw_coordinates hu e f).1 hv 2
  have cn : ContinuousOn (fun z => H 3 (-z)) (Icc (-1) 1) :=
    ch.comp continuousOn_id.neg fun _ hz => ⟨neg_le_neg hz.2, neg_le.mp hz.1⟩
  have cd : Continuous (fun z : ℝ => selfWRSixD β Y (z ^ 2)) := by
    unfold selfWRSixD
    fun_prop
  have cc : Continuous (fun z : ℝ => selfWRFourC β Y (z ^ 2)) := by
    unfold selfWRFourC selfWRFourB
    fun_prop
  have id₃ : Integrable D₃ ν := by
    apply self_pair_integrable a ha
    exact (((cd.continuousOn.add continuousOn_const).add continuousOn_const).mul ch).sub
      (((continuousOn_const.mul continuousOn_id).mul cc.continuousOn).mul
        ((ch.sub cn).div_const _))
  have hp : 0 ≤ P := by unfold P; positivity
  have hr : R ≤ 1 - 1.63 * α ^ 2 := (le_add_of_nonneg_left hp).trans h
  have hd := self_wh_rotation_integral a ha ch
    (fun z => tsum_nonneg fun _ => sq_nonneg _) β Y α hr hl
  exact ⟨it, ik, is, iq', id₃, wh_high_change hb hd he⟩

end HarmonicMap
