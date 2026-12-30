module

public import HarmonicMap.SixSphere.SelfHDTrial
public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.SixSphere.SelfHDOriginal
public import HarmonicMap.SixSphere.SelfWSTrialStrong
public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.Defs.SelfWSStrong

/-!
# The integral of the original trial

III.4G.4 of `main.tex`. The strong trial has a continuous
angular integral even at the limiting heights.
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
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)

/-- Integrability and exact recovery of the original kinetic and angular form. -/
theorem self_hd_trial_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let n := e (Fin.last 6)
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let s := fun z : ℝ => 1 - z ^ 2
    let r := fun z => Real.sqrt (s z)
    let X := fun (z : ℝ) (η : 𝔽) => G (r z • η) + z • n
    let U := fun z η => u (X z η)
    let P := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
    let p := fun z η => P (U z η)
    let q := fun z η => p z η - η
    let d := fun z η => P (conformalField u n (X z η))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let Y := fun z => selfHDTrial (q z) (d z) z
    Integrable Y ν ∧ selfWSTrial u e f = ∫ z, Y z ∂ν := by
  intro n G s r X U P p q d ν Y
  let g := fun z η => (⟪η, p z η⟫ : ℝ)
  let v := fun z η => p z η - g z η • η
  let κ := fun z : ℝ => 1 + 0.10 * z ^ 2
  let J := fun z => s z * (5.25 * κ z ^ 2 - 4 * 0.10 * z ^ 2 * κ z + 4 * 0.10 ^ 2 * z ^ 2 * s z)
  let A := fun z : ℝ =>
    5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) + 1.14 * (1 - 7 * z ^ 2)
  let B := fun z => selfWRBc + 1.14 * s z
  let D₀ := fun z => r z * (39.6812 - 9.8865 * z ^ 2)
  let lam := fun z => 5.1 * κ z ^ 2 - 4.5 * 0.68 * κ z
  let F := conformalField u n
  let S := fun z (η : 𝕋) => B z * ‖P (F (X z η))‖ ^ 2 +
    A z * (gradNormSq (homExt (q z)) η - 5 * ‖q z η‖ ^ 2) +
    lam z * ⟪q z η, currentOperator (q z) η - (5 : ℝ) • q z η⟫ -
    D₀ z * ‖q z η‖ ^ 2 + 5.1 * J z * ‖v z η‖ ^ 2
  have he (z) (hz : z ∈ Icc (-1 : ℝ) 1) : Y z = ∫ η : 𝕋, S z η ∂σ := by
    obtain ⟨hf, hd, -⟩ := self_hd_original hu e f z hz
    exact self_hd_trial (p z) (d z) z hf hd
  constructor
  · have hs : ContinuousOn (fun z => ∫ η : 𝕋, S z η ∂σ) (Icc (-1) 1) :=
      self_aw_mean (g := S) (self_ws_trial_strong hu e f)
    exact self_pair_integrable n (e.norm_eq_one _) (hs.congr fun z hz => he z hz)
  · change (∫ z, ∫ η : 𝕋, S z η ∂σ ∂ν) = _
    refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles n (e.norm_eq_one _)).1] with z hz
    exact (he z (abs_le.mp ((sq_le_one_iff_abs_le_one z).mp (sub_pos.mp hz).le))).symm

end HarmonicMap
