module

public import HarmonicMap.SixSphere.SelfMeanChange
public import HarmonicMap.SixSphere.SelfMeanMixed
public import HarmonicMap.SixSphere.SelfMeanTransfer
public import HarmonicMap.SixSphere.SelfMeanArray
import Mathlib.Tactic.Ring

/-!
# The first mean correction

III.2B.1, `main.tex` lines 10820–10861 and 10884–10934. The input T
is the partial isometry from (W7). The seventh column remains fixed
when the weak rotation is subtracted.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- Formula (AE) with the prescribed moments in the original frame. -/
theorem self_ae {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (ht : ∀ ξ, T ξ = ∑ i : Fin 6, (⟪ξ, e i.castSucc⟫ : ℝ) • f i.castSucc)
    (ht' : ∀ ξ, T.adjoint ξ = ∑ i : Fin 6, (⟪ξ, f i.castSucc⟫ : ℝ) • e i.castSucc)
    (hT : T (e (Fin.last 6)) = 0) (hf : T.adjoint (f (Fin.last 6)) = 0) (α : ℝ) :
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let c : ℝ := 0.68
    let d : ℝ := 1.69
    let b₀ : ℝ := 0.10
    let m := Real.sqrt 1.1
    let Λ : ℝ := 5 - (9 / 4) * c / (1 + b₀ / 4)
    let β := α * Λ / (9 / 4 * m)
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let k := fun ξ => 1 + b₀ * z ξ ^ 2
    let v := fun ξ => k ξ • T ξ
    let Z := fun ξ => z ξ • b
    let A := arrayColumn (d := 6) u (fun ξ => v ξ + (-d) • u ξ + α • Z ξ) (c • T)
    let V := arrayColumn (d := 6) u v 0 b
    let P₇ := arrayColumn (d := 6) u u 0 b
    let W := fun ξ => m • V ξ + (-d / m) • P₇ ξ + β • conformalField u a ξ
    let H := shiftedJacobiForm (hShift 6) u
    let S := (∑ i : Fin 6, H (A (f i.castSucc))) + H W
    let q := fun ξ => z ξ ^ 2 - 1 / 7
    let s := fun ξ => 1 - z ξ ^ 2
    let μy := ∫ ξ : 𝕊, y ξ ∂μ
    let by₀ := 14 * ∫ ξ : 𝕊, q ξ * y ξ ∂μ
    let vy := μy + 0.2 * by₀
    let h := 0.69 * by₀ - 3.5 * vy
    let K := 0.45 * by₀ + 1.5 * vy
    let w := fun ξ => h + q ξ * K
    let Y := fun ξ => w ξ • b
    let Yc := arrayColumn (d := 6) u Y 0
    let A' := arrayColumn (d := 6) u (fun ξ => v ξ + (-d) • u ξ + α • Z ξ - Y ξ) (c • T)
    let S' := (∑ i : Fin 6, H (A' (f i.castSucc))) + H W
    let Dw := fun ξ => 31.25 * w ξ ^ 2 + 20 * z ξ ^ 2 * s ξ * K ^ 2
    let Bw := fun ξ => 62.5 * w ξ + 20 * s ξ * K
    let ν := (μ).map (fun ξ : 𝕊 => z ξ)
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t w => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    let p := fun t w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U t w, f i.castSucc⟫ : ℝ))
    let g := fun t w => (⟪w, p t w⟫ : ℝ)
    let P := fun t w =>
      (⟪fderiv ℝ (homExt (U t)) w (p t w - g t w • w), b⟫ : ℝ)
    let N₀ := fun t : ℝ => (5 - 2.25 * c + 5 * b₀) / 3 - b₀ * (1 - t ^ 2)
    let κ := fun t : ℝ => 1 + b₀ * t ^ 2
    let L₀ := fun t : ℝ => (21.25 * t ^ 2 - 31.25 / 7) * κ t + 20 * b₀ * t ^ 2 * (1 - t ^ 2)
    let A₀ := fun t : ℝ => 31.25 * κ t * h + (L₀ t + 10 * N₀ t) * K
    let Ξ := fun t : ℝ => ∫ η : 𝕋, r t *
      (A₀ t * g t η * y (F t η) - 4 * N₀ t * K * P t η) ∂σ
    Yc b = 0 ∧ (∀ i : Fin 6, IsLinkVariation u (A' (f i.castSucc))) ∧
      IsLinkVariation u W ∧ 0 ≤ S' ∧ Integrable Ξ ν ∧
      S - S' = -75 * d * μy * h + 37 * d / 14 * by₀ * K - 6.25 * h ^ 2 - 27 / 49 * K ^ 2 +
        (∫ ξ : 𝕊, (α * z ξ * Bw ξ - Dw ξ) * y ξ ^ 2 ∂μ) + 2 * ∫ t, Ξ t ∂ν := by
  intro a b c d b₀ m Λ β z y k v Z A V P₇ W H S q s μy by₀ vy h K w Y Yc A' S' Dw Bw
    ν B r F U p g P N₀ κ L₀ A₀ Ξ
  have hs := hu.toIsSmoothLink
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hb : ‖b‖ = 1 := f.norm_eq_one _
  have ho (ξ : 𝔼) : ⟪T ξ, b⟫ = (0 : ℝ) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, show T.adjoint b = 0 from hf,
      inner_zero_right]
  have hm : m ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1.1)).ne'
  have hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ :=
    (self_trial_gradient a ha b₀).1.smul (contDiffOn_homExt_clm T)
  have hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ := (self_mean_gradient a ha h K).1
  obtain ⟨hz, hi, hW, hS, hsub⟩ := self_mean_array hu hv f a T hf c d α m β hm hw
  obtain ⟨hM, hmixed⟩ := self_mean_mixed hs hu.harmonic a b ha T hT ho b₀ h K c
  obtain ⟨hΞ, he⟩ := self_mean_transfer hs e f T ht ht' b₀ h K c hM
  refine ⟨hz, hi, hW, hS, hΞ, hsub.trans ?_⟩
  let R := reducedBilin (d := 6) 6 (hShift 6) u
  have h₁ : R v 0 Y 0 + c * R 0 T Y 0 = ∫ t, Ξ t ∂ν := hmixed.trans he
  have h₂ := self_mean_change hs hu.harmonic a b ha hb h K d α
  refine Eq.trans ?_ (congrArg₂ (fun x y : ℝ => x + 2 * y) h₂ h₁)
  change 2 * (R v 0 Y 0 + c * R 0 T Y 0 - d * R u 0 Y 0 + α * R Z 0 Y 0) -
    reducedTrace (d := 6) 6 (hShift 6) u Y 0 =
    (2 * (-d * R u 0 Y 0 + α * R Z 0 Y 0) - reducedTrace (d := 6) 6 (hShift 6) u Y 0) +
      2 * (R v 0 Y 0 + c * R 0 T Y 0)
  ring

end HarmonicMap
