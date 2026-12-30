module

public import HarmonicMap.SixSphere.SelfTrialTransverse
public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.SixSphere.SelfAngularLaw
import HarmonicMap.SixSphere.SelfAngularCoordinates
import Mathlib.Tactic.Ring

/-!
# Angular expression of the weak mean correction

III.2B.1, `main.tex` lines 10855–10860, 10918–10934. The combined
rotation current supplies both the transverse term and the additional
coefficient of the weak height in (AE).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The mixed integral in (AE) as a radial integral of angular averages. -/
theorem self_mean_transfer {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (ht : ∀ ξ, T ξ = ∑ i : Fin 6, (⟪ξ, e i.castSucc⟫ : ℝ) • f i.castSucc)
    (ht' : ∀ ξ, T.adjoint ξ = ∑ i : Fin 6, (⟪ξ, f i.castSucc⟫ : ℝ) • e i.castSucc)
    (b₀ h K c : ℝ) :
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let x := fun ξ => z ξ ^ 2
    let s := fun ξ => 1 - x ξ
    let k := fun ξ => 1 + b₀ * x ξ
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let Y := fun ξ => (⟪conformalField u a ξ, b⟫ : ℝ)
    let L := fun ξ => 2 * s ξ * ⟪conformalField u (T.adjoint (u ξ)) ξ, b⟫ +
      2 * z ξ * τ ξ * Y ξ - 5 * τ ξ * y ξ
    let N := fun ξ => (5 - 2.25 * c + 5 * b₀) / 3 - b₀ * s ξ
    let W := fun ξ => (21.25 * x ξ - 31.25 / 7) * k ξ + 20 * b₀ * x ξ * s ξ
    let M := fun ξ => (31.25 * k ξ * h + W ξ * K) * τ ξ * y ξ - 2 * K * (N ξ * L ξ)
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
    Integrable (fun ξ : 𝕊 => M ξ) μ →
      Integrable Ξ ν ∧ (∫ ξ : 𝕊, M ξ ∂μ) = ∫ t, Ξ t ∂ν := by
  intro a b z x s k τ y Y L N W M ν B r F U p g P N₀ κ L₀ A₀ Ξ hi
  obtain ⟨B', P', hB, hb, -, hp, -⟩ := self_angular_coordinates e
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨hj, hx⟩ := self_angular_fubini B' a hb ha P' hp M hi
  let ι := fun (t : ℝ) (w : 𝔽) => B' (Real.sqrt (1 - t ^ 2) • w) + t • a
  have hc : (fun t => ∫ η : 𝕋, M (ι t η) ∂σ) =ᵐ[ν] Ξ := by
    filter_upwards [(self_angular_poles a ha).1] with t hs
    have hr : r t ^ 2 + t ^ 2 = 1 := by
      unfold r
      rw [Real.sq_sqrt hs.le, sub_add_cancel]
    have hι : ι t = F t := by
      unfold ι
      rw [show ⇑B' = B from funext hB]
    rw [hι]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    obtain ⟨-, hz, -, -, -, hτ, -⟩ := self_trial_coordinates hu e f T ht ht' (r t) t hr η.property
    change z (F t η) = t at hz
    change τ (F t η) = r t * g t η at hτ
    have hL : L (F t η) = r t * (2 * P t η - 5 * g t η * y (F t η)) := by
      unfold L s x
      rw [hz]
      exact self_trial_transverse hu e f T ht ht' (r t) t hr η.property
    change M (F t η) = r t * (A₀ t * g t η * y (F t η) - 4 * N₀ t * K * P t η)
    unfold M W N k s x
    rw [hL, hτ, hz]
    unfold A₀ L₀ N₀ κ
    ring
  exact ⟨hj.integral_prod_left.congr hc, hx.trans (integral_congr_ae hc)⟩

end HarmonicMap
