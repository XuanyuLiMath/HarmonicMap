module

public import HarmonicMap.SixSphere.SelfTrialAverage
public import HarmonicMap.SixSphere.SelfTrialSlice
public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.SixSphere.SelfAngularLaw
import HarmonicMap.SixSphere.SelfAngularCoordinates
import Mathlib.Tactic.Ring

/-!
# Angular substitution for the trial comparison

III.2A.4, `main.tex` lines 10735–10818. The shifts of the angular
current and energy take place after restricting to each slice.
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

private theorem trial_parallel (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (v : 𝔼) :
    let p : 𝔽 := WithLp.toLp 2 (fun i : Fin 6 => (⟪v, f i.castSucc⟫ : ℝ))
    ‖v‖ ^ 2 = ‖p‖ ^ 2 + ⟪v, f (Fin.last 6)⟫ ^ 2 := by
  intro p
  obtain ⟨-, P, -, -, hc, -, -, -, hn⟩ := self_angular_coordinates f
  have he : P v = p := by ext i; exact hc v i
  rw [← he]
  exact hn v

private theorem trial_regroup (B G Q D T c H J k a y Z M A E E' lam R F Y : ℝ)
    (h : G = F + Y) :
    B * G - D * Q + 5.1 * J * T + 3 * c * H +
      (-6.25 * c - D + 5 * J - 21 * k ^ 2 + 22.5 * a * k) * y - Z - M +
      A * (E - 5 * Q + E' - 5 * y) + lam * R =
    (B * F + A * (E - 5 * Q) + lam * R - D * Q + 5.1 * J * T) +
      (B * Y + A * E' + 3 * c * H +
        (-5 * A - 6.25 * c - D + 5 * J - 21 * k ^ 2 + 22.5 * a * k) * y) -
      Z - M := by
  rw [h]
  ring

/-- Transfer the comparison density to the angular averages in (W7). -/
theorem self_trial_transfer {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (ht : ∀ ξ, T ξ = ∑ i : Fin 6, (⟪ξ, e i.castSucc⟫ : ℝ) • f i.castSucc)
    (ht' : ∀ ξ, T.adjoint ξ = ∑ i : Fin 6, (⟪ξ, f i.castSucc⟫ : ℝ) • e i.castSucc)
    (h₀ : T (e (Fin.last 6)) = 0) (hT : ∀ i : Fin 6, T (e i.castSucc) = f i.castSucc)
    (α : ℝ) :
    let a : ℝ := 0.68
    let d : ℝ := 1.69
    let e₇ := e (Fin.last 6)
    let b := f (Fin.last 6)
    let F := conformalField u e₇
    let k := fun ξ : 𝔼 => 1 + 0.10 * ⟪ξ, e₇⟫ ^ 2
    let z := fun ξ => (⟪ξ, e₇⟫ : ℝ)
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let R := currentPairing (d := 6) u (fun ξ => T ξ) T
    let D := fun ξ => 5.25 * k ξ ^ 2 - 4 * 0.10 * z ξ ^ 2 * k ξ +
      4 * 0.10 ^ 2 * z ξ ^ 2 * (1 - z ξ ^ 2)
    let Q := fun ξ => D ξ * τ ξ ^ 2 + k ξ ^ 2 * (‖T.adjoint (u ξ)‖ ^ 2 - R ξ)
    let J := fun ξ => (1 - z ξ ^ 2) * D ξ
    let dk := fun ξ => 6 - 2 * 0.10 + 24 * 0.10 * z ξ ^ 2
    let Y := fun ξ => (⟪F ξ, b⟫ : ℝ)
    let L := fun ξ => 2 * (1 - z ξ ^ 2) * ⟪conformalField u (T.adjoint (u ξ)) ξ, b⟫ +
      2 * z ξ * τ ξ * Y ξ - 5 * τ ξ * y ξ
    let c := d ^ 2 / 11
    let C₀ := 4 * d ^ 2 - 2.25 * a ^ 2 - c
    let r := fun ξ => Real.sqrt (1 - z ξ ^ 2)
    let A₀ := fun ξ => 5 / 4 * C₀ + 1.14 * (1 - 7 * z ξ ^ 2)
    let B₀ := fun ξ => 3 / 4 * C₀ + 2.25 * a ^ 2 - 2 * 1.14 + 1.14 * (1 - z ξ ^ 2)
    let C := fun ξ => B₀ ξ * ‖F ξ‖ ^ 2 +
      A₀ ξ * ((1 - z ξ ^ 2) * gradNormSq (homExt u) ξ - ‖F ξ‖ ^ 2 - 5)
    let N := fun ξ => 37.5 * k ξ - 4 * dk ξ
    let Φ := fun ξ => C ξ + c * (3 * gradNormSq (homExt y) ξ - 25 / 4 * y ξ ^ 2) +
      ((6 * J ξ - 14 * k ξ ^ 2 + 0.10 * (J ξ - 4 * k ξ ^ 2) + 22.5 * a * k ξ) -
        (J ξ + 6 * k ξ ^ 2 + 5 * Q ξ + 0.10 * (Q ξ + y ξ ^ 2 * (J ξ + 6 * k ξ ^ 2)) +
          4.5 * a * (k ξ * R ξ))) +
      2 * d * ((N ξ * τ ξ + a * (13.5 * τ ξ)) - (N ξ * r ξ + a * (13.5 * r ξ))) -
      α ^ 2 * ((5 + 26.25 * z ξ ^ 2) * y ξ ^ 2) -
      2 * α * (5 * (z ξ * (5.25 * k ξ + 2 * 0.10 * (1 - z ξ ^ 2)) * τ ξ * y ξ) -
        2.25 * a * 0.10 / (4 + 0.10) * (z ξ * L ξ))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), e₇⟫ : ℝ))
    let Ξ := fun t : ℝ =>
      let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
      let s := 1 - t ^ 2
      let ρ := Real.sqrt s
      let ξ := fun w => B (ρ • w) + t • e₇
      let U := fun w => u (ξ w)
      let P₀ := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
      let p := fun w => P₀ (U w)
      let q := fun w => p w - w
      let g := fun w => (⟪w, p w⟫ : ℝ)
      let v := fun w => p w - g w • w
      let y₀ := fun w => y (ξ w)
      let P := fun w => (⟪fderiv ℝ (homExt U) w (v w), b⟫ : ℝ)
      let κ := 1 + 0.10 * t ^ 2
      let J₀ := s * (5.25 * κ ^ 2 - 4 * 0.10 * t ^ 2 * κ + 4 * 0.10 ^ 2 * t ^ 2 * s)
      let A := 5 / 4 * C₀ + 1.14 * (1 - 7 * t ^ 2)
      let B₁ := 3 / 4 * C₀ + 2.25 * a ^ 2 - 2 * 1.14 + 1.14 * s
      let D₀ := ρ * (39.6812 - 9.8865 * t ^ 2)
      let U₀ := 26.25 * κ + 10 * 0.10 * s + 5 * 2.25 * a * 0.10 / (4 + 0.10)
      let W₀ := -2 * 2.25 * a * 0.10 / (4 + 0.10)
      let V := -5 * A - 6.25 * c - D₀ + 5 * J₀ - 21 * κ ^ 2 + 22.5 * a * κ
      let lam := 5.1 * κ ^ 2 - 4.5 * a * κ
      ∫ η : 𝕋, (B₁ * ‖P₀ (F (ξ η))‖ ^ 2 +
        A * (gradNormSq (homExt q) η - 5 * ‖q η‖ ^ 2) +
        lam * ⟪q η, currentOperator q η - (5 : ℝ) • q η⟫ -
        D₀ * ‖q η‖ ^ 2 + 5.1 * J₀ * ‖v η‖ ^ 2) +
        (B₁ * ⟪F (ξ η), b⟫ ^ 2 + A * gradNormSq (homExt y₀) η +
          3 * c * gradNormSq (homExt y) (ξ η) + V * y₀ η ^ 2) -
        α ^ 2 * ((5 + 26.25 * t ^ 2) * y₀ η ^ 2) -
        2 * α * (ρ * t * (U₀ * g η * y₀ η + W₀ * P η)) ∂σ
    Integrable (fun ξ : 𝕊 => Φ ξ) μ →
      Integrable Ξ ν ∧ (∫ ξ : 𝕊, Φ ξ ∂μ) = ∫ t, Ξ t ∂ν := by
  intro a d e₇ b F k z τ y R D Q J dk Y L c C₀ r A₀ B₀ C N Φ ν Ξ hi
  obtain ⟨B', P', hB, h, -, hp, -⟩ := self_angular_coordinates e
  have he : ‖e₇‖ = 1 := e.norm_eq_one _
  obtain ⟨hj, hx⟩ := self_angular_fubini B' e₇ h he P' hp Φ hi
  let ι := fun (t : ℝ) (w : 𝔽) => B' (Real.sqrt (1 - t ^ 2) • w) + t • e₇
  have hc : (fun t => ∫ η : 𝕋, Φ (ι t η) ∂σ) =ᵐ[ν] Ξ := by
    filter_upwards [(self_angular_poles e₇ he).1, hj.prod_right_ae] with t hs hi'
    have hr : Real.sqrt (1 - t ^ 2) ^ 2 + t ^ 2 = 1 := by
      rw [Real.sq_sqrt hs.le, sub_add_cancel]
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let s := 1 - t ^ 2
    let ρ := Real.sqrt s
    let ξ := fun w => B (ρ • w) + t • e₇
    let U := fun w => u (ξ w)
    let p := fun w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U w, f i.castSucc⟫ : ℝ))
    let q := fun w => p w - w
    let g := fun w => (⟪w, p w⟫ : ℝ)
    let v := fun w => p w - g w • w
    let y₀ := fun w => y (ξ w)
    let P := fun w => (⟪fderiv ℝ (homExt U) w (v w), b⟫ : ℝ)
    let κ := 1 + 0.10 * t ^ 2
    let J₀ := s * (5.25 * κ ^ 2 - 4 * 0.10 * t ^ 2 * κ + 4 * 0.10 ^ 2 * t ^ 2 * s)
    let A := 5 / 4 * C₀ + 1.14 * (1 - 7 * t ^ 2)
    let B₁ := 3 / 4 * C₀ + 2.25 * a ^ 2 - 2 * 1.14 + 1.14 * s
    let D₀ := ρ * (39.6812 - 9.8865 * t ^ 2)
    let U₀ := 26.25 * κ + 10 * 0.10 * s + 5 * 2.25 * a * 0.10 / (4 + 0.10)
    let W₀ := -2 * 2.25 * a * 0.10 / (4 + 0.10)
    let V := -6.25 * c - D₀ + 5 * J₀ - 21 * κ ^ 2 + 22.5 * a * κ
    let lam := 5.1 * κ ^ 2 - 4.5 * a * κ
    let Ψ := fun w =>
      B₁ * ‖F (ξ w)‖ ^ 2 - D₀ * ‖q w‖ ^ 2 + 5.1 * J₀ * ‖v w‖ ^ 2 +
      3 * c * gradNormSq (homExt y) (ξ w) + V * y₀ w ^ 2 -
      α ^ 2 * ((5 + 26.25 * t ^ 2) * y₀ w ^ 2) -
      2 * α * (ρ * t * (U₀ * g w * y₀ w + W₀ * P w))
    have hι : ι t = ξ := by
      unfold ι
      rw [show ⇑B' = B from funext hB]
    have hpt (η : 𝕋) : Φ (ι t η) =
        Ψ η + A * (s * gradNormSq (homExt u) (ξ η) - ‖F (ξ η)‖ ^ 2 - 5) +
          lam * (R (ξ η) - 5 + 5 * y₀ η ^ 2) := by
      rw [hι]
      exact self_trial_slice hu e f T ht ht' α t hr η
    refine (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans ?_
    refine (self_trial_average hu e f T h₀ hT ρ t hr A lam Ψ
      (hi'.congr (Filter.Eventually.of_forall hpt))).trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    exact trial_regroup B₁ _ (‖q η‖ ^ 2) D₀ (‖v η‖ ^ 2) c (gradNormSq (homExt y) (ξ η))
      J₀ κ a (y₀ η ^ 2) (α ^ 2 * ((5 + 26.25 * t ^ 2) * y₀ η ^ 2))
      (2 * α * (ρ * t * (U₀ * g η * y₀ η + W₀ * P η))) A (gradNormSq (homExt q) η)
      (gradNormSq (homExt y₀) η) lam ⟪q η, currentOperator q η - (5 : ℝ) • q η⟫
      _ _ (trial_parallel f (F (ξ η)))
  exact ⟨hj.integral_prod_left.congr hc, hx.trans (integral_congr_ae hc)⟩

end HarmonicMap
