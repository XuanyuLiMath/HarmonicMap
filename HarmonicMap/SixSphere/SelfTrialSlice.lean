module

public import HarmonicMap.SixSphere.SelfTrialTransverse
public import HarmonicMap.SixSphere.SelfTrialPoint
public import HarmonicMap.SixSphere.SelfTrialCoordinates
public import HarmonicMap.SixSphere.SelfTrialCurrent

/-!
# Pointwise restriction of the seven-column comparison

III.2A.4, `main.tex` lines 10735–10818. Separate the two terms requiring
angular averaging from the remaining pointwise terms.
-/

open Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- On a height slice, the ambient density has two terms left to average. -/
theorem self_trial_slice {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (ht : ∀ ξ, T ξ = ∑ i : Fin 6, (⟪ξ, e i.castSucc⟫ : ℝ) • f i.castSucc)
    (ht' : ∀ ξ, T.adjoint ξ = ∑ i : Fin 6, (⟪ξ, f i.castSucc⟫ : ℝ) • e i.castSucc)
    (α t : ℝ) (hr : Real.sqrt (1 - t ^ 2) ^ 2 + t ^ 2 = 1) (η : 𝕋) :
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
    Φ (ξ η) = Ψ η + A * (s * gradNormSq (homExt u) (ξ η) - ‖F (ξ η)‖ ^ 2 - 5) +
      lam * (R (ξ η) - 5 + 5 * y₀ η ^ 2) := by
  intro a d e₇ b F k z τ y R D Q J dk Y L c C₀ r A₀ B₀ C N Φ
    B s ρ ξ U p q g v y₀ P κ J₀ A B₁ D₀ U₀ W₀ V lam Ψ
  obtain ⟨-, hz, -, -, hn, hτ, hq, hg, hv⟩ :=
    self_trial_coordinates hu e f T ht ht' ρ t hr η.property
  have hq' : ‖q η‖ ^ 2 + y₀ η ^ 2 = 2 * (1 - g η) := hq.symm.trans hg
  have hρ : ρ ^ 2 = 1 - t ^ 2 := eq_sub_of_add_eq hr
  have hL : L (ξ η) = ρ * (2 * P η - 5 * g η * y₀ η) := by
    unfold L z
    rw [hz]
    exact self_trial_transverse hu e f T ht ht' ρ t hr η.property
  have hz' : z (ξ η) = t := hz
  have hk : k (ξ η) = κ := by unfold k; rw [hz]
  have hτ' : τ (ξ η) = ρ * g η := hτ
  have hn' : ‖T.adjoint (u (ξ η))‖ ^ 2 = 1 - y₀ η ^ 2 := hn
  unfold Φ C Q J N dk A₀ B₀ r
  rw [hL, hτ', hn']
  unfold D
  rw [hz', hk]
  exact self_trial_point t ρ (g η) (‖q η‖ ^ 2) (‖v η‖ ^ 2) (y₀ η) (R (ξ η)) α
    (‖F (ξ η)‖ ^ 2) (gradNormSq (homExt u) (ξ η))
    (5.25 * κ ^ 2 - 4 * 0.10 * t ^ 2 * κ + 4 * 0.10 ^ 2 * t ^ 2 * s)
    A B₁ c (gradNormSq (homExt y) (ξ η)) (P η) hρ hq' hv

end HarmonicMap
