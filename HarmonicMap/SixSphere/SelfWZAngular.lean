module

public import HarmonicMap.SixSphere.SelfWZPoint
public import HarmonicMap.SixSphere.SelfWZIntegral
public import HarmonicMap.SixSphere.SelfWZSpread
public import HarmonicMap.SixSphere.SelfWZTwoFee
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Charging the centered quadratic multiplier

III.4G.4 of `main.tex`. Use Section 4E.1 with both derivative terms in
(4C.2). The remaining first-mode charge is exactly the one in (4F.1).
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
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

private theorem wz_angular_sum {T E H D R L P J F G Z Q U Y X C H' F' : ℝ}
    (hd : T + E - H + D ≤ R - L - P + J + F + G)
    (hs : H' - Z + Q + U + Y + X ≤ E + C + D) (hh : H' = H) (hf : F = F') :
    T - Z + Q + U + Y + X ≤ R - L - P + J + F' + G + C := by
  linarith only [hd, hs, hh, hf]

/-- The degree-one form, the degree-two price and the reserves at higher degrees. -/
theorem self_wz_angular {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {d₀ : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = d₀ i • f i) (β Y₀ α : ℝ) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t w => I (r t • w) + t • a
    let w := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let y := fun t η => w (F t η)
    let D := fun t (η : 𝕋) => (⟪conformalField u a (F t η), b⟫ : ℝ)
    let G := fun t (η : 𝕋) => gradNormSq (homExt (y t)) η
    let H := fun t (η : 𝕋) => gradNormSq (homExt w) (F t η)
    let M := fun t => (∫ η : 𝕋, y t η ^ 2 ∂σ) - (∫ η : 𝕋, y t η ∂σ) ^ 2
    let Y := fun n t => harmonicProj 5 n (fun η : 𝕋 => y t η)
    let X := fun n t => harmonicProj 5 (n + 1) (D t)
    let E := fun t (η : 𝕋) => (y t η + y (-t) (-(η : 𝔽))) / 2
    let O := fun t (η : 𝕋) => (y t η - y (-t) (-(η : 𝔽))) / 2
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun z : ℝ => 1 - z ^ 2
    let B := fun z => selfWRBc + 1.14 * s z
    let A := fun z : ℝ =>
      5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) + 1.14 * (1 - 7 * z ^ 2)
    let W := fun z : ℝ => selfWRSixD β Y₀ (z ^ 2)
    let C := fun z : ℝ => selfWRFourC β Y₀ (z ^ 2)
    let k := fun z => 2 * α * z * C z
    let R := fun z => ∫ η, B z * D z η ^ 2 + A z * G z η + selfWRSigma * H z η +
      selfWRPotential z * y z η ^ 2 ∂σ
    let L := fun z => selfWRForm z (∫ η, D z η ∂σ) (∫ η : 𝕋, y z η ∂σ)
    let P := fun z => (W z + 2.625 + 2.15) * M z
    let J := fun z => k z * ((M z - M (-z)) / 4)
    let T₁ := fun z => (B z + selfWRSigma / s z) * ‖X 0 z‖ ^ 2 +
      (selfWRPotential z + 5 * (A z + selfWRSigma / s z) - W z - 2.625 - 2.15) * ‖Y 1 z‖ ^ 2 +
      k z * ⟪harmonicProj 5 1 (E z), harmonicProj 5 1 (O z)⟫
    let V₃ := fun z => ∑' i : ℕ, ‖Y (i + 3) z‖ ^ 2
    let P₃ := fun z => (W z + 2.625 + 2.15) * V₃ z - k z * ((V₃ z - V₃ (-z)) / 4)
    let M₀ := 75 * Real.pi / 256
    let m₀ := (∑ i : Fin 6, d₀ i.castSucc) / 6
    let T := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => d₀ i.castSucc - m₀)
    let p := 52 * ‖T‖ / 6.85
    let Λ := fun n : ℕ => (n : ℝ) * (n + 4)
    let m := fun i z => ‖harmonicProj 5 i (fun η : 𝕋 => y z η)‖ ^ 2
    let θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫
    let Y₁ := fun z => ∫ η : 𝕋, y z η ∂σ
    let C₁ := fun z => 54 * r z * (∫ η : 𝕋, θ η * (y z η - Y₁ z) ^ 2 ∂σ)
    let U := fun (n : ℕ) z => 3 * Λ (n + 4) * m (n + 4) z
    let Z := fun z => 8.62 * p * r z * m 1 z
    let Q := fun z => (22.49 + 53.31 * s z + 9.34 / s z - 14 * r z) * m 2 z
    let F₂ := fun z => (W z + 2.625 + 2.15) *
      (‖harmonicProj 5 2 (E z)‖ ^ 2 + ‖harmonicProj 5 2 (O z)‖ ^ 2) -
      k z * ⟪harmonicProj 5 2 (E z), harmonicProj 5 2 (O z)⟫
    p ≤ 1 → Integrable P₃ ν →
    (∫ z, T₁ z ∂ν) - (∫ z, Z z ∂ν) + (∫ z, Q z ∂ν) + 82 * (∫ z, m 3 z ∂ν) +
      (∑' n, ∫ z, U n z ∂ν) + 36 * (∫ z, ‖harmonicProj 5 2 (O z)‖ ^ 2 ∂ν) ≤
    (∫ z, R z ∂ν) - (∫ z, L z ∂ν) - (∫ z, P z ∂ν) + (∫ z, J z ∂ν) +
      (∫ z, F₂ z ∂ν) + (∫ z, P₃ z ∂ν) + ∫ z, C₁ z ∂ν := by
  intro I a b r F w y D G H M Y X E O ν s B A W C k R L P J T₁ V₃ P₃ M₀ m₀ T p Λ m θ Y₁ C₁ U Z
    Q F₂ hp i₃
  let H₁ := fun z => (selfWRPotential z + 5 * (A z + selfWRSigma / s z)) * ‖Y 1 z‖ ^ 2
  let H₀ := fun (n : ℕ) z =>
    (selfWRPotential z + Λ (n + 1) * (A z + selfWRSigma / s z)) * m (n + 1) z
  obtain ⟨iR, iL, iP, iJ, -⟩ := self_aw_diagonal_matched hu e f β Y₀ α
  obtain ⟨iE, iH, iD, -, hs⟩ := self_wz_spread hu hA hp
  obtain ⟨i₂, -, hf⟩ := self_wz_two_fee hu e f β Y₀ α
  have ht : Integrable T₁ ν := by
    have hi := (self_aw_diagonal_radial hu e f β Y₀ α).1 0
    simp only [Nat.cast_zero, zero_add, one_mul] at hi
    exact hi
  have hh : H₀ 0 = H₁ := by
    funext z
    change (selfWRPotential z + Λ 1 * (A z + selfWRSigma / s z)) * ‖Y 1 z‖ ^ 2 = _
    rw [show Λ 1 = 5 by norm_num [Λ]]
  have hi : Integrable H₁ ν := by rw [← hh]; exact iH
  have hd := self_wz_integral ht iE hi iD iR iL iP iJ i₂ i₃ (self_wz_point hu e f β Y₀ α)
  have he : (∫ z, H₀ 0 z ∂ν) = ∫ z, H₁ z ∂ν := by rw [hh]
  exact wz_angular_sum hd hs he hf

end HarmonicMap
