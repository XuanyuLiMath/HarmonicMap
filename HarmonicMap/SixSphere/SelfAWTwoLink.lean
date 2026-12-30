module

public import HarmonicMap.SixSphere.SelfAWTwoProfiles
public import HarmonicMap.SixSphere.SelfAWTwoIntegrated
public import HarmonicMap.SixSphere.SelfAWTwoAxis
public import Mathlib.Analysis.Normed.Module.Normalize
import HarmonicMap.SixSphere.SelfAxesMatched
import HarmonicMap.SixSphere.SelfTwoBThreeScalar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The bound (AW2) on the matched smooth link

III.4C.3 of `main.tex`. Use the quadratic of the fixed spread matrix
for the θ term, the normalized first and third strong coordinates
for the two mixed terms, and the original weak angular projection.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The integrated (AW2) estimate, with the squared radial sources retained for (XY3a). -/
theorem self_aw_two_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a
    let w := fun t η => (⟪u (X t η), f (Fin.last 6)⟫ : ℝ)
    let y := fun t => ∫ η, w t η ∂σ
    let V := fun t => harmonicProj 5 2 (w t)
    let b₁ := fun t (i : Fin 6) (η : 𝕋) => (⟪u (X t η), f i.castSucc⟫ : ℝ) - (η : 𝔽) i
    let q := fun (n : ℕ) t => ∑ i, degreeStep 5 2 i (harmonicProj 5 n (b₁ t i))
    let L := fun t => (2 : ℝ) • q 1 t
    let D := fun t => (Real.sqrt 3 / 2)⁻¹ • q 3 t
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let M₀ := 75 * Real.pi / 256
    let ρ := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ)
    let k := 54 * ‖S₀‖
    let p := 52 * ‖S₀‖ / 6.85
    let ψ := harmonicProj 5 2 (fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S₀ η⟫)
    let θ := NormedSpace.normalize ψ
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let b := ⟪b₀, f (Fin.last 6)⟫
    let v := ⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * b
    let Y := 10 * v
    let α₇ := α (Fin.last 6)
    let P := fun t : ℝ => 2 * Real.sqrt (1 - t ^ 2) *
      ((selfAWC (-1) b Y (t ^ 2) - α₇ * t * selfAWU (-1) (t ^ 2)) *
        ⟪(1 / 2 : ℝ) • L t, V t⟫ +
       (selfAWC 7 b Y (t ^ 2) - α₇ * t * selfAWU 7 (t ^ 2)) *
        ⟪(Real.sqrt 3 / 2) • D t, V t⟫ + k * y t * ⟪θ, V t⟫)
    let H := fun z : ℝ =>
      let U := (1 / 2 : ℝ) • (V z + V (-z))
      let W := (1 / 2 : ℝ) • (V z - V (-z))
      let S := (1 / 2 : ℝ) • (L z - L (-z))
      let R := (1 / 2 : ℝ) • (L z + L (-z)) - (k / 54) • θ
      let Q := (1 / 2 : ℝ) • (D z + D (-z))
      let T := (1 / 2 : ℝ) • (D z - D (-z))
      let x := z ^ 2
      let r := Real.sqrt (1 - x)
      let M := selfWRSixR b Y
      let l := α₇ ^ 2
      let qE := (31 - 20 * x + 18 * x ^ 2 - 6.5 * x ^ 3) * M + (395 - 76.5 * x) * l * x
      let qO := (70 - 47 * x + 29 * x ^ 2 - 6 * x ^ 3) * M + (417 - 134.5 * x) * l * x
      1.30 * r * ‖S‖ ^ 2 + 5 * ‖R‖ ^ 2 + 11 * (‖Q‖ ^ 2 + ‖T‖ ^ 2) +
        r * ((qE + 37 * p ^ 2) * ‖U‖ ^ 2 + (qO + 52 * p ^ 2) * ‖W‖ ^ 2)
    let A := fun z => (y z + y (-z)) / 2 + selfAWC (-1) b Y (z ^ 2) / 108
    let B₂ := fun z => (y z - y (-z)) / 2 - α₇ * z * selfAWU (-1) (z ^ 2) / 108
    let G := fun z => 50.61 / 37 * A z ^ 2 + 50.61 / 52 * B₂ z ^ 2
    (k / 54) • θ = ψ ∧ ‖θ‖ ≤ 1 ∧ Integrable P ν ∧ Integrable H ν ∧
      |∫ z, P z ∂ν| ≤ (∫ z, H z ∂ν) + ∫ z, G z ∂ν := by
  intro B a X w y V b₁ q L D ν M₀ ρ S₀ k p ψ θ b₀ b v Y α₇ P H A B₂ G
  obtain ⟨hs, ht, -⟩ := self_axes_matched hu hA
  have hn : ‖ψ‖ = ‖S₀‖ := (self_aw_two_isometry S₀ hs ht).1
  have he : (k / 54) • θ = ψ := by
    rw [show k / 54 = ‖ψ‖ by rw [hn]; unfold k; ring]
    exact NormedSpace.norm_smul_normalize ψ
  have hθ : ‖θ‖ ≤ 1 := by
    unfold θ
    by_cases hz : ψ = 0
    · simp [hz]
    · exact (NormedSpace.norm_normalize hz).le
  obtain ⟨hV, hL, hD, hy⟩ := self_aw_two_profiles hu e f
  have hk : 0 ≤ k := mul_nonneg (by norm_num) (norm_nonneg _)
  have hk' : k ≤ 7.114 * p := self_axes_multiplier (norm_nonneg _)
  exact ⟨he, hθ, self_aw_two_integrated a (e.norm_eq_one _) hV hL hD hy θ hθ b Y α₇ hk hk'⟩

end HarmonicMap
