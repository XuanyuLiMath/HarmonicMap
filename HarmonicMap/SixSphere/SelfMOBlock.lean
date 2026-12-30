module

public import HarmonicMap.Defs.SelfMO
public import HarmonicMap.Defs.SelfHR
public import HarmonicMap.SixSphere.SelfHRCenter
public import HarmonicMap.SixSphere.SelfMGDiagonal

/-!
# The angular block of the spherical comparison

III.6B.4 of `main.tex`. Use the full first, third and fifth projections in
the tail while keeping the cubic pairing centered.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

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
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The pairing with a diagonal matrix, here the matrix of cubic coefficients, sees only the diagonal
entries. -/
theorem self_mo_diagonal (d : Fin 6 → ℝ) (T : 𝕄) :
    (diagonal d * Tᵀ).trace = ∑ i, d i * T i i := by
  simp only [trace, diag_apply, diagonal_mul, transpose_apply]

/-- Return the three subtracted norms in (RE12) to the uncentered profile. -/
theorem self_mo_block {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {α x : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hα : ∀ i, 0 ≤ α i) (hs : 0 ≤ firstHarmonicMass u) (hx : ∀ i, 0 ≤ x i)
    (hsq : ∀ i, α i ^ 2 = firstHarmonicMass u * x i) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun k ξ => (y k ξ - y k (-ξ)) / 2
    let A := fun t => Matrix.of (fun i j : Fin 6 => Real.sqrt 6 *
      ∫ η : 𝕋, H i (Z t η) * (η : 𝔽) j ∂σ)
    let M := 75 * Real.pi / 256
    let D := Matrix.diagonal (fun i : Fin 6 => Real.sqrt 6 / (7 * M) * α i.castSucc)
    let T := fun z => A z - D
    let d := selfHRSource x (firstHarmonicMass u)
    selfHRFirst u e f α x = selfMOBlock ν T A (diagonal d) := by
  intro B a r Z ν y H A M D T d
  let C := fun (Y : ℝ → 𝕄) (h : ℝ → ℝ) => Matrix.of (fun i j => ∫ z, h z * Y z i j ∂ν)
  let d₁ := Real.sqrt (6 / 7)
  let d₃ := Real.sqrt (32 / 2079)
  let d₅ := Real.sqrt (32 / 2079 * (216 / 5577))
  let e₁ := fun z => r z / d₁
  let e₃ := fun z => r z * (z ^ 2 - 1 / 9) / d₃
  let e₅ := fun z => r z * (z ^ 4 - 6 / 13 * z ^ 2 + 3 / 143) / d₅
  let k := (99 : ℝ) / 128
  let c := Real.sqrt (16 * firstHarmonicMass u / 6237)
  let L := Matrix.diagonal (fun i : Fin 6 => c * k * Real.sqrt (x i.castSucc))
  let ψ₁ := M / d₁
  let ψ₅ := 9 * M / (11440 * d₅)
  obtain ⟨-, h₁, h₃, h₅⟩ := self_hr_center hu e f hA hα hs hx hsq
  change C A e₁ = ψ₁ • D at h₁
  change C A e₃ = C T e₃ + L at h₃
  change C A e₅ = C T e₅ + ψ₅ • D at h₅
  have hf : selfMGFive = e₅ := funext self_mg_five
  dsimp only [selfMOBlock]
  rw [hf]
  change _ = 11.68 * ‖C T e₃‖ ^ 2 + (diagonal d * (C T e₃)ᵀ).trace +
    (18.8 * ‖C A e₅‖ ^ 2 + 50.4 * ((∫ z, ‖A z‖ ^ 2 ∂ν) - ‖C A e₁‖ ^ 2 -
      ‖C A e₃‖ ^ 2 - ‖C A e₅‖ ^ 2))
  rw [h₁, h₃, h₅, self_mo_diagonal]
  rfl

end HarmonicMap
