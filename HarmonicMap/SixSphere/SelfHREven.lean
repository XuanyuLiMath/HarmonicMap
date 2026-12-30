module

public import HarmonicMap.SixSphere.SelfHBEvenRound
public import HarmonicMap.SixSphere.SelfHBZeroRound
public import HarmonicMap.SixSphere.SelfHBFirstRound
public import HarmonicMap.SixSphere.SelfHBColumnMatch
import Mathlib.Tactic.NormNum

/-!
# Even round modes in displacement coordinates

III.5B–D and III.6A.1 of `main.tex`. Express the low modes in the variables
of (SC3), (OC4), (EC3) and (OC1), leaving the high tail for (HT3) and (HT4).
-/

open MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace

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

/-- The even round contribution with explicit residual, linear, quadratic and cubic terms. -/
theorem self_hr_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {g b a₀ δ : ℝ} (hg : 0 ≤ g) (ha : g ≤ a₀) (hb : 0 ≤ b) (hb' : b ≤ a₀)
    (hd : 0 ≤ δ) (hd' : δ ≤ 12.48) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
    let c : ℝ := 1
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun t i => harmonicProj 5 2 (fun η : 𝕋 => F t η i)
    let X := fun t i => harmonicProj 5 2 (fun η : 𝕋 => D t η i)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let I := fun t => b * ((12 / s t - 1.52 - δ) * (∑ k, ‖x t k‖ ^ 2) +
      (∑ k, ‖X t k‖ ^ 2) / s t)
    let P := fun j i => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, f i⟫)
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H₀ := fun k ξ => (y k ξ + y k (-ξ)) / 2
    let V := fun k i t => harmonicProj 5 i (fun η : 𝕋 => H₀ k (Z t η))
    let W' := fun k i t => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt (H₀ k)) (Z t η) a)
    let A := fun k i t => (‖W' k i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V k i t‖ ^ 2) / s t
    let E := fun i => ∑ k, ∫ t, A k i t ∂ν
    let H := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let D₂ := fun t => WithLp.toLp 2 (fun i => (H t i - H (-t) i) / 2)
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let b₂ := J ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let g₂ := fun t => D₂ t - (21 / 4 * t * s t) • b₂
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z t η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let E₁ := fun t => (1 / 2 : ℝ) • (D₀ t + D₀ (-t))
    let M := fun t => ‖O t‖ ^ 2 / 6
    let R₁ := fun t => (‖E₁ t‖ ^ 2 / 6 + 5 * M t) / s t
    let w := fun t η => (1 / 2 : ℝ) • (q t η + (-1 : ℝ) • q (-t) η)
    let C := fun t k => harmonicProj 5 3 (fun η : 𝕋 => w t η k)
    let M₃ := fun t => ∑ k, ‖C t k‖ ^ 2
    let U := selfOddMass (selfStrongTarget (selfRadialOdd T (P 2)))
    let R := selfEvenAngularMass e (selfStrongTarget (selfRadialEven T (P 2)))
    let L := fun j => sphericalEigenvalue 6 (2 * j + 4) *
      selfOddMass (selfStrongTarget (P (2 * j + 4)))
    Integrable I ν ∧ Integrable R₁ ν ∧ (∀ k i, Integrable (A k i) ν) ∧ Summable L ∧
      Summable (fun i => E (i + 4)) ∧
      a₀ * (∫ t, ‖g₂ t‖ ^ 2 / s t ∂ν) +
        (g * ((∫ t, R₁ t ∂ν) - 5.12 * (∫ t, M t ∂ν)) + 8.88 * (a₀ - g) * (∫ t, M t ∂ν)) +
        (∫ t, I t ∂ν) + a₀ * (36 * (∫ t, M₃ t ∂ν) + ∑' i, E (i + 4)) ≤
        a₀ * (∑' j, L j) + 8.88 * a₀ * U + (12.48 - δ) * a₀ * R := by
  intro B a r Z q d c F D x X ν s I P y H₀ V W' A E H D₂ J b₂ g₂ A₀ D₀ O E₁ M R₁ w C M₃ U R L
  obtain ⟨hI, hi, sl, se, h⟩ := self_hb_even_round hu e f hT h₀ hM hg ha hb hb' hd hd'
  have hZ := self_hb_zero_round hu e f
  let Z₂ := fun k => (∫ ξ, selfZonal 2 ⟪(ξ : 𝔼), a⟫ * y k ξ ∂μ) ^ 2
  change E 0 - 14 * (∑ k, Z₂ k) = ∫ t, ‖g₂ t‖ ^ 2 / s t ∂ν at hZ
  let n := fun i => ∑ k, ∫ t, ‖V k i t‖ ^ 2 ∂ν
  obtain ⟨h₁, ih, hr⟩ := self_hb_first_round hu e f (fun k => hi k 1)
  change n 1 = ∫ t, M t ∂ν at h₁
  change E 1 = ∫ t, R₁ t ∂ν at hr
  have h₃ : n 3 = ∫ t, M₃ t ∂ν := by
    have hx := (self_hb_column_match hu e f false 3 (.inr rfl)).1
    have hc : (if false = true then (-1 : ℝ) else 1) * (-1 : ℝ) ^ 3 = -1 := by norm_num
    simp only [hc] at hx
    exact hx
  refine ⟨hI, ih, hi, sl, se, ?_⟩
  rw [← hZ, ← h₁, ← hr, ← h₃]
  exact h

end HarmonicMap
