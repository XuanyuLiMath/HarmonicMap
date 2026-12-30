module

public import HarmonicMap.SixSphere.SelfHRRound
public import HarmonicMap.SixSphere.SelfHRSigned
public import HarmonicMap.SixSphere.SelfHRIntegral
public import HarmonicMap.Defs.SelfHR
import Mathlib.Tactic.Linarith

/-!
# Spherical penalty in latitude coordinates

III.4G.4, III.5B–D and III.6A–B of `main.tex`. Combine the three blocks of round
degree with the shifted matrix and both high energies. The signed
scalar correction is carried unchanged.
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

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem hr_comparison {R t L H P X Y Z F C : ℝ}
    (ht : 0 ≤ t) (hr : R + t * L + H ≤ P + t * (X + Y + Z)) (hf : F ≤ C + L) :
    R + t * F + H ≤ P + t * (C + X + Y + Z) := by
  linarith only [hr, mul_le_mul_of_nonneg_left hf ht]

/-- Apply (RE11) and (RE12) to the full spherical penalty in the original frame. -/
theorem self_hr_comparison {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {α x : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hα : ∀ i, 0 ≤ α i) (hs : 0 ≤ firstHarmonicMass u) (hx : ∀ i, 0 ≤ x i)
    (hsq : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {U : Fin 6 → 𝓛} (hU : ∀ j, U j ∈ sphericalHarmonic 6 3)
    (hU' : ∀ j, ⇑(U j) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e j.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    {g b a₀ δ σ₀ : ℝ} (hg : 0 ≤ g) (ha : g ≤ a₀) (hb : 0 ≤ b) (hb' : b ≤ a₀)
    (hd : 0 ≤ δ) (hd' : δ ≤ 12.48) (hs' : σ₀ ≤ a₀) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let ℓ := x (Fin.last 6)
    let l := firstHarmonicMass u * ℓ
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let t := a₀ / (1 - Real.sqrt v)
    let γ := 12.48 - δ
    let D := selfHRDensity u e f
    let H := fun c z => ∑' i, D c i z
    0 ≤ t → σ₀ ≤ 0.60 * t →
    (∀ c, c = 1 ∨ c = -1 →
      (∀ᵐ z ∂ν, Summable (fun i => D c i z)) ∧ Integrable (H c) ν) ∧
    selfHRCharges u e f a₀ g b δ + t * selfHRFirst u e f α x +
        σ₀ * ((∫ z, H 1 z ∂ν) + ∫ z, H (-1) z ∂ν) +
        t * selfHRCorrection u e f x γ - 0.0165 * t * l ≤
      selfWSPenalty u e f x T U a₀ γ := by
  intro a ν ℓ l v t γ D H ht ht'
  obtain ⟨-, -, -, -, -, -, -, -, hi, p, hp⟩ :=
    self_hr_round hu e f hT h₀ hM hg ha hb hb' hd hd' ht hs' ht'
  have h (c : ℝ) (hc : c = 1 ∨ c = -1) :=
    self_hr_integral (ν := ν) (L := D c) (hi c hc).1 (hi c hc).2
  refine ⟨fun c hc => ⟨(h c hc).1, (h c hc).2.1⟩, ?_⟩
  have hF := self_hr_signed hu e f hA hα hs hx hsq hT h₀ hM hU hU' p
    (selfHRSource x (firstHarmonicMass u)) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
  have he (c) (hc : c = 1 ∨ c = -1) :
      (∫ z, H c z ∂ν) = ∑' i, ∫ z, D c i z ∂ν := (h c hc).2.2
  rw [he 1 (.inl rfl), he (-1) (.inr rfl)]
  exact sub_le_sub (add_le_add (hr_comparison ht hp.2.2.2.2.2 hF.2.2) le_rfl) le_rfl

end HarmonicMap
