module

public import HarmonicMap.SixSphere.SelfOddStrongOrthogonal
public import HarmonicMap.SixSphere.SelfOddCubicBasis
public import HarmonicMap.SixSphere.SelfREMass
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Source components in the strong cubic basis

III.3B.3, `main.tex` lines 12309–12370. Pair the centered harmonic
of (RE13) with every angular-one profile. The two components are
orthogonal in the round measure and the mass formula is exact.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- The normalized angular-one coefficients and the perpendicular remainder. -/
theorem self_odd_strong_data {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {a δ : Fin 6 → ℝ} {ℓ v s : ℝ} (hs : 0 ≤ s)
    (hδ : ∑ i, δ i = 0) (hv : ∑ i, δ i ^ 2 = 7 * v)
    (ha : ∀ i, a i ^ 2 = (7 - ℓ) / 6 + δ i)
    (hα : ∀ i : Fin 6, α i.castSucc = Real.sqrt s * a i) :
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let R := ∑ i, ∑ j ∈ Ioi i, a i * a j * (δ i - δ j) ^ 2
    let η := (∑ i, δ i ^ 3) / (7 * v)
    let ρ := R / (42 * v)
    let ε := (7 - ℓ) / 6 + η / 2 - ρ
    let Λ := 36 * ((7 - ℓ) / 6) - S ^ 2 - 6 * T ^ 2 / (7 * v)
    let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - T)
    let V := fun j => harmonicProj 6 1 (fun ξ => ⟪u ξ, f j⟫)
    let P := fun i => (sphericalHarmonic 6 3).starProjection
      (selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) 16 V i)
    let c := Real.sqrt (16 * s / 6237)
    ∃ U F : Fin 6 → 𝓛, (∀ i, U i ∈ sphericalHarmonic 6 3) ∧
      (∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
        (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) ∧
      (∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0) ∧
      (∀ i, F i ∈ sphericalHarmonic 6 3) ∧
      (∀ i : Fin 6, P i.castSucc = (c * b i) • U i + F i) ∧
      (∀ i j, ⟪U j, F i⟫ = 0) ∧
      (∑ i, ‖F i‖ ^ 2) = 2 / 693 * (s * v) * (245 - 35 * ℓ - 966 * η + 30240 * ε + 224 * Λ) := by
  intro S T R η ρ ε Λ b V P c
  let Q := fun i j => -18 * a i * δ j - 16 * ((δ i - δ j) * a j - (S * δ i - T) / 6)
  obtain ⟨U, hU, he, ho⟩ := self_odd_cubic_basis e
  obtain ⟨F, hF, hf, hP, hn⟩ := self_re_mass hu hA hs hδ hv ha hα
  refine ⟨U, F, hU, he, ho, hF, ?_, ?_, hn⟩
  · have hc : c * Real.sqrt (6237 / 16) = Real.sqrt s := by
      unfold c
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 16 * s / 6237)]
      congr 1
      ring
    intro i
    refine Lp.ext ((hP i).trans ?_)
    filter_upwards [he i, Lp.coeFn_add ((c * b i) • U i) (F i),
      Lp.coeFn_smul (c * b i) (U i)] with ξ h₁ h₂ h₃
    rw [h₂, Pi.add_apply, h₃, Pi.smul_apply, smul_eq_mul, h₁, ← hc]
    ring
  · exact fun i j => self_odd_strong_orthogonal e i j (Real.sqrt s)
      (fun k => Q i k - Q i i / 4) (he j) (hf i) (hF i)

end HarmonicMap
