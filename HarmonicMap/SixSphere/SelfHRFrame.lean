module

public import HarmonicMap.SixSphere.SelfHRComparison
public import HarmonicMap.SixSphere.SelfHRParameters
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The strong comparison after spherical allocation

III.4G.4 and III.6A.1 of `main.tex`. Specialize both degree-two
coefficients and the two spherical multipliers before applying the
comparison in the singular frame.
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

/-- Use the spherical inequality at the degree-two weight selected by the spread. -/
theorem self_hr_frame {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 12.48 →
      selfWSBase u e f α + selfWSPenalty u e f x T U (selfWSScale u e f α) γ ≤ 0) :
    let n := e (Fin.last 6)
    let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let m := π₀ (sphereAverage u)
    let b := π₀ B₀
    let v := m + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    g < 5 / 3 → selfHRBalance u e f α x := by
  intro n B₀ π₀ m b v g hg
  let β := (⟪B₀, f (Fin.last 6)⟫ : ℝ)
  let Y := 10 * (⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * β)
  let R := selfWRSixR β Y
  let L := 10 * α (Fin.last 6) ^ 2
  have hr : 0 ≤ R := by unfold R selfWRSixR; positivity
  have hl : 0 ≤ L := by unfold L; positivity
  have hσ : 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2 ≤ 1 := by
    unfold g at hg
    linarith only [hg, sq_nonneg ‖v‖]
  unfold selfHRBalance
  intro M₀ ρ₀ S₀ p _ _ _ _ _ _ _ σ₀ a₀ b₀ ℓ l w δ t ν D H
  have hm : w ≤ 0.243 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith only [hv]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ :=
    self_hr_parameters ‖b‖ ‖v‖ p R L w hr hl (Real.sqrt_nonneg _) hm
  have hi := self_hr_comparison hu e f hA hα hs hx hsq hT h₀ hM hU hU'
    (g := g) (a₀ := a₀) (b := b₀) (δ := δ) (σ₀ := σ₀)
    h₁ h₂ h₃ h₄ h₅ h₆ h₈ h₇ h₉
  exact ⟨hg, hσ, hi.1, (add_le_add le_rfl hi.2).trans
    (hw (12.48 - δ) (sub_nonneg.mpr h₆) (sub_le_self _ h₅))⟩

end HarmonicMap
