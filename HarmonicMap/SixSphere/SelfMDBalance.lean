module

public import HarmonicMap.SixSphere.SelfMDEven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The comparison with the four rows of (EV7)

III.6B.3 of `main.tex`. The width bound of (G19) places
the singular frame in the range required for (FI2).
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem md_width {w : ℝ} (hw : w < 0.059) : Real.sqrt w < 0.243 := by
  rcases le_or_gt w 0 with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos h]
    norm_num
  nlinarith only [Real.sq_sqrt h.le, hw]

/-- The comparison for independent choices of the two angular weights. -/
theorem self_md_balance {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α x : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hP : selfLTBalance u e f α x) :
    let a := e (Fin.last 6)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    let π₀ := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let m₁ := π₀ (sphereAverage u)
    let b := π₀ ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let v := m₁ + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    p < 1 → g < 5 / 3 → spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059 →
    selfMDBalance u e f α x := by
  intro a M₀ m S₀ p π₀ m₁ b v g hp hg hs
  unfold selfMDBalance
  intro M₀' ρ₀ S₀' p' a' b₀ π₀' b' v' g' β y₀ R l δ j hB d₀ χ δ₁ a₀ d s₀ ℓ w m' c
    γ t C M D Ps ζ ζ' C₁ C₀ hw hw' hc hc₀ hb
  have h := self_md_even hu e f α hA l R δ hB ζ ζ' C₁ C₀ hw' hp hg (md_width hs)
  exact le_trans (add_le_add (add_le_add h le_rfl) le_rfl) (hP ζ C₁ C₀ hw hc hc₀ hb)

end HarmonicMap
