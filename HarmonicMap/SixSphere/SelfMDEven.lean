module

public import HarmonicMap.SixSphere.SelfMDEV

/-!
# The signed comparison after (EV7)

III.6B.3 of `main.tex`. Only the negative varying cost changes.
The interaction with the fixed shift retains its sign.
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

/-- Compare the two even energies using the projected and full estimates. -/
theorem self_md_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (l Rm δ hB w w' C C₀ : ℝ) (hw : 1 < w') {s : ℝ} :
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
    let δ₀ := 0.05 + 0.19 * p ^ 2
    let c := max (40 * s - 6.72) 0
    p < 1 → g < 5 / 3 → s < 0.243 →
    selfMDEven u e f α l Rm δ hB δ₀ c w w' C C₀ ≤ selfLTEven u e f α l Rm δ hB δ₀ c w C C₀ := by
  intro a M₀ m S₀ p π₀ m₁ b v g δ₀ c hp hg hm
  have h := self_md_ev hu e f α hA w' hw b v hp hg hm
  unfold selfMDEven selfLTEven
  exact add_le_add (add_le_add (add_le_add le_rfl (sub_le_sub_left h _)) le_rfl) le_rfl

end HarmonicMap
