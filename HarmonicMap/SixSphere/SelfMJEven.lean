module

public import HarmonicMap.Defs.SelfMJBalance
public import HarmonicMap.SixSphere.SelfMJCompare
public import HarmonicMap.SixSphere.SelfMJCombine
public import HarmonicMap.SixSphere.SelfMGLink
public import HarmonicMap.SixSphere.SelfMGIdentity
import Mathlib.Tactic.Positivity

/-!
# The three radial bounds on the smooth link

III.6B.4 and III.7C.1 of `main.tex`. Apply (ET2) on each
centered profile. There is no cost for lowering its derivative
coefficient since the energy is nonnegative.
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

/-- Replace the angular energies of the smooth link by the three constant rows. -/
theorem self_mj_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (l Rm δ hB δ₀ c C C₀ H : ℝ) :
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
    let ν := g / (4 * C)
    let ξ := g / (4 * selfLQY p g δ₀ c)
    let ζ := g / (4 * selfLQZ p g δ₀ c)
    p ≤ 1 →
    0 ≤ ν → 0 ≤ ξ → ξ ≤ ζ →
    0.87 ≤ 1 - 8.30 * (1.5 * ν + 0.40 * ξ) →
    0.885 ≤ 1 - 8.30 * (0.60 * ν + 0.98 * ξ + 0.63 * ζ) →
    0.90 ≤ 1 - 8.30 * (0.15 * ν + (6 / 7) * ζ) →
    (∀ x ∈ Icc (0 : ℝ) 1, H ≤ selfMIH (p ^ 2) Rm ν ξ x) →
    selfMJEven u e f α l Rm δ hB δ₀ c C C₀ H ≤
      selfMFEven u e f α l Rm δ hB δ₀ c 1.5 2 C C₀ 0.16 0 0 := by
  intro a M₀ m S₀ p π₀ m₁ b v g ν ξ ζ hp hν hξ hζ he hf hk hH
  have hp₀ : 0 ≤ p := by unfold p; positivity
  let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
  obtain ⟨hs₀, ht₀, -⟩ := self_ak_matched_scale α
  obtain ⟨hh, hh', hs, hn, hs', hn', -⟩ := self_lf_profiles hu e f h₀ S₀ hs₀ ht₀
  obtain ⟨eh, es, en⟩ := self_mg_link hu e f α hA
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
  let F := fun (z : ℝ) (η : 𝕋) => ι (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
  let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
    (⟪u (F z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
  let D₁₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
    ⟪conformalField u a (F z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
  let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
  let E₁ := fun t => (1 / 2 : ℝ) • (D₁₁ t - D₁₁ (-t))
  have ht := self_mj_combine a ha O E₁ S₀ h₀ p l Rm (δ ^ 2 / (4.52 - 2.23 * p ^ 2))
    (hB + 0.494 * p ^ 2 * Real.sqrt g) g δ₀ c C H hp₀ hp hh hh' hs hn hs' hn'
    hν hξ hζ he hf hk ((mul_nonneg self_mg_positive.le (sq_nonneg _)).trans eh)
    ((mul_nonneg self_mg_positive.le (sq_nonneg _)).trans es)
    ((mul_nonneg self_mg_positive.le (sq_nonneg _)).trans en) hH
  unfold selfMJEven selfMFEven selfMFMean
  exact self_mj_compare _ g C _ _ _ _ _ _ _ _ _ _ _ _ ht

end HarmonicMap
