module

public import P2.Work_f6
public import P2.Work_f4main

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The three retained-column estimates: the pairing lower bound (F4), the remainder pairing
bound (F5) and the mean identity (F6). -/
theorem seven_combine_prep (hu : IsSmoothLink 6 k u) {N : (𝔼 6) →L[ℝ] 𝔼 k} {w₀ : 𝔼 k} {a : 𝔼 6}
    {χ₀ σ β : ℝ} {b : 𝔼 k} (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0)
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ}
    (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0) (hc0 : ∀ i, 0.086 ≤ c i)
    (hc1 : ∑ i, (c i - 0.36) ^ 2 ≤ 0.10669) (hcL : 2.52 ≤ ∑ i, c i) (hcS : ∑ i, c i ≤ 2.5279)
    (hσ9884 : 0.9884 ≤ σ) (hσ2 : 0.976944 ≤ σ ^ 2)
    (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0.6 * σ)
    (hres : ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) ≤ 0.02306)
    (hw : ‖w₀‖ ^ 2 ≤ 0.00865)
    {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ} (hs : QuadraticSplit (fun ξ => (⟪u ξ, b⟫ : ℝ)) β T h)
    {G H : ℝ} (hGnn : 0 ≤ G) (hHnn : 0 ≤ H)
    (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
    (hH2 : H ^ 2 = ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))) :
    (0.6 * β ^ 2 + 0.5169 * G ^ 2 - 0.098 * (|β| * G) - 0.00792 * (|β| + 5.197 * G) ^ 2
        ≤ ∫ ξ, ⟪u ξ, N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
      ∧ |∫ ξ, ⟪u ξ, N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6))|
        ≤ 0.0973 * ((|β| + 5.197 * G) * H)
      ∧ ∃ E₁ : ℝ, (∫ ξ, ⟪u ξ, b⟫ * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ ∂(sphereMeasure (𝔼 6)))
          = (0.6 * σ + ⟪sphereAverage u, w₀⟫ - χ₀) * β + E₁ ∧
        E₁ ^ 2 ≤ 0.0124 * ((∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))) := by
  refine ⟨pairing_low_ge hu hs hN hc0 hc1 hcL hcS hσ9884 hp hGnn hG2, ?_,
    mean_term_eq hu hb1 hs hN hcS hσ2 hp w₀ a χ₀ hw hres⟩
  have hF5 := pairing_high_sq_le hu hs hN hcS hσ2 hp hGnn hG2
  rw [abs_le]
  refine abs_le_of_sq_le_sq' ?_ (by positivity)
  rw [← hH2] at hF5
  calc (∫ ξ, ⟪u ξ, N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ 0.0973 ^ 2 * ((|β| + 5.197 * G) ^ 2 * H ^ 2) := hF5
    _ = (0.0973 * ((|β| + 5.197 * G) * H)) ^ 2 := by ring

end HarmonicMap
