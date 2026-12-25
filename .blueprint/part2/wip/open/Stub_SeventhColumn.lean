module

public import P2.DefsQuadraticSplit
public import HarmonicMap.SixSphere.EightColumns
public import HarmonicMap.Defs.LinkResidual

/-! STUB: the statement F9, to be proved in SeventhColumn.lean. -/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

theorem seventh_column_ge (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {N : (𝔼 6) →L[ℝ] 𝔼 k} {w₀ : 𝔼 k} {a : 𝔼 6}
    {χ₀ σ Z : ℝ} {b : 𝔼 k} (hb : ‖b‖ = 1) (hNb : ∀ v, ⟪N v, b⟫ = 0)
    (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0)
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ}
    (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0)
    (hc0 : ∀ i, 0.086 ≤ c i ∧ c i ≤ 0.6326) (hc1 : ∑ i, (c i - 0.36) ^ 2 ≤ 0.10669)
    (hcL : 2.52 ≤ ∑ i, c i) (hcS : ∑ i, c i ≤ 2.5279) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hσ2 : 0.976944 ≤ σ ^ 2) (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0.6 * σ)
    (hres : ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) ≤ 0.02306)
    (ha : ‖a‖ ^ 2 ≤ 0.006624) (hw : ‖w₀‖ ^ 2 ≤ 0.00865)
    (haw : 46 / 9 * ‖a‖ ^ 2 ≤ 6.25 * ‖w₀‖ ^ 2)
    (hwb : ⟪w₀, b⟫ = 1.55 / σ * ⟪sphereAverage u, b⟫) (hwu : ⟪sphereAverage u, w₀⟫ ≤ 0.0056 * σ)
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 0.16) (hχ : 1 + 0.23 * Z ≤ χ₀)
    (hmean : ∀ T h G H, QuadraticSplit (fun ξ => (⟪u ξ, b⟫ : ℝ)) ⟪sphereAverage u, b⟫ T h →
      0 ≤ G → 0 ≤ H → G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) →
      H ^ 2 = ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) →
      36 * ⟪sphereAverage u, b⟫ ^ 2 ≤ Z * (3.276 * G + 9.896 * H) ^ 2) :
    scalarJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫)
      ≤ shiftedJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ • b
          - ⟪u ξ, b⟫ • columnField u N w₀ a χ₀ ξ) := by
  sorry

end HarmonicMap
