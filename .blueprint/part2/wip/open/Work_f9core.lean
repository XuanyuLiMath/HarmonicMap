module

public import P2.Work_f7
public import P2.Work_f8b
public import P2.Work_f6
public import P2.Work_f4main
public import P2.Work_f9scalar
public import P2.Work_f9j
public import HarmonicMap.LinearAlgebra.OrthonormalTrace

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The seventh-column energy form `(1)` is nonnegative. -/
theorem seventh_column_nonneg (hu : IsSmoothLink 6 k u) {N : (𝔼 6) →L[ℝ] 𝔼 k} {w₀ : 𝔼 k}
    {a : 𝔼 6} {χ₀ σ Z β : ℝ} {b : 𝔼 k} (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0)
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ}
    (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0)
    (hc0 : ∀ i, 0.086 ≤ c i ∧ c i ≤ 0.6326) (hc1 : ∑ i, (c i - 0.36) ^ 2 ≤ 0.10669)
    (hcL : 2.52 ≤ ∑ i, c i) (hcS : ∑ i, c i ≤ 2.5279) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hσ2 : 0.976944 ≤ σ ^ 2) (hσ9884 : 0.9884 ≤ σ)
    (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0.6 * σ)
    (hres : ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) ≤ 0.02306)
    (ha : ‖a‖ ^ 2 ≤ 0.006624) (hw : ‖w₀‖ ^ 2 ≤ 0.00865) (haw : 46 / 9 * ‖a‖ ^ 2 ≤ 6.25 * ‖w₀‖ ^ 2)
    (hwb : ⟪w₀, b⟫ = 1.55 / σ * β) (hwu : ⟪sphereAverage u, w₀⟫ ≤ 0.0056 * σ)
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 0.16) (hχ : 1 + 0.23 * Z ≤ χ₀) (hχpos : 0 < χ₀)
    (hmean : ∀ T h G H, QuadraticSplit (fun ξ => (⟪u ξ, b⟫ : ℝ)) β T h →
      0 ≤ G → 0 ≤ H → G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) →
      H ^ 2 = ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) →
      36 * β ^ 2 ≤ Z * (3.276 * G + 9.896 * H) ^ 2)
    {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ} (hs : QuadraticSplit (fun ξ => (⟪u ξ, b⟫ : ℝ)) β T h)
    (hysm : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)))
    (h1 : ∀ v : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * ⟪u ξ, b⟫ ∂(sphereMeasure (𝔼 6)) = 0)
    {G H : ℝ} (hGnn : 0 ≤ G) (hHnn : 0 ≤ H)
    (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
    (hH2 : H ^ 2 = ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
    {g₀ : 𝔼 6} (hadj : ∀ ξ : 𝔼 6, (⟪N ξ, w₀⟫ : ℝ) = ⟪ξ, g₀⟫)
    (hg0norm : ‖g₀‖ ^ 2 ≤ 0.6326 * ‖w₀‖ ^ 2) :
    0 ≤ 5 / 3 * (∫ ξ, gradNormSq (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)) ξ
          ∂(sphereMeasure (𝔼 6)))
      + (∫ ξ, ⟪u ξ, b⟫ ^ 2 * (12.5 * ⟪N ξ, w₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
          - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2) ∂(sphereMeasure (𝔼 6)))
      + (∫ ξ, (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
          - 3 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2) ∂(sphereMeasure (𝔼 6)))
      + 12 * (∫ ξ, ⟪u ξ, N ξ⟫ * (⟪u ξ, b⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6)))
      + (6.25 * ‖w₀‖ ^ 2 - 2 / 3 * ‖a‖ ^ 2 - 23 / 4 * (∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2)
          - 0.13) * (∫ ξ, ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
      - 12.5 * ⟪w₀, b⟫
          * (∫ ξ, ⟪u ξ, b⟫ * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ ∂(sphereMeasure (𝔼 6))) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  -- the component bounds
  have hF8b := product_part_ge hs hysm h1 a g₀ χ₀
  have hF4 := pairing_low_ge hu hs hN (fun i => (hc0 i).1) hc1 hcL hcS hσ9884 hp hGnn hG2
  have hF5 := pairing_high_sq_le hu hs hN hcS hσ2 hp hGnn hG2
  obtain ⟨E₁, hcoleq, hE1⟩ := mean_term_eq hu hb1 hs hN hcS hσ2 hp w₀ a χ₀ hw hres
  -- `|I2'| ≤ 0.0973 (|β| + 5.197 G) H`
  have hI2abs : |∫ ξ, ⟪u ξ, N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6))|
      ≤ 0.0973 * ((|β| + 5.197 * G) * H) := by
    rw [abs_le]
    refine abs_le_of_sq_le_sq' ?_ (by positivity)
    rw [← hH2] at hF5
    calc (∫ ξ, ⟪u ξ, N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6))) ^ 2
        ≤ 0.0973 ^ 2 * ((|β| + 5.197 * G) ^ 2 * H ^ 2) := hF5
      _ = (0.0973 * ((|β| + 5.197 * G) * H)) ^ 2 := by ring
  have hχpos : (0 : ℝ) < χ₀ := by linarith [hχ, hZ0]
  have cp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) :=
    cu.inner (N.continuous.comp continuous_subtype_val)
  have cq := continuous_sphere_quadratic T
  have cy : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), b⟫ : ℝ) :=
    cu.inner continuous_const
  have ch : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) :=
    continuous_sphere_restrict hs.smooth.continuousOn
  -- `I4 = I1 + I2'`
  have hI4split : (∫ ξ, ⟪u ξ, N ξ⟫ * (⟪u ξ, b⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6)))
      = (∫ ξ, ⟪u ξ, N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, ⟪u ξ, N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6)) := by
    have cz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (β + ⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) :=
      continuous_const.add cq
    have ip1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ⟪u (ξ : 𝔼 6), N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cp.mul (cz.pow 2))
    have ip2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ⟪u (ξ : 𝔼 6), N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cp.mul (ch.mul cz))
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
        ⟪u ξ, N ξ⟫ * (⟪u ξ, b⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
        = ⟪u ξ, N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
          + ⟪u ξ, N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) := fun ξ => by rw [hs.eq (ξ : 𝔼 6)]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add ip1 ip2]
  -- `Ycol = β² + G² + H²`
  have hYcoleq : (∫ ξ, (⟪u ξ, b⟫ : ℝ) ^ 2 ∂(sphereMeasure (𝔼 6))) = β ^ 2 + G ^ 2 + H ^ 2 := by
    rw [hs.integral_sq, ← hG2, ← hH2]
  -- `I2int = second`
  have hI2eq : (∫ ξ, ⟪u ξ, b⟫ ^ 2 * (12.5 * ⟪N ξ, w₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
          - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2) ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪u ξ, b⟫ ^ 2 * (12.5 * ⟪(ξ : 𝔼 6), g₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
          - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2) ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only [hadj])
  rw [← hI2eq] at hF8b
  -- `hβ36` from `hmean`
  have hβ36 := hmean T h G H hs hGnn hHnn hG2 hH2
  -- the `J` bounds
  obtain ⟨hJ, hJ5, hJp, hJ5p⟩ := seven_J_bounds hs hGnn hHnn hG2 hH2 ha hg0norm hw
  have hE1' : E₁ ^ 2 ≤ 0.0124 * (G ^ 2 + H ^ 2) := by rw [hG2, hH2]; exact hE1
  have hSle : (∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2) ≤ 2.5279 := by rw [hScard]; exact hcS
  exact seven_column_final hGnn hHnn hσ0 hσ1 hσ2 hZ0 hZ1 hχ hχpos
    hSle (sq_nonneg ‖a‖) haw hwu hwb hF8b hI4split hcoleq hYcoleq hβ36
    hJ hJ5 hJp hJ5p hF4 hI2abs hE1'

end HarmonicMap
