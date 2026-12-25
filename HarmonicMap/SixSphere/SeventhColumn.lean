module

public import HarmonicMap.SixSphere.SeventhMean
public import HarmonicMap.SixSphere.SeventhPairings
public import HarmonicMap.SixSphere.SeventhProduct
public import HarmonicMap.SixSphere.SeventhExcess
public import HarmonicMap.SixSphere.SevenScalar
public import HarmonicMap.LinearAlgebra.OrthonormalTrace

/-!
# An omitted column of the test (E.20)

`main.tex` lines 2424–2551. For a unit target vector `b` perpendicular to the range of the first
harmonic the omitted column of the seven-column test has at least the energy of its scalar part.
The estimates for the pairings are collected in a quadratic form in `(|β|, G, H)`, which is
nonnegative by `seven_column_scalar`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

section

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The three retained-column estimates: the pairing lower bound, the remainder pairing
bound and the mean identity. -/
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

end

/-- The `L²` bound of the mean error term. -/
theorem E_sq_scalar_bound {σ E₁ G H : ℝ} (hσ2 : 0.976944 ≤ σ ^ 2)
    (hE1 : E₁ ^ 2 ≤ 0.0124 * (G ^ 2 + H ^ 2)) : (19.375 / σ * E₁) ^ 2 ≤ 4.8 * (G ^ 2 + H ^ 2) := by
  have hcoef : (19.375 / σ) ^ 2 ≤ 387 := by
    rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < σ ^ 2)]
    nlinarith [hσ2]
  calc (19.375 / σ * E₁) ^ 2 = (19.375 / σ) ^ 2 * E₁ ^ 2 := by rw [mul_pow]
    _ ≤ (19.375 / σ) ^ 2 * (0.0124 * (G ^ 2 + H ^ 2)) :=
        mul_le_mul_of_nonneg_left hE1 (sq_nonneg _)
    _ ≤ 387 * (0.0124 * (G ^ 2 + H ^ 2)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ ≤ 4.8 * (G ^ 2 + H ^ 2) := by nlinarith [sq_nonneg G, sq_nonneg H]

/-- The lower bound of the mean coefficient. -/
theorem M_scalar_bound {σ χ₀ uw β : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hχpos : 0 < χ₀)
    (huw : uw ≤ 0.0056 * σ) :
    19.375 * (χ₀ - 0.6056) * β ^ 2 ≤ 19.375 / σ * (χ₀ - 0.6 * σ - uw) * β ^ 2 := by
  have hbr : 0 ≤ χ₀ * (1 - σ) + 0.0056 * σ - uw := by
    have h1 : 0 ≤ χ₀ * (1 - σ) := mul_nonneg hχpos.le (by linarith)
    linarith [h1, huw]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hσ0]
  have hdiff : 19.375 * (χ₀ - 0.6 * σ - uw) * β ^ 2 - 19.375 * (χ₀ - 0.6056) * β ^ 2 * σ
      = 19.375 * β ^ 2 * (χ₀ * (1 - σ) + 0.0056 * σ - uw) := by ring
  linarith [hdiff, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 19.375) (sq_nonneg β)) hbr]

/-- The scalar combination of the omitted column: the energy form is nonnegative. -/
theorem seven_column_final {Igrad I2int I3int I4int Ycol Icol I1 I2p E₁ β G H χ₀ σ S na2 nw2
    uw wb Z J J5 Jp J5p : ℝ}
    (hGnn : 0 ≤ G) (hHnn : 0 ≤ H) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hσ2 : 0.976944 ≤ σ ^ 2)
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 0.16) (hχ : 1 + 0.23 * Z ≤ χ₀) (hχpos : 0 < χ₀) (hS : S ≤ 2.5279)
    (_hna2 : 0 ≤ na2) (haw : 46 / 9 * na2 ≤ 6.25 * nw2) (huw : uw ≤ 0.0056 * σ)
    (hwb : wb = 1.55 / σ * β)
    (hF8b : 169 / 12 * χ₀ ^ 2 * (β ^ 2 + G ^ 2 + H ^ 2) - 70 / 3 * χ₀ ^ 2 * β ^ 2
          + 50 / 3 * χ₀ ^ 2 * H ^ 2 + χ₀ * (197 / 3 * J + 99 / 2 * J5) + 25 * Jp + 25 / 2 * J5p
          + 6 * J + 6 * χ₀ * (β ^ 2 + G ^ 2) - 3 * (β ^ 2 + G ^ 2)
          - 40 / 9 * na2 * (β ^ 2 + G ^ 2 + H ^ 2)
        ≤ 5 / 3 * Igrad + I2int + I3int)
    (hI4 : I4int = I1 + I2p) (hcol : Icol = (0.6 * σ + uw - χ₀) * β + E₁)
    (hYcol : Ycol = β ^ 2 + G ^ 2 + H ^ 2) (hβ36 : 36 * β ^ 2 ≤ Z * (3.276 * G + 9.896 * H) ^ 2)
    (hJ : |J| ≤ 0.0375 * (G * H)) (hJ5 : |J5| ≤ 0.0815 * H ^ 2) (hJp : |Jp| ≤ 0.0341 * (G * H))
    (hJ5p : |J5p| ≤ 0.074 * H ^ 2)
    (hI1 : 0.6 * β ^ 2 + 0.5169 * G ^ 2 - 0.098 * (|β| * G) - 0.00792 * (|β| + 5.197 * G) ^ 2 ≤ I1)
    (hI2 : |I2p| ≤ 0.0973 * ((|β| + 5.197 * G) * H)) (hE1 : E₁ ^ 2 ≤ 0.0124 * (G ^ 2 + H ^ 2)) :
    0 ≤ 5 / 3 * Igrad + I2int + I3int + 12 * I4int
      + (6.25 * nw2 - 2 / 3 * na2 - 23 / 4 * S - 0.13) * Ycol - 12.5 * wb * Icol := by
  have hE4 := seven_column_scalar (β := β) (G := G) (H := H) (χ₀ := χ₀) (Z := Z) (S := S)
    (J := J) (J5 := J5) (J' := Jp) (J5' := J5p) (I1 := I1) (I2 := I2p)
    (E := 19.375 / σ * E₁) (M := 19.375 / σ * (χ₀ - 0.6 * σ - uw) * β ^ 2)
    hGnn hHnn hZ0 hZ1 hχ hS hβ36 hJ hJ5 hJp hJ5p hI1 hI2
    (E_sq_scalar_bound hσ2 hE1) (M_scalar_bound hσ0 hσ1 hχpos huw)
  have hpos2 : 0 ≤ (6.25 * nw2 - 46 / 9 * na2) * (β ^ 2 + G ^ 2 + H ^ 2) :=
    mul_nonneg (by linarith [haw]) (by positivity)
  have hid : 5 / 3 * Igrad + I2int + I3int + 12 * I4int
        + (6.25 * nw2 - 2 / 3 * na2 - 23 / 4 * S - 0.13) * Ycol - 12.5 * wb * Icol
      = (169 / 12 * χ₀ ^ 2 * (β ^ 2 + G ^ 2 + H ^ 2) - 70 / 3 * χ₀ ^ 2 * β ^ 2
            + 50 / 3 * χ₀ ^ 2 * H ^ 2 + χ₀ * (197 / 3 * J + 99 / 2 * J5) + 25 * Jp + 25 / 2 * J5p
            + 6 * J + 12 * I1 + 12 * I2p + 6 * χ₀ * (β ^ 2 + G ^ 2) - 3 * (β ^ 2 + G ^ 2)
            - (0.13 + 23 / 4 * S) * (β ^ 2 + G ^ 2 + H ^ 2)
            + 19.375 / σ * (χ₀ - 0.6 * σ - uw) * β ^ 2 - β * (19.375 / σ * E₁))
        + (6.25 * nw2 - 46 / 9 * na2) * (β ^ 2 + G ^ 2 + H ^ 2)
        + (5 / 3 * Igrad + I2int + I3int
          - (169 / 12 * χ₀ ^ 2 * (β ^ 2 + G ^ 2 + H ^ 2) - 70 / 3 * χ₀ ^ 2 * β ^ 2
            + 50 / 3 * χ₀ ^ 2 * H ^ 2 + χ₀ * (197 / 3 * J + 99 / 2 * J5) + 25 * Jp + 25 / 2 * J5p
            + 6 * J + 6 * χ₀ * (β ^ 2 + G ^ 2) - 3 * (β ^ 2 + G ^ 2)
            - 40 / 9 * na2 * (β ^ 2 + G ^ 2 + H ^ 2))) := by
    rw [hI4, hcol, hwb, hYcol]; ring
  linarith [hE4, hpos2, hF8b, hid]

section

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The seventh-column energy form is nonnegative. -/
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
  have hF8b := product_part_ge hs hysm h1 a g₀ χ₀
  obtain ⟨hF4, hI2abs, E₁, hcoleq, hE1⟩ :=
    seven_combine_prep (w₀ := w₀) (a := a) (χ₀ := χ₀) hu hb1 hN (fun i => (hc0 i).1) hc1 hcL hcS
      hσ9884 hσ2 hp hres hw hs hGnn hHnn hG2 hH2
  have cp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) :=
    cu.inner (N.continuous.comp continuous_subtype_val)
  have cq := continuous_sphere_quadratic T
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
  -- the second integral written with the adjoint vector
  have hI2eq : (∫ ξ, ⟪u ξ, b⟫ ^ 2 * (12.5 * ⟪N ξ, w₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
          - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2) ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪u ξ, b⟫ ^ 2 * (12.5 * ⟪(ξ : 𝔼 6), g₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
          - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2) ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only [hadj])
  rw [← hI2eq, ← hG2, ← hH2] at hF8b
  have hβ36 := hmean T h G H hs hGnn hHnn hG2 hH2
  obtain ⟨hJ, hJ5, hJp, hJ5p⟩ := seven_J_bounds hs hGnn hHnn hG2 hH2 ha hg0norm hw
  have hE1' : E₁ ^ 2 ≤ 0.0124 * (G ^ 2 + H ^ 2) := by rw [hG2, hH2]; exact hE1
  have hScard : (∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2) = ∑ i, c i := by
    have hsum := sum_normSq_apply_orthonormalBasis (EuclideanSpace.basisFun (Fin 7) ℝ) e N
    simp only [EuclideanSpace.basisFun_apply] at hsum
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← real_inner_self_eq_norm_sq, hN i i]; simp
  have hSle : (∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2) ≤ 2.5279 := by rw [hScard]; exact hcS
  exact seven_column_final hGnn hHnn hσ0 hσ1 hσ2 hZ0 hZ1 hχ hχpos
    hSle (sq_nonneg ‖a‖) haw hwu hwb hF8b hI4split hcoleq hYcoleq hβ36
    hJ hJ5 hJp hJ5p hF4 hI2abs hE1'

end

section

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The omitted column of the seven-column test has at least the energy of its scalar part. -/
theorem seventh_column_ge (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {N : (𝔼 6) →L[ℝ] 𝔼 k} {w₀ : 𝔼 k} {a : 𝔼 6}
    {χ₀ σ Z : ℝ} {b : 𝔼 k} (hb : ‖b‖ = 1) (hNb : ∀ v, ⟪N v, b⟫ = 0)
    (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0) {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ}
    (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0)
    (hc0 : ∀ i, 0.086 ≤ c i ∧ c i ≤ 0.6326) (hc1 : ∑ i, (c i - 0.36) ^ 2 ≤ 0.10669)
    (hcL : 2.52 ≤ ∑ i, c i) (hcS : ∑ i, c i ≤ 2.5279) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hσ2 : 0.976944 ≤ σ ^ 2) (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0.6 * σ)
    (hres : ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) ≤ 0.02306)
    (ha : ‖a‖ ^ 2 ≤ 0.006624) (hw : ‖w₀‖ ^ 2 ≤ 0.00865) (haw : 46 / 9 * ‖a‖ ^ 2 ≤ 6.25 * ‖w₀‖ ^ 2)
    (hwb : ⟪w₀, b⟫ = 1.55 / σ * ⟪sphereAverage u, b⟫) (hwu : ⟪sphereAverage u, w₀⟫ ≤ 0.0056 * σ)
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 0.16) (hχ : 1 + 0.23 * Z ≤ χ₀)
    (hmean : ∀ T h G H, QuadraticSplit (fun ξ => (⟪u ξ, b⟫ : ℝ)) ⟪sphereAverage u, b⟫ T h →
      0 ≤ G → 0 ≤ H → G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) →
      H ^ 2 = ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) →
      36 * ⟪sphereAverage u, b⟫ ^ 2 ≤ Z * (3.276 * G + 9.896 * H) ^ 2) :
    scalarJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫)
      ≤ shiftedJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ • b
          - ⟪u ξ, b⟫ • columnField u N w₀ a χ₀ ξ) := by
  have hUc := hu.contDiffOn
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hUc.continuousOn
  -- `y = ⟨u, b⟩`, its mean `β = ⟨ū, b⟩`, and the splitting
  have hysm : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    hUc.inner ℝ contDiffOn_const
  have h1 : ∀ v : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * ⟪u ξ, b⟫ ∂(sphereMeasure (𝔼 6)) = 0 := fun v => by
    rw [sphere_integral_inner_mul_inner (d := 6) hUc v b, hb1 v, zero_div]
  have hyβ : ∫ ξ, (⟪u ξ, b⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) = ⟪sphereAverage u, b⟫ := by
    have h := integral_inner (𝕜 := ℝ) (integrable_sphere_of_continuous 6 _ cu) b
    calc ∫ ξ, (⟪u ξ, b⟫ : ℝ) ∂(sphereMeasure (𝔼 6))
        = ∫ ξ, (⟪b, u ξ⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun ξ => real_inner_comm _ _)
      _ = ⟪b, ∫ ξ, u ξ ∂(sphereMeasure (𝔼 6))⟫ := h
      _ = ⟪sphereAverage u, b⟫ := by rw [real_inner_comm]; rfl
  obtain ⟨T, h, hs⟩ := exists_quadraticSplit hysm h1 hyβ
  -- the two norms
  obtain ⟨G, hGdef⟩ : ∃ G, G = √(∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H, H = √(∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))) := ⟨_, rfl⟩
  have hGnn : 0 ≤ G := hGdef ▸ Real.sqrt_nonneg _
  have hHnn : 0 ≤ H := hHdef ▸ Real.sqrt_nonneg _
  have hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [hGdef, Real.sq_sqrt (integral_nonneg fun ξ => sq_nonneg _)]
  have hH2 : H ^ 2 = ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [hHdef, Real.sq_sqrt (integral_nonneg fun ξ => sq_nonneg _)]
  -- `S = ∑ cᵢ` and the pointwise bound on `N`
  have hNframe : ∀ v : 𝔼 6, ‖N v‖ ^ 2 = ∑ i, c i * ⟪v, e i⟫ ^ 2 := fun v => by
    conv_lhs => rw [← e.sum_repr' v]
    rw [map_sum, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, inner_sum, real_inner_smul_left, real_inner_smul_right, hN, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [real_inner_comm (e i) v]; ring
  have hNle : ∀ v : 𝔼 6, ‖N v‖ ^ 2 ≤ 0.6326 * ‖v‖ ^ 2 := fun v => by
    rw [hNframe v, ← e.sum_sq_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_comm (e i) v]
    exact mul_le_mul_of_nonneg_right (hc0 i).2 (sq_nonneg _)
  have hScard : ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2 = ∑ i, c i := by
    have hsum := sum_normSq_apply_orthonormalBasis (EuclideanSpace.basisFun (Fin 7) ℝ) e N
    simp only [EuclideanSpace.basisFun_apply] at hsum
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← real_inner_self_eq_norm_sq, hN i i]; simp
  have hNa : ∀ v : 𝔼 6, ‖v‖ ^ 2 ≤ ‖a‖ ^ 2 → 4 * ‖N v‖ ^ 2 ≤ 0.13 ^ 2 := fun v hv => by
    have := hNle v
    nlinarith [this, ha, hv, sq_nonneg (‖v‖)]
  set β : ℝ := ⟪sphereAverage u, b⟫ with hβdef
  have hσ9884 : 0.9884 ≤ σ := by nlinarith [hσ2, hσ0, sq_nonneg (σ - 0.9884)]
  -- adjoint vector `g₀`
  set g₀ : 𝔼 6 := (N).adjoint w₀ with hg0def
  have hadj : ∀ ξ : 𝔼 6, (⟪N ξ, w₀⟫ : ℝ) = ⟪ξ, g₀⟫ := fun ξ => by
    rw [hg0def]; exact (ContinuousLinearMap.adjoint_inner_right N ξ w₀).symm
  have hg0norm : ‖g₀‖ ^ 2 ≤ 0.6326 * ‖w₀‖ ^ 2 := by
    have h1g : ‖g₀‖ ^ 2 = ⟪N g₀, w₀⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rewrite 2 [hg0def]
      exact ContinuousLinearMap.adjoint_inner_right N g₀ w₀
    have h2g : (‖g₀‖ ^ 2) ^ 2 ≤ ‖g₀‖ ^ 2 * (0.6326 * ‖w₀‖ ^ 2) := by
      have h3 := pow_le_pow_left₀ (sq_nonneg _) (h1g.le.trans (real_inner_le_norm _ _)) 2
      have h4 := mul_le_mul_of_nonneg_right (hNle g₀) (sq_nonneg ‖w₀‖)
      rw [mul_pow] at h3; nlinarith [h3, h4]
    rcases eq_or_lt_of_le (sq_nonneg ‖g₀‖) with h0 | h0
    · rw [← h0]; positivity
    · rw [pow_two (‖g₀‖ ^ 2)] at h2g; exact le_of_mul_le_mul_left h2g h0
  -- the excess with `z = β + ⟨ξ, T ξ⟩`
  have hF7 := seventh_excess_ge hu hharm N w₀ a χ₀ hb hNb
    (S := ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2) rfl hNa
    (z := fun ζ => β + ⟪ζ, T ζ⟫) (continuous_const.add (continuous_sphere_quadratic T))
  have hχpos : (0 : ℝ) < χ₀ := by linarith [hχ, hZ0]
  have hcombine := seventh_column_nonneg hu hb1 hN hc0 hc1 hcL hcS hσ0 hσ1 hσ2 hσ9884 hp hres ha
    hw haw hwb hwu hZ0 hZ1 hχ hχpos hmean hs hysm h1 hGnn hHnn hG2 hH2 hadj hg0norm
  exact sub_nonneg.mp (le_trans hcombine hF7)

end

end HarmonicMap
