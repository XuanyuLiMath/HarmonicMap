module

public import P2.SevenScalar

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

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

/-- The scalar combination of the omitted column: the energy form `(1)` is nonnegative. -/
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

end HarmonicMap
