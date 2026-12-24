module

public import HarmonicMap.SixSphere.SpreadBounds

/-!
# From the certificate to the variance

`main.tex` lines 3573–3726: a nonnegative certificate polynomial gives an upper bound for
`∫ (φ² - 2 r φ - c)²`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- From a nonnegative certificate `(C)` on `[0, a]`, a bound for `∫ (φ² - 2rφ - c)²`
(`main.tex` lines 3573–3726). -/
theorem integral_sq_le_of_lengthCertificate {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) {a : ℝ} (ha : 0 ≤ a) (hxa : ∀ i, x i ≤ a ^ 2)
    {r c ε lam e0 e1 q0 q1 q2 : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    (h : ∀ φ, 0 ≤ φ → φ ≤ a → 0 ≤ lengthCertificate r c ε lam e0 e1 q0 q1 q2 (spread x) φ) :
    ∫ ξ, (firstLength x ξ ^ 2 - 2 * r * firstLength x ξ - c) ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
      ≤ e0 + q0 * (2 * (∑ i, (x i - 1) ^ 2) / 63) + q1 * (8 * (∑ i, (x i - 1) ^ 3) / 693)
        + q2 * ((12 * (∑ i, (x i - 1) ^ 2) ^ 2 + 48 * ∑ i, (x i - 1) ^ 4) / 9009) := by
  set p : Fin 7 → ℝ := fun i => x i - 1 with hp
  set d := spread x with hddef
  have h0x : ∑ i, p i = 0 := by
    simp only [hp]
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hd2x : ∑ i, p i ^ 2 = 7 * d := by
    simp only [hp, hddef, spread]; field_simp
  have hp1x : ∀ i, -1 ≤ p i := fun i => by simp only [hp]; linarith [hx i]
  -- the mean-zero combination g
  obtain ⟨hgI, hgJ⟩ := zeroMean_add_smul (zeroMean_add_smul (zeroMean_add_smul (zeroMean_add_smul
      (zeroMean_powerForm_one h0x) (zeroMean_powerForm_two h0x) e1 q0)
      (zeroMean_powerForm_three h0x) 1 q1) (zeroMean_powerForm_four h0x) 1 q2)
      (zeroMean_lengthTest hp1x h0x hd2x hε) 1 lam
  -- continuity and integrability of `f`
  have hsc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => ∑ i, x i * (↑ξ : 𝔼 6) i ^ 2) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul
      (((EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).continuous.comp continuous_subtype_val).pow 2)
  have hflcont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => firstLength x ↑ξ) :=
    Real.continuous_sqrt.comp hsc
  have hf : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (firstLength x ↑ξ ^ 2 - 2 * r * firstLength x ↑ξ - c) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      ((((hflcont.pow 2).sub (continuous_const.mul hflcont)).sub continuous_const).pow 2)
  -- rewrite the bound into `p`-form and apply (E.V)
  have hAk : ∀ k : ℕ, (∑ i, (x i - 1) ^ k) = ∑ i, p i ^ k := fun k => rfl
  rw [hAk 2, hAk 3, hAk 4]
  refine integral_le_of_zeroMean hf ⟨hgI, hgJ⟩ _ (fun ξ => ?_)
  -- pointwise bound
  have hsumnn : 0 ≤ ∑ i, x i * (↑ξ : 𝔼 6) i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _)
  have hxsum : ∑ i, x i * (↑ξ : 𝔼 6) i ^ 2 = 1 + powerForm p 1 ↑ξ := by
    have he : ∑ i, x i * (↑ξ : 𝔼 6) i ^ 2
        = (∑ i, (↑ξ : 𝔼 6) i ^ 2) + ∑ i, p i ^ 1 * (↑ξ : 𝔼 6) i ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [hp]; ring
    rw [he, sum_sq_sphere ξ, powerForm]
  have ht : firstLength x ↑ξ ^ 2 = 1 + powerForm p 1 ↑ξ := by
    rw [firstLength, Real.sq_sqrt hsumnn, hxsum]
  have hφ0 : 0 ≤ firstLength x ↑ξ := Real.sqrt_nonneg _
  have hφa : firstLength x ↑ξ ≤ a := by
    rw [firstLength, show a = Real.sqrt (a ^ 2) from (Real.sqrt_sq ha).symm]
    apply Real.sqrt_le_sqrt
    calc ∑ i, x i * (↑ξ : 𝔼 6) i ^ 2 ≤ ∑ i, a ^ 2 * (↑ξ : 𝔼 6) i ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hxa i) (sq_nonneg _)
      _ = a ^ 2 := by rw [← Finset.mul_sum, sum_sq_sphere ξ, mul_one]
  have hpos : 0 < 1 + powerForm p 1 ↑ξ + ε := lengthTest_denom_pos hp1x hε ξ
  have hune : (1 + powerForm p 1 ↑ξ + ε) ≠ 0 := hpos.ne'
  have hS0 : 0 ≤ ∑ i, (1 + p i) * (p i - d) ^ 2 * (↑ξ : 𝔼 6) i ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by linarith [hp1x i]) (sq_nonneg _)) (sq_nonneg _)
  have hcert := h (firstLength x ↑ξ) hφ0 hφa
  have hkey : (e0 + e1 * powerForm p 1 ↑ξ + q0 * powerForm p 1 ↑ξ ^ 2 + q1 * powerForm p 1 ↑ξ ^ 3
        + q2 * powerForm p 1 ↑ξ ^ 4
        - (firstLength x ↑ξ ^ 2 - 2 * r * firstLength x ↑ξ - c) ^ 2
        + lam * (-(5 / 2) * powerForm p 1 ↑ξ / (1 + powerForm p 1 ↑ξ + ε)
          - (2 * powerForm p 1 ↑ξ + 1) * (d - powerForm p 1 ↑ξ) / (1 + powerForm p 1 ↑ξ + ε) ^ 2
          - 4 / 7 * (1 + powerForm p 1 ↑ξ) * (d - powerForm p 1 ↑ξ) ^ 2
            / (1 + powerForm p 1 ↑ξ + ε) ^ 3
          + 4 / 7 * (∑ i, (1 + p i) * (p i - d) ^ 2 * (↑ξ : 𝔼 6) i ^ 2)
            / (1 + powerForm p 1 ↑ξ + ε) ^ 3)) * (1 + powerForm p 1 ↑ξ + ε) ^ 3
      = lengthCertificate r c ε lam e0 e1 q0 q1 q2 d (firstLength x ↑ξ)
        + 4 / 7 * lam * (∑ i, (1 + p i) * (p i - d) ^ 2 * (↑ξ : 𝔼 6) i ^ 2) := by
    unfold lengthCertificate
    rw [ht]
    field_simp
    ring
  have hfac : 0 ≤ e0 + e1 * powerForm p 1 ↑ξ + q0 * powerForm p 1 ↑ξ ^ 2 + q1 * powerForm p 1 ↑ξ ^ 3
      + q2 * powerForm p 1 ↑ξ ^ 4 - (firstLength x ↑ξ ^ 2 - 2 * r * firstLength x ↑ξ - c) ^ 2
      + lam * (-(5 / 2) * powerForm p 1 ↑ξ / (1 + powerForm p 1 ↑ξ + ε)
        - (2 * powerForm p 1 ↑ξ + 1) * (d - powerForm p 1 ↑ξ) / (1 + powerForm p 1 ↑ξ + ε) ^ 2
        - 4 / 7 * (1 + powerForm p 1 ↑ξ) * (d - powerForm p 1 ↑ξ) ^ 2
          / (1 + powerForm p 1 ↑ξ + ε) ^ 3
        + 4 / 7 * (∑ i, (1 + p i) * (p i - d) ^ 2 * (↑ξ : 𝔼 6) i ^ 2)
          / (1 + powerForm p 1 ↑ξ + ε) ^ 3) := by
    have hrhs : (0 : ℝ) ≤ lengthCertificate r c ε lam e0 e1 q0 q1 q2 d (firstLength x ↑ξ)
        + 4 / 7 * lam * (∑ i, (1 + p i) * (p i - d) ^ 2 * (↑ξ : 𝔼 6) i ^ 2) := by
      have : (0 : ℝ) ≤ 4 / 7 * lam * (∑ i, (1 + p i) * (p i - d) ^ 2 * (↑ξ : 𝔼 6) i ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) hlam) hS0
      linarith [hcert]
    have hmulnn := hkey.symm ▸ hrhs
    exact (mul_nonneg_iff_of_pos_right (pow_pos hpos 3)).1 hmulnn
  simp only []
  nlinarith [hfac]

end HarmonicMap
