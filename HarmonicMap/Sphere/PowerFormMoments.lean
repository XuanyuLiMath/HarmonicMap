module

public import HarmonicMap.Sphere.PowerForm

/-!
# Mean-zero identities for the power forms

`main.tex` lines 3595–3640: the integration by parts of `PowerForm` for power functions, and the
means of `s`, `s²` and `s³` for `s = ∑ p_i ξ_i²` with `∑ p_i = 0`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- (IBP) weighted by `a_i^k`: `A_k F(s) - 7 q_k F(s) + 2 (q_{k+1} - s q_k) F'(s)` has mean zero,
with `A_k = ∑ a_i^k`, `q_j = powerForm a j`, `s = powerForm a 1` (`main.tex` lines 3600–3625). -/
theorem zeroMean_powerForm_ibp (a : Fin 7 → ℝ) (k : ℕ) {F F' : ℝ → ℝ}
    (hF : ∀ ξ ∈ sphere (0 : 𝔼 6) 1, ContDiffAt ℝ ∞ F (powerForm a 1 ξ))
    (hF' : ∀ ξ ∈ sphere (0 : 𝔼 6) 1, HasDerivAt F (F' (powerForm a 1 ξ)) (powerForm a 1 ξ)) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (∑ i, a i ^ k) * F (powerForm a 1 ξ)
        - 7 * powerForm a k ξ * F (powerForm a 1 ξ)
        + 2 * (powerForm a (k + 1) ξ - powerForm a 1 ξ * powerForm a k ξ)
          * F' (powerForm a 1 ξ)) (sphereMeasure (𝔼 6)) ∧
      ∫ ξ, ((∑ i, a i ^ k) * F (powerForm a 1 ξ)
          - 7 * powerForm a k ξ * F (powerForm a 1 ξ)
          + 2 * (powerForm a (k + 1) ξ - powerForm a 1 ξ * powerForm a k ξ)
            * F' (powerForm a 1 ξ)) ∂(sphereMeasure (𝔼 6)) = 0 := by
  have hco := fun i => zeroMean_coord_ibp a i hF hF'
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (∑ i, a i ^ k) * F (powerForm a 1 ↑ξ) - 7 * powerForm a k ↑ξ * F (powerForm a 1 ↑ξ)
        + 2 * (powerForm a (k + 1) ↑ξ - powerForm a 1 ↑ξ * powerForm a k ↑ξ)
          * F' (powerForm a 1 ↑ξ)
      = ∑ i, a i ^ k * ((1 - 7 * (↑ξ : 𝔼 6) i ^ 2) * F (powerForm a 1 ↑ξ)
          + 2 * (↑ξ : 𝔼 6) i ^ 2 * (a i - powerForm a 1 ↑ξ) * F' (powerForm a 1 ↑ξ)) := by
    intro ξ
    have ek : powerForm a k (↑ξ : 𝔼 6) = ∑ i, a i ^ k * (↑ξ : 𝔼 6) i ^ 2 := rfl
    have ek1 : powerForm a (k + 1) (↑ξ : 𝔼 6) = ∑ i, a i ^ (k + 1) * (↑ξ : 𝔼 6) i ^ 2 := rfl
    rw [ek, ek1]
    generalize F (powerForm a 1 (↑ξ : 𝔼 6)) = f
    generalize F' (powerForm a 1 (↑ξ : 𝔼 6)) = f'
    generalize powerForm a 1 (↑ξ : 𝔼 6) = s
    rw [show (∑ i, a i ^ k * ((1 - 7 * (↑ξ : 𝔼 6) i ^ 2) * f
            + 2 * (↑ξ : 𝔼 6) i ^ 2 * (a i - s) * f'))
          = ∑ i, (f * a i ^ k + (-7 * f) * (a i ^ k * (↑ξ : 𝔼 6) i ^ 2)
            + (2 * f') * (a i ^ (k + 1) * (↑ξ : 𝔼 6) i ^ 2)
            + (-2 * s * f') * (a i ^ k * (↑ξ : 𝔼 6) i ^ 2))
        from Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  refine ⟨?_, (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans ?_⟩
  · refine (integrable_finsetSum _ fun i _ => ((hco i).1.const_mul (a i ^ k))).congr
      (Filter.Eventually.of_forall fun ξ => (hpt ξ).symm)
  · rw [integral_finsetSum _ fun i _ => (hco i).1.const_mul (a i ^ k)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, (hco i).2, mul_zero]

/-- (IBP) for the power function `F = tⁿ`. -/
theorem zeroMean_powerForm_pow (a : Fin 7 → ℝ) (k n : ℕ) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (∑ i, a i ^ k) * powerForm a 1 ξ ^ n
        - 7 * powerForm a k ξ * powerForm a 1 ξ ^ n
        + 2 * (powerForm a (k + 1) ξ - powerForm a 1 ξ * powerForm a k ξ)
          * ((n : ℝ) * powerForm a 1 ξ ^ (n - 1))) (sphereMeasure (𝔼 6)) ∧
      ∫ ξ, ((∑ i, a i ^ k) * powerForm a 1 ξ ^ n - 7 * powerForm a k ξ * powerForm a 1 ξ ^ n
          + 2 * (powerForm a (k + 1) ξ - powerForm a 1 ξ * powerForm a k ξ)
            * ((n : ℝ) * powerForm a 1 ξ ^ (n - 1))) ∂(sphereMeasure (𝔼 6)) = 0 :=
  zeroMean_powerForm_ibp (F := fun t => t ^ n) (F' := fun t => (n : ℝ) * t ^ (n - 1)) a k
    (fun _ _ => (contDiff_id.pow n).contDiffAt)
    (fun ξ _ => hasDerivAt_pow n (powerForm a 1 (↑ξ : 𝔼 6)))

/-- Continuity of `powerForm a j` restricted to the sphere. -/
theorem continuous_powerForm_sphere (a : Fin 7 → ℝ) (j : ℕ) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm a j ↑ξ) :=
  (contDiff_powerForm a j).continuous.comp continuous_subtype_val

/-- `T1 = s` has mean zero (`main.tex` lines 3604–3616). -/
theorem zeroMean_powerForm_one {p : Fin 7 → ℝ} (h0 : ∑ i, p i = 0) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm p 1 ↑ξ) (sphereMeasure (𝔼 6)) ∧
      ∫ ξ, powerForm p 1 ↑ξ ∂(sphereMeasure (𝔼 6)) = 0 := by
  obtain ⟨hI, hJ⟩ := zeroMean_add_smul (zeroMean_powerForm_pow p 1 0)
    (zeroMean_powerForm_pow p 1 0) (-1 / 7) 0
  refine ⟨integrable_sphere_of_continuous 6 _ (continuous_powerForm_sphere p 1),
    (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)).trans hJ⟩
  simp only [pow_one, pow_zero, Nat.cast_zero, mul_one, mul_zero, zero_mul]
  rw [h0]; ring

/-- `T2 = s² - 2 A₂/63` has mean zero (`main.tex` line 3612). -/
theorem zeroMean_powerForm_two {p : Fin 7 → ℝ} (h0 : ∑ i, p i = 0) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm p 1 ↑ξ ^ 2 - 2 * (∑ i, p i ^ 2) / 63)
        (sphereMeasure (𝔼 6)) ∧
      ∫ ξ, (powerForm p 1 ↑ξ ^ 2 - 2 * (∑ i, p i ^ 2) / 63) ∂(sphereMeasure (𝔼 6)) = 0 := by
  obtain ⟨hI, hJ⟩ := zeroMean_add_smul (zeroMean_powerForm_pow p 1 1)
    (zeroMean_powerForm_pow p 2 0) (-1 / 9) (-2 / 63)
  refine ⟨?_, (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)).trans hJ⟩
  · exact integrable_sphere_of_continuous 6 _
      (((continuous_powerForm_sphere p 1).pow 2).sub continuous_const)
  · simp only [pow_one, pow_zero, Nat.cast_one, Nat.cast_zero, mul_one, one_mul,
      mul_zero, zero_mul]
    rw [h0]; ring


/-- `T3 = s³ - 8 A₃/693` has mean zero (`main.tex` line 3453). -/
theorem zeroMean_powerForm_three {p : Fin 7 → ℝ} (h0 : ∑ i, p i = 0) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm p 1 ↑ξ ^ 3 - 8 * (∑ i, p i ^ 3) / 693)
        (sphereMeasure (𝔼 6)) ∧
      ∫ ξ, (powerForm p 1 ↑ξ ^ 3 - 8 * (∑ i, p i ^ 3) / 693) ∂(sphereMeasure (𝔼 6)) = 0 := by
  obtain ⟨hI, hJ⟩ := zeroMean_add_smul
    (zeroMean_add_smul
      (zeroMean_add_smul (zeroMean_powerForm_pow p 1 2) (zeroMean_powerForm_pow p 2 1)
        (-1 / 11) (-4 / 99))
      (zeroMean_powerForm_pow p 3 0) 1 (-8 / 693))
    (zeroMean_powerForm_one h0) 1 (4 / 99 * (∑ i, p i ^ 2))
  refine ⟨integrable_sphere_of_continuous 6 _
      (((continuous_powerForm_sphere p 1).pow 3).sub continuous_const),
    (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)).trans hJ⟩
  simp only [pow_one, pow_zero, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, mul_one, one_mul,
    mul_zero, zero_mul]
  rw [h0]; ring

/-- `T4 = s⁴ - (12 A₂² + 48 A₄)/9009` has mean zero (`main.tex` lines 3604–3616). -/
theorem zeroMean_powerForm_four {p : Fin 7 → ℝ} (h0 : ∑ i, p i = 0) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm p 1 ↑ξ ^ 4
        - (12 * (∑ i, p i ^ 2) ^ 2 + 48 * ∑ i, p i ^ 4) / 9009) (sphereMeasure (𝔼 6)) ∧
      ∫ ξ, (powerForm p 1 ↑ξ ^ 4 - (12 * (∑ i, p i ^ 2) ^ 2 + 48 * ∑ i, p i ^ 4) / 9009)
        ∂(sphereMeasure (𝔼 6)) = 0 := by
  obtain ⟨hI, hJ⟩ := zeroMean_add_smul
    (zeroMean_add_smul
      (zeroMean_add_smul
        (zeroMean_add_smul
          (zeroMean_add_smul (zeroMean_powerForm_pow p 1 3) (zeroMean_powerForm_pow p 2 2)
            (-1 / 13) (-6 / 143))
          (zeroMean_powerForm_pow p 3 1) 1 (-8 / 429))
        (zeroMean_powerForm_pow p 4 0) 1 (-16 / 3003))
      (zeroMean_powerForm_two h0) 1 (6 / 143 * (∑ i, p i ^ 2)))
    (zeroMean_powerForm_one h0) 1 (8 / 429 * (∑ i, p i ^ 3))
  refine ⟨integrable_sphere_of_continuous 6 _
      (((continuous_powerForm_sphere p 1).pow 4).sub continuous_const),
    (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)).trans hJ⟩
  simp only [pow_one, pow_zero, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, mul_one, one_mul,
    mul_zero, zero_mul]
  rw [h0]; ring

end HarmonicMap
