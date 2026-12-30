module

public import HarmonicMap.SixSphere.SelfAxisProducts
import HarmonicMap.SixSphere.EvenSums

/-!
# The two projected even products in the diagonal comparison

III.1.13, `main.tex` lines 7667–7681. At δ = .40 the cubic term pays the
entire quadratic contribution to the degree-one upper bound. Sum the
remaining costs with the nonnegative axis weights.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem z_products_scalar {E q U ω I₁ I₃ : ℝ}
    (hE : 0 ≤ E) (hq : 0 ≤ q) (hU : 0 ≤ U) (hω : 0 ≤ ω) (hω' : ω ≤ 6 / 7)
    (h₁ : I₁ ≤ (Real.sqrt (E / 7) + Real.sqrt (2 / 9 * ω * q)) ^ 2)
    (h₃ : (1 - 0.40) * ((9 + 14 * ω) / 99) * q - (1 / 0.40 - 1) * (32 / 143) * U ≤ I₃) :
    -(2.48 * E + 5.77 * Real.sqrt (E * q) + 9.4 * U) ≤ -17.3 * I₁ + 27.7 * I₃ := by
  have hm : Real.sqrt (E / 7) * Real.sqrt (2 / 9 * ω * q) ≤ Real.sqrt (E * q) / 6 := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt (mul_nonneg hE hq)]
    have hc : 2 / 9 * ω / 7 ≤ 1 / 36 := by linarith only [hω']
    linear_combination E * q * hc
  have hp : 17.3 * (2 / 9) * ω ≤ 27.7 * (1 - 0.40) * ((9 + 14 * ω) / 99) := by
    linarith only [hω']
  rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h₁
  linarith only [h₁, h₃, hm, mul_le_mul_of_nonneg_right hp hq, hE, hU, Real.sqrt_nonneg (E * q)]

/-- **III.1.13**, the projected-product costs after the exterior product gain in (ZA). -/
theorem self_z_products {u : 𝔼 → 𝔼} {x : Fin 7 → ℝ} (hu : IsSmoothLink 6 6 u)
    (ht : 6 < linkEnergy u) (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {a : Fin 7 → ℝ} (ha : ∀ i, 0 ≤ a i) (ha' : ∑ i, a i ≤ 0.0709) :
    let D := sixHarmonics u x
    let g := fun (i : Fin 7) (ξ : 𝔼) => (⟪ξ, e i⟫ : ℝ) • evenPart u ξ
    (-(0.176 * D.eStar + 0.41 * Real.sqrt (D.eStar * D.q 2) + 0.67 * D.U)) ≤
      (∑ i, a i * (-17.3 * degreeMass (g i) 1 + 27.7 * degreeMass (g i) 3)) / D.t := by
  intro D g
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hE : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hq (j : ℕ) (hj : j ≠ 1) : 0 ≤ D.q j := by
    rw [sixHarmonics_q hj]
    exact div_nonneg (degreeMass_nonneg u _) ht0.le
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4) (by omega)
  let C := 2.48 * D.eStar + 5.77 * Real.sqrt (D.eStar * D.q 2) + 9.4 * D.U
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ 0.0709 * (-C) := by
      unfold C
      linarith only [hE, hU, Real.sqrt_nonneg (D.eStar * D.q 2)]
    _ ≤ (∑ i, a i) * (-C) := mul_le_mul_of_nonpos_right ha' (neg_nonpos.mpr hC)
    _ ≤ _ := by
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨ω, hw, hw', -, h₁, h₃⟩ := self_axis_products (x := x) hu ht (e.norm_eq_one i)
      rw [mul_div_assoc, add_div, mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (z_products_scalar hE (hq 2 (by decide)) hU hw hw' h₁ (h₃ 0.40 (by norm_num) (by norm_num)))
        (ha i)

end HarmonicMap
