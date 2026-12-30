module

public import HarmonicMap.SixSphere.SelfHighSum
public import HarmonicMap.SixSphere.SelfEvenCoeffs
public import HarmonicMap.SixSphere.CoreEven

/-!
# The improved fourth-degree diagonal estimate

III.1.13, `main.tex` lines 7780–7810. Use (ZD) to replace the degree-four
loss `85 X / 8` in (HC) by `X`. A common loss `b` on the higher even
masses includes the deductions from the diagonal variations.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem zd_four_cost {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {L Z : ℝ} (hL : 0 ≤ L) (hz : 5 * L * 5.90 ≤ 8 / 15 * Z) :
    let D := sixHarmonics u x
    Z * D.M 4 + 5 * L * (contractionCost u 4 / D.t) ≤ (8 / 15 * Z + L * x 0) * D.q 4 := by
  intro D
  have hc : contractionCost u 4 / D.t ≤ (0.20 * x 0 + 5.90 * D.θ₄) * D.q 4 := by
    change _ ≤ _ * (degreeMass u 4 / D.t)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (contractionCost_four_le hF hs ht) (sub_pos.mpr ht).le
  have hθ : D.θ₄ * D.q 4 = D.q 4 - 15 / 8 * D.M 4 := by
    change D.θ₄ * (degreeMass u 4 / D.t) =
      degreeMass u 4 / D.t - 15 / 8 * (weightedMass u 4 / D.t)
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, (theta_mul u ht x).2]
  have hm := (degree_coupling hu hF hs ht).2.1 4 (by norm_num)
  norm_num at hm
  have hp : 0 ≤ D.θ₄ * D.q 4 := by rw [hθ]; linarith only [hm]
  have hpay := mul_le_mul_of_nonneg_right hz hp
  linear_combination 5 * L * hc + hpay + 8 / 15 * Z * hθ

/-- Stated once for its uses here and in `SelfCenteredEven`. -/
theorem self_zd_subtract {A B C W q T : ℝ} (b : ℝ) (h : (A + B + C - W) * q ≤ T) :
    (A - b + B + C - W) * q ≤ T - b * q := by
  linear_combination h

/-- **III.1.13**, sum (HC) with (ZD) at degree four before absorbing the adjacent pairs. -/
theorem self_zd_high_bound {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {G J L γ : ℝ} (hG : 0 ≤ G) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hγ : 0 ≤ γ)
    (hγ' : γ ≤ 0.08) (H b h4 h6 τ : ℝ) :
    let D := sixHarmonics u x
    let Q := 0.44 + 2 * γ
    let Z := fun j => 0.4 * sphericalEigenvalue 6 j + 2.1
      - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24) + 8 * G + J
      + L * (36.25 + 12.5 / nuDegree j)
    let HC := fun j => H * (sphericalEigenvalue 6 j - 24)
      + (0.3 + γ) * (sphericalEigenvalue 6 j - 6) + 8 * G - b
      + J + L * (36.25 + 100 / nuDegree j - 85 * x 0 / 8)
      - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z j
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + (0.3 + γ) * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - Z j * D.M j - 5 * L * (contractionCost u j / D.t)
    5 * L * 5.90 ≤ 8 / 15 * Z 4 →
    h4 ≤ HC 4 + L * (85 * x 0 / 8 - x 0) → h6 ≤ HC 6 →
    (∀ j : ℕ, 8 ≤ j → τ * sphericalEigenvalue 6 j ≤ HC j) →
    h4 * D.q 4 + h6 * D.q 6 +
      (∑' i : ℕ, τ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)) ≤
      -b * D.U + ∑' i : ℕ, tail (2 * i + 4) := by
  intro D Q Z HC tail hz h₄ h₆ h₈
  let f := fun i : ℕ => tail (2 * i + 4) - b * D.q (2 * i + 4)
  have st : Summable fun i : ℕ => tail (2 * i + 4) :=
    self_high_summable hu hharm hF hs ht G H L J γ
  have su : Summable fun i : ℕ => D.q (2 * i + 4) :=
    (even_degree_identity (x := x) hu hs ht).2.2.1
  have sf : Summable f := st.sub (su.mul_left b)
  have he : -b * D.U + (∑' i : ℕ, tail (2 * i + 4)) = ∑' i, f i := by
    unfold f
    rw [st.tsum_sub (su.mul_left b), tsum_mul_left, neg_mul, add_comm, ← sub_eq_add_neg]
    rfl
  obtain ⟨hq, hΛ⟩ := summable_eigenvalue_mul_q (x := x) hu ht
  have hi : Function.Injective (fun i : ℕ => 2 * i + 8) := fun _ _ h => by simpa using h
  have sg : Summable fun i : ℕ => τ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8) := by
    refine ((hΛ.comp_injective hi).mul_left τ).congr fun i => ?_
    exact (mul_assoc _ _ _).symm
  have hf (i : ℕ) : HC (2 * i + 4) * D.q (2 * i + 4) ≤ f i := by
    have h := self_high_coeff hu hharm hF hs ht hG hJ hL hγ hγ' H 0 i
    simp only [zero_mul, sub_zero, mul_zero, mul_comm G (8 : ℝ)] at h
    exact self_zd_subtract b h
  have hf₄ : (HC 4 + L * (85 * x 0 / 8 - x 0)) * D.q 4 ≤ f 0 := by
    change _ ≤ tail 4 - b * D.q 4
    dsimp only [HC, tail]
    rw [show 2 * ((4 : ℕ) : ℝ) / (2 * ((4 : ℕ) : ℝ) + 7) = 8 / 15 by norm_num]
    linear_combination zd_four_cost hu hF hs ht hL hz
  rw [he, ← sf.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  refine add_le_add (add_le_add ((mul_le_mul_of_nonneg_right h₄ (hq 4)).trans hf₄)
    ((mul_le_mul_of_nonneg_right h₆ (hq 6)).trans (hf 1)))
    (sg.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff 2).mpr sf))
  have h := hf (i + 2)
  rw [show 2 * (i + 2) + 4 = 2 * i + 8 by omega] at h
  exact (mul_le_mul_of_nonneg_right (h₈ _ (by omega)) (hq _)).trans h

end HarmonicMap
