module

public import HarmonicMap.SixSphere.SelfZHigh
import HarmonicMap.SixSphere.SelfCenteredFourth

/-!
# The high even degrees in the centered diagonal comparison

III.1.14, `main.tex` lines 8001–8015. Retaining the slope in (ZD)
and using fourth-degree concentration contributes at least `1.25 q₄`.
This pays for the larger common loss and the change in the adjacent
payment at degree four.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem centered_four_cost {k : ℕ} {u : (𝔼 6) → 𝔼 k}
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (h₅ : 0.45 ≤ x 5) {L Z : ℝ} (hL : 0 ≤ L)
    (hz : 5 * L * 5.90 + 10.2 ≤ 8 / 15 * Z) :
    let D := sixHarmonics u x
    Z * D.M 4 + 5 * L * (contractionCost u 4 / D.t) ≤ (8 / 15 * Z + L * x 0 - 1.25) * D.q 4 := by
  intro D
  have hc : contractionCost u 4 / D.t ≤ (0.20 * x 0 + 5.90 * D.θ₄) * D.q 4 := by
    change _ ≤ _ * (degreeMass u 4 / D.t)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (contractionCost_four_le hF hs ht) (sub_pos.mpr ht).le
  have hθ : D.θ₄ * D.q 4 = D.q 4 - 15 / 8 * D.M 4 := by
    change D.θ₄ * (degreeMass u 4 / D.t) =
      degreeMass u 4 / D.t - 15 / 8 * (weightedMass u 4 / D.t)
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, (theta_mul u ht x).2]
  have hq : 0 ≤ D.q 4 := div_nonneg (degreeMass_nonneg u 4) (sub_pos.mpr ht).le
  have hcon : 3 * x 5 / 11 * D.q 4 ≤ D.θ₄ * D.q 4 := by
    change 3 * x 5 / 11 * (degreeMass u 4 / D.t) ≤ D.θ₄ * (degreeMass u 4 / D.t)
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (self_centered_fourth hF hs ht) (sub_pos.mpr ht).le
  have hgain : 1.25 * D.q 4 ≤ 10.2 * (D.θ₄ * D.q 4) := by
    linarith only [hcon, hq, mul_le_mul_of_nonneg_right h₅ hq]
  have hp : 0 ≤ D.θ₄ * D.q 4 := by linarith only [hgain, hq]
  have hpay := mul_le_mul_of_nonneg_right hz hp
  linear_combination 5 * L * hc + hpay + 8 / 15 * Z * hθ + hgain

private theorem centered_subtract {A B C W q T : ℝ} (b : ℝ) (h : (A + B + C - W) * q ≤ T) :
    (A - b + B + C - W) * q ≤ T - b * q := by
  linear_combination h

/-- Sum (HC) with the fourth-degree gain from the six largest axes. -/
theorem self_centered_high_bound {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (h₅ : 0.45 ≤ x 5) {G J L γ : ℝ} (hG : 0 ≤ G) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hγ : 0 ≤ γ)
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
    5 * L * 5.90 + 10.2 ≤ 8 / 15 * Z 4 →
    h4 ≤ HC 4 + L * (85 * x 0 / 8 - x 0) + 1.25 → h6 ≤ HC 6 →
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
    exact centered_subtract b h
  have hf₄ : (HC 4 + L * (85 * x 0 / 8 - x 0) + 1.25) * D.q 4 ≤ f 0 := by
    change _ ≤ tail 4 - b * D.q 4
    dsimp only [HC, tail]
    rw [show 2 * ((4 : ℕ) : ℝ) / (2 * ((4 : ℕ) : ℝ) + 7) = 8 / 15 by norm_num]
    linear_combination centered_four_cost hF hs ht h₅ hL hz
  rw [he, ← sf.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  refine add_le_add (add_le_add ((mul_le_mul_of_nonneg_right h₄ (hq 4)).trans hf₄)
    ((mul_le_mul_of_nonneg_right h₆ (hq 6)).trans (hf 1)))
    (sg.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff 2).mpr sf))
  have h := hf (i + 2)
  rw [show 2 * (i + 2) + 4 = 2 * i + 8 by omega] at h
  exact (mul_le_mul_of_nonneg_right (h₈ _ (by omega)) (hq _)).trans h

private theorem centered_high_coeffs {H d X : ℝ} (hX : X ≤ 1.89) (hd : d ≤ 0.30)
    (hH : 0.52426 ≤ H) :
    let β : ℝ := 0.4
    let γ : ℝ := 0.02
    let a : ℝ := 0.58
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let b := G * 0.265 * d + 2.26
    let Z := fun j => 0.4 * sphericalEigenvalue 6 j + 2.1
      - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24) + 8 * G + J
      + L * (36.25 + 12.5 / nuDegree j)
    let HC := fun j => H * (sphericalEigenvalue 6 j - 24)
      + (0.3 + γ) * (sphericalEigenvalue 6 j - 6) + 8 * G - b
      + J + L * (36.25 + 100 / nuDegree j - 85 * X / 8)
      - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z j
    5 * L * 5.90 + 10.2 ≤ 8 / 15 * Z 4 ∧
      12 * H + 6.19 ≤ HC 4 + L * (85 * X / 8 - X) + 1.25 ∧
      42 * H + 4.41 ≤ HC 6 ∧
      ∀ j : ℕ, 8 ≤ j → 0.23 * sphericalEigenvalue 6 j ≤ HC j := by
  intro β γ a h₀ T Q G L J b Z HC
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [Z, G, L, J, Q, T, h₀, a, β, γ, sphericalEigenvalue, nuDegree]
  · norm_num [HC, Z, b, G, L, J, Q, T, h₀, a, β, γ, sphericalEigenvalue, nuDegree]
    linarith only [hd, hX]
  · norm_num [HC, Z, b, G, L, J, Q, T, h₀, a, β, γ, sphericalEigenvalue, nuDegree]
    linarith only [hd, hX]
  intro j hj
  have hΛ : 104 ≤ sphericalEigenvalue 6 j := by
    have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
    unfold sphericalEigenvalue
    push_cast
    linarith only [hj', sq_nonneg ((j : ℝ) - 8)]
  have hν : 0 < nuDegree j := by unfold nuDegree; positivity
  have hpos : 0 ≤ 1 / nuDegree j := by positivity
  have hZ : 0 ≤ Z j := by
    dsimp only [Z, G, T, h₀, a, J, L, β, γ, Q]
    rw [show 12.5 / nuDegree j = 12.5 * (1 / nuDegree j) by ring]
    linarith only [hΛ, hpos]
  have hfrac : 2 * (j : ℝ) / (2 * (j : ℝ) + 7) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h := mul_le_of_le_one_left hZ hfrac
  dsimp only [HC, Z, b, G, L, J, T, h₀, a, Q, β, γ] at h ⊢
  rw [show 12.5 / nuDegree j = 12.5 * (1 / nuDegree j) by ring] at h ⊢
  rw [show 100 / nuDegree j = 100 * (1 / nuDegree j) by ring]
  linarith only [h, hX, hd, hΛ, hpos, mul_nonneg (sub_nonneg.mpr hH)
    (show 0 ≤ sphericalEigenvalue 6 j - 24 by linarith only [hΛ])]

/-- **III.1.14**, the higher diagonal terms available for the adjacent pairs in (J4). -/
theorem self_centered_high {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 1.89)
    (hd : spread x ≤ 0.30) (h₅ : 0.45 ≤ x 5) {H : ℝ} (hH : 0.52426 ≤ H) :
    let β : ℝ := 0.4
    let γ : ℝ := 0.02
    let D := sixHarmonics u x
    let d := spread x
    let a : ℝ := 0.58
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + (0.3 + γ) * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L * (contractionCost u j / D.t)
    (12 * H + 6.19) * D.q 4 + (42 * H + 4.41) * D.q 6 +
      (∑' i : ℕ, 0.23 * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)) ≤
      -(G * 0.265 * d + 2.26) * D.U + ∑' i : ℕ, tail (2 * i + 4) := by
  intro β γ D d a h₀ T Q G L J tail
  have hG : 0 ≤ G := by norm_num [G, T, h₀, a, β, γ]
  have hJ : 0 ≤ J := by norm_num [J, h₀, a, β]
  have hL : 0 ≤ L := by norm_num [L, a, β]
  obtain ⟨hz, h₄, h₆, h₈⟩ := centered_high_coeffs hX hd hH
  exact self_centered_high_bound hu hharm hF hs ht h₅ hG hJ hL (γ := γ)
    (by norm_num [γ]) (by norm_num [γ]) H (G * 0.265 * d + 2.26)
    (12 * H + 6.19) (42 * H + 4.41) 0.23 hz h₄ h₆ h₈

end HarmonicMap
