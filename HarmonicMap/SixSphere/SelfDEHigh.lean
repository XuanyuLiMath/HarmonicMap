module

public import HarmonicMap.SixSphere.SelfZDHigh
import HarmonicMap.SixSphere.SelfCenteredFourth
import HarmonicMap.SixSphere.ExteriorDegree

/-!
# Higher even diagonal terms in (DE)

III.3A.1, `main.tex` lines 11818–11876. The fourth-degree concentration
gives the improved coefficient using (ZD). From degree eight onward,
the general estimate (HC) suffices even with the full affine weight.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem de_high_four {X d H q m C θ : ℝ}
    (hX : X ≤ 1.754) (hd : d ≤ 0.226) (hq : 0 ≤ q)
    (hθ : θ * q = q - 15 / 8 * m) (hg : 0.15 * q ≤ θ * q)
    (hc : C ≤ (0.20 * X + 5.90 * θ) * q) :
    let a : ℝ := 0.59
    let G := 0.36 + 0.68 * (2.5 * (2.25 * (1 - a) ^ 2) - a * (4.5 - 7.1 * a))
    let L := 0.68 * a ^ 2
    let J := 18 * 0.68 * (a * (4.5 - 7.1 * a))
    (12 * H + 10.5) * q ≤
      (H * (36 - 24) + 0.3 * (36 - 6) + 8 * G + J + L * (36.25 + 100 / 40)) * q -
        (0.4 * 36 + 2.1 - 13 / 44 * 0.44 * (36 - 24) + 8 * G + J +
          L * (36.25 + 12.5 / 40)) * m - 5 * L * C - (G * 0.265 * d + 0.113) * q := by
  dsimp only
  linarith only [hq, hθ, hg, hc, mul_le_mul_of_nonneg_right hX hq,
    mul_le_mul_of_nonneg_right hd hq]

private theorem de_high_tail {H G J L b X : ℝ} (hH : 0.9045 ≤ H)
    (hG : 0 ≤ G) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hb : b + L * (85 * X / 8) ≤ 5)
    (j : ℕ) (hj : 8 ≤ j) :
    let Z := 0.4 * sphericalEigenvalue 6 j + 2.1
      - 13 / 44 * 0.44 * (sphericalEigenvalue 6 j - 24) + 8 * G + J
      + L * (36.25 + 12.5 / nuDegree j)
    0.92 * sphericalEigenvalue 6 j - 33 ≤ H * (sphericalEigenvalue 6 j - 24)
      + 0.3 * (sphericalEigenvalue 6 j - 6) + 8 * G
      + J + L * (36.25 + 100 / nuDegree j - 85 * X / 8)
      - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z - b := by
  intro Z
  have hΛ : 104 ≤ sphericalEigenvalue 6 j := by
    have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
    unfold sphericalEigenvalue
    push_cast
    linarith only [hj', sq_nonneg ((j : ℝ) - 8)]
  have hν : 0 < nuDegree j := by unfold nuDegree; positivity
  have hp : 0 ≤ L * (1 / nuDegree j) := by positivity
  have hZ : 0 ≤ Z := by
    unfold Z
    rw [show 12.5 / nuDegree j = 12.5 * (1 / nuDegree j) by ring]
    linarith only [hΛ, hG, hJ, hL, hp]
  have hfrac : 2 * (j : ℝ) / (2 * (j : ℝ) + 7) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h := mul_le_of_le_one_left hZ hfrac
  unfold Z at h ⊢
  rw [show 12.5 / nuDegree j = 12.5 * (1 / nuDegree j) by ring] at h ⊢
  rw [show 100 / nuDegree j = 100 * (1 / nuDegree j) by ring]
  linarith only [h, hb, hp, hΛ, mul_nonneg (sub_nonneg.mpr hH)
    (show 0 ≤ sphericalEigenvalue 6 j - 24 by linarith only [hΛ])]

/-- The higher even diagonal terms in (DE), before estimating adjacent pairs. -/
theorem self_de_high {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {H : ℝ}
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hd : spread x ≤ 0.226) (hH : 0.9045 ≤ H) :
    let D := sixHarmonics u x
    let d := spread x
    let a : ℝ := 0.59
    let G := 0.36 + 0.68 * (2.5 * (2.25 * (1 - a) ^ 2) - a * (4.5 - 7.1 * a))
    let L := 0.68 * a ^ 2
    let J := 18 * 0.68 * (a * (4.5 - 7.1 * a))
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + 0.3 * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * 0.44 * (sphericalEigenvalue 6 j - 24)
          + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L * (contractionCost u j / D.t)
    (12 * H + 10.5) * D.q 4 + (42 * H + 5.5) * D.q 6 +
      (∑' i : ℕ, (0.92 * sphericalEigenvalue 6 (2 * i + 8) - 33) * D.q (2 * i + 8)) ≤
      -(G * 0.265 * d + 0.113) * D.U + ∑' i : ℕ, tail (2 * i + 4) := by
  intro D d a G L J tail
  let b := G * 0.265 * d + 0.113
  let f := fun i : ℕ => tail (2 * i + 4) - b * D.q (2 * i + 4)
  have st : Summable fun i : ℕ => tail (2 * i + 4) := by
    simpa only [mul_zero, add_zero] using self_high_summable hu hharm hF hs ht G H L J 0
  have su : Summable fun i : ℕ => D.q (2 * i + 4) :=
    (even_degree_identity (x := x) hu hs ht).2.2.1
  have sf : Summable f := st.sub (su.mul_left b)
  have he : -b * D.U + (∑' i : ℕ, tail (2 * i + 4)) = ∑' i, f i := by
    unfold f
    rw [st.tsum_sub (su.mul_left b), tsum_mul_left, neg_mul, add_comm, ← sub_eq_add_neg]
    rfl
  obtain ⟨hq, hΛ⟩ := summable_eigenvalue_mul_q (x := x) hu ht
  have hi : Function.Injective (fun i : ℕ => 2 * i + 8) := fun _ _ h => by simpa using h
  have sq : Summable fun i : ℕ => D.q (2 * i + 8) := by
    refine ((summable_nat_add_iff 2).mpr su).congr fun i => ?_
    rw [show 2 * (i + 2) + 4 = 2 * i + 8 by omega]
  have sg : Summable fun i : ℕ =>
      (0.92 * sphericalEigenvalue 6 (2 * i + 8) - 33) * D.q (2 * i + 8) := by
    refine (((hΛ.comp_injective hi).mul_left 0.92).sub (sq.mul_left 33)).congr fun i => ?_
    rw [sub_mul, mul_assoc]
    rfl
  have hf₄ : (12 * H + 10.5) * D.q 4 ≤ f 0 := by
    have hc : contractionCost u 4 / D.t ≤ (0.20 * x 0 + 5.90 * D.θ₄) * D.q 4 := by
      change _ ≤ _ * (degreeMass u 4 / D.t)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (contractionCost_four_le hF hs ht) (sub_pos.mpr ht).le
    have hθ : D.θ₄ * D.q 4 = D.q 4 - 15 / 8 * D.M 4 := by
      change D.θ₄ * (degreeMass u 4 / D.t) =
        degreeMass u 4 / D.t - 15 / 8 * (weightedMass u 4 / D.t)
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, (theta_mul u ht x).2]
    have hcon : 3 * x 5 / 11 * D.q 4 ≤ D.θ₄ * D.q 4 := by
      change 3 * x 5 / 11 * (degreeMass u 4 / D.t) ≤ D.θ₄ * (degreeMass u 4 / D.t)
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (self_centered_fourth hF hs ht) (sub_pos.mpr ht).le
    have hg : 0.15 * D.q 4 ≤ D.θ₄ * D.q 4 := by
      linarith only [hcon, hq 4, mul_le_mul_of_nonneg_right h₆ (hq 4)]
    change _ ≤ tail 4 - b * D.q 4
    unfold tail
    rw [show sphericalEigenvalue 6 4 = 36 by norm_num [sphericalEigenvalue],
      show nuDegree 4 = 40 by norm_num [nuDegree]]
    exact de_high_four hX hd (hq 4) hθ hg hc
  have hG : 0 ≤ G := by norm_num [G, a]
  have hL : 0 ≤ L := by norm_num [L, a]
  have hJ : 0 ≤ J := by norm_num [J, a]
  have hb : b + L * (85 * x 0 / 8) ≤ 5 := by
    unfold b G L a d
    linarith only [hd, hX]
  let HC := fun j => H * (sphericalEigenvalue 6 j - 24)
    + 0.3 * (sphericalEigenvalue 6 j - 6) + 8 * G
    + J + L * (36.25 + 100 / nuDegree j - 85 * x 0 / 8)
    - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * (0.4 * sphericalEigenvalue 6 j + 2.1
      - 13 / 44 * 0.44 * (sphericalEigenvalue 6 j - 24) + 8 * G + J
      + L * (36.25 + 12.5 / nuDegree j)) - b
  have hf (i : ℕ) : HC (2 * i + 4) * D.q (2 * i + 4) ≤ f i := by
    have h := self_high_coeff hu hharm hF hs ht hG hJ hL (γ := 0) le_rfl (by norm_num) H 0 i
    simp only [zero_mul, sub_zero, mul_zero, add_zero, mul_comm G (8 : ℝ)] at h
    unfold HC
    rw [sub_mul]
    exact sub_le_sub h le_rfl
  have h₆' : 42 * H + 5.5 ≤ HC 6 := by
    norm_num [HC, b, G, L, J, a, d, sphericalEigenvalue, nuDegree]
    linarith only [hd, hX]
  rw [he, ← sf.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  refine add_le_add (add_le_add hf₄ ((mul_le_mul_of_nonneg_right h₆' (hq 6)).trans (hf 1)))
    (sg.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff 2).mpr sf))
  have h := hf (i + 2)
  rw [show 2 * (i + 2) + 4 = 2 * i + 8 by omega] at h
  exact (mul_le_mul_of_nonneg_right (de_high_tail hH hG hJ hL hb _ (by omega)) (hq _)).trans h

end HarmonicMap
