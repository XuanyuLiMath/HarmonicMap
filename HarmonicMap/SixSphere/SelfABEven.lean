module

public import HarmonicMap.SixSphere.SelfHighBound
public import HarmonicMap.SixSphere.SelfHighRows
public import HarmonicMap.SixSphere.SelfABAdjacent
public import HarmonicMap.SixSphere.SelfABPayments
public import HarmonicMap.SixSphere.SpreadBasic

/-!
# Higher even degrees in rows A and B

III.1.10, `main.tex` lines 7020–7052. The higher harmonics absorb
the variance term on U, leaving the stated coefficient of q.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- Stated once for its uses here and in `SelfJEven`. -/
theorem self_ab_payment {B q P Q U A c₄ c₆ S b d T G y : ℝ}
    (hq : 0 ≤ q) (hp : P - Q + y * d ≤ -B) (hg : G * b = 0.265 * G + y)
    (hh : c₄ + c₆ + S ≤ -G * b * d * U + T) (ha : -(P * q + c₄ + c₆ + S) ≤ A) :
    B * q ≤ Q * q + (-G * 0.265 * d * U + T) + A - y * d * (q + U) := by
  linarith only [mul_le_mul_of_nonneg_right hp hq, hh, ha, congrArg (· * d * U) hg]

private theorem a_high {H d X : ℝ} (hX : X ≤ 2.19) (hd : 0 ≤ d)
    (hd' : d ≤ 0.36) (hH : 0.4072 ≤ H) :
    let β : ℝ := 0.32
    let γ : ℝ := 0
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let b := 0.265 + 0.40 / G
    let HC := fun j : ℕ =>
      let Λ := sphericalEigenvalue 6 j
      let Z := 0.4 * Λ + 2.1 - 13 / 44 * Q * (Λ - 24) + 8 * G + J
        + L * (36.25 + 12.5 / nuDegree j)
      H * (Λ - 24) + (0.3 + γ) * (Λ - 6) + G * (8 - b * d)
        + J + L * (36.25 + 100 / nuDegree j - 85 * X / 8)
        - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z
    12 * H + 3.69 - 0.57 * d ≤ HC 4 ∧
      42 * H + 4.98 - 0.57 * d ≤ HC 6 ∧
      ∀ j : ℕ, 8 ≤ j → 0.20 * sphericalEigenvalue 6 j ≤ HC j := by
  intro β γ a h₀ T Q G L J b HC
  have hG : 0 < G := by norm_num [G, β, γ, a, h₀, T]
  have hg : G * b = 0.265 * G + 0.40 := by
    unfold b
    rw [mul_add, mul_div_cancel₀ _ hG.ne', mul_comm G]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [HC, b, G, L, J, Q, T, h₀, a, β, γ, sphericalEigenvalue, nuDegree]
    linarith only [hd, hX]
  · norm_num [HC, b, G, L, J, Q, T, h₀, a, β, γ, sphericalEigenvalue, nuDegree]
    linarith only [hd, hX]
  · intro j hj
    let Λ := sphericalEigenvalue 6 j
    let Z := 0.4 * Λ + 2.1 - 13 / 44 * Q * (Λ - 24) + 8 * G + J
      + L * (36.25 + 12.5 / nuDegree j)
    have hΛ : 104 ≤ Λ := by
      have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
      unfold Λ sphericalEigenvalue
      push_cast
      linarith only [hj', sq_nonneg ((j : ℝ) - 8)]
    have hν : 0 < nuDegree j := by unfold nuDegree; positivity
    have hpos : 0 ≤ 1 / nuDegree j := by positivity
    have hZ : 0 ≤ Z := by
      dsimp only [Z, G, T, h₀, a, J, L, β, γ, Q]
      rw [show 12.5 / nuDegree j = 12.5 * (1 / nuDegree j) by ring]
      linarith only [hΛ, hpos]
    have hfrac : 2 * (j : ℝ) / (2 * (j : ℝ) + 7) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h := mul_le_of_le_one_left hZ hfrac
    change 0.20 * Λ ≤ H * (Λ - 24) + (0.3 + γ) * (Λ - 6) + G * (8 - b * d)
      + J + L * (36.25 + 100 / nuDegree j - 85 * X / 8)
      - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z
    rw [mul_sub G, ← mul_assoc G b, hg]
    dsimp only [Z, G, L, J, T, h₀, a, Q, β, γ] at h ⊢
    rw [show 12.5 / nuDegree j = 12.5 * (1 / nuDegree j) by ring] at h ⊢
    rw [show 100 / nuDegree j = 100 * (1 / nuDegree j) by ring]
    linarith only [h, hX, hd', hΛ, hpos,
      mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ Λ - 24 by linarith only [hΛ])]

/-- The even tail and quadratic part with the full variance cost subtracted. -/
theorem self_a_even {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 2.19)
    (hd : spread x ≤ 0.36) {H : ℝ} (hH : 0.4072 ≤ H) :
    let β : ℝ := 0.32
    let γ : ℝ := 0
    let D := sixHarmonics u x
    let d := spread x
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let Dm := (110 * L + 5 * J) / 7
    let QC := fun α : ℝ =>
      8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9 + 4 / 3 * (Dm - α * Dm)) * D.θ
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + (0.3 + γ) * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L * (contractionCost u j / D.t)
    let cost := fun α : ℝ => QC α * D.q 2 + (-G * 0.265 * d * D.U + ∑' i, tail (2 * i + 4))
      + (∑' i, A (2 * i + 2) * D.N (2 * i + 2))
    (5.81 - 10 * H + 1.44 * D.θ - 0.40 * d
      - 107 * (0.098 * d + 0.036) / (12 * H + 2.74 - 0.60 * d)) * D.q 2 ≤
      cost 0.50 - 0.40 * d * (D.q 2 + D.U) := by
  intro β γ D d a h₀ T Q G L J Dm QC A tail cost
  have hd0 : 0 ≤ d := spread_nonneg x
  obtain ⟨-, -, -, hθ, -⟩ := degree_coupling hu hF hs ht
  have hq : 0 ≤ D.q 2 := (even_degree_identity (x := x) hu hs ht).2.2.2.1 2
  have hG : 0 < G := by norm_num [G, T, h₀, a, β, γ]
  have hJ : 0 ≤ J := by norm_num [J, h₀, a, β]
  have hL : 0 ≤ L := by norm_num [L, a, β]
  obtain ⟨h4, h6, h46, h2⟩ := self_a_payments hX hd0 hd hθ hH
  obtain ⟨hc4, hc6, hc8⟩ := a_high hX hd0 hd hH
  have ha := self_a_adjacent hu hharm hF hs ht hX h4 h6
  have hh := self_high_bound hu hharm hF hs ht hG.le hJ hL (γ := γ)
    (by norm_num [γ]) (by norm_num [γ]) H (0.265 + 0.40 / G) _ _ 0.20
    (h46.trans hc4) (le_trans (sub_add_cancel _ (1 : ℝ)).le hc6) hc8
  have hg : G * (0.265 + 0.40 / G) = 0.265 * G + 0.40 := by
    rw [mul_add, mul_div_cancel₀ _ hG.ne', mul_comm G]
  exact self_ab_payment hq h2 hg hh ha

private theorem b_high {H d X : ℝ} (hX : X ≤ 2.19) (hd : 0 ≤ d)
    (hd' : d ≤ 0.335) (hH : 0.6094 ≤ H) :
    let β : ℝ := 0.465
    let γ : ℝ := 0.015
    let a : ℝ := 0.58
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let b := 0.265 + 0.345 / G
    let HC := fun j : ℕ =>
      let Λ := sphericalEigenvalue 6 j
      let Z := 0.4 * Λ + 2.1 - 13 / 44 * Q * (Λ - 24) + 8 * G + J
        + L * (36.25 + 12.5 / nuDegree j)
      H * (Λ - 24) + (0.3 + γ) * (Λ - 6) + G * (8 - b * d)
        + J + L * (36.25 + 100 / nuDegree j - 85 * X / 8)
        - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z
    12 * H + 4.46 - 0.54 * d ≤ HC 4 ∧
      42 * H + 6.01 - 0.54 * d ≤ HC 6 ∧
      ∀ j : ℕ, 8 ≤ j → 0.25 * sphericalEigenvalue 6 j ≤ HC j := by
  intro β γ a h₀ T Q G L J b HC
  have hG : 0 < G := by norm_num [G, β, γ, a, h₀, T]
  have hg : G * b = 0.265 * G + 0.345 := by
    unfold b
    rw [mul_add, mul_div_cancel₀ _ hG.ne', mul_comm G]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [HC, b, G, L, J, Q, T, h₀, a, β, γ, sphericalEigenvalue, nuDegree]
    linarith only [hd, hX]
  · norm_num [HC, b, G, L, J, Q, T, h₀, a, β, γ, sphericalEigenvalue, nuDegree]
    linarith only [hd, hX]
  · intro j hj
    let Λ := sphericalEigenvalue 6 j
    let Z := 0.4 * Λ + 2.1 - 13 / 44 * Q * (Λ - 24) + 8 * G + J
      + L * (36.25 + 12.5 / nuDegree j)
    have hΛ : 104 ≤ Λ := by
      have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
      unfold Λ sphericalEigenvalue
      push_cast
      linarith only [hj', sq_nonneg ((j : ℝ) - 8)]
    have hν : 0 < nuDegree j := by unfold nuDegree; positivity
    have hpos : 0 ≤ 1 / nuDegree j := by positivity
    have hZ : 0 ≤ Z := by
      dsimp only [Z, G, T, h₀, a, J, L, β, γ, Q]
      rw [show 12.5 / nuDegree j = 12.5 * (1 / nuDegree j) by ring]
      linarith only [hΛ, hpos]
    have hfrac : 2 * (j : ℝ) / (2 * (j : ℝ) + 7) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h := mul_le_of_le_one_left hZ hfrac
    change 0.25 * Λ ≤ H * (Λ - 24) + (0.3 + γ) * (Λ - 6) + G * (8 - b * d)
      + J + L * (36.25 + 100 / nuDegree j - 85 * X / 8)
      - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z
    rw [mul_sub G, ← mul_assoc G b, hg]
    dsimp only [Z, G, L, J, T, h₀, a, Q, β, γ] at h ⊢
    rw [show 12.5 / nuDegree j = 12.5 * (1 / nuDegree j) by ring] at h ⊢
    rw [show 100 / nuDegree j = 100 * (1 / nuDegree j) by ring]
    linarith only [h, hX, hd', hΛ, hpos,
      mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ Λ - 24 by linarith only [hΛ])]

/-- The even tail and quadratic part with the full variance cost subtracted. -/
theorem self_b_even {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 2.19)
    (hd : spread x ≤ 0.335) {H : ℝ} (hH : 0.6094 ≤ H) :
    let β : ℝ := 0.465
    let γ : ℝ := 0.015
    let D := sixHarmonics u x
    let d := spread x
    let a : ℝ := 0.58
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let Dm := (110 * L + 5 * J) / 7
    let QC := fun α : ℝ =>
      8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9 + 4 / 3 * (Dm - α * Dm)) * D.θ
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + (0.3 + γ) * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L * (contractionCost u j / D.t)
    let cost := fun α : ℝ => QC α * D.q 2 + (-G * 0.265 * d * D.U + ∑' i, tail (2 * i + 4))
      + (∑' i, A (2 * i + 2) * D.N (2 * i + 2))
    (7.935 - 10 * H + 1.84 * D.θ - 0.345 * d
      - 166.5 * (0.098 * d + 0.036) / (12 * H + 3.38 - 0.54 * d)) * D.q 2 ≤
      cost 0.56 - 0.345 * d * (D.q 2 + D.U) := by
  intro β γ D d a h₀ T Q G L J Dm QC A tail cost
  have hd0 : 0 ≤ d := spread_nonneg x
  obtain ⟨-, -, -, hθ, -⟩ := degree_coupling hu hF hs ht
  have hq : 0 ≤ D.q 2 := (even_degree_identity (x := x) hu hs ht).2.2.2.1 2
  have hG : 0 < G := by norm_num [G, T, h₀, a, β, γ]
  have hJ : 0 ≤ J := by norm_num [J, h₀, a, β]
  have hL : 0 ≤ L := by norm_num [L, a, β]
  obtain ⟨h4, h6, h46, h2⟩ := self_b_payments hX hd0 hd hθ hH
  obtain ⟨hc4, hc6, hc8⟩ := b_high hX hd0 hd hH
  have ha := self_b_adjacent hu hharm hF hs ht hX h4 h6
  have hh := self_high_bound hu hharm hF hs ht hG.le hJ hL (γ := γ)
    (by norm_num [γ]) (by norm_num [γ]) H (0.265 + 0.345 / G) _ _ 0.25
    (h46.trans hc4) (le_trans (sub_add_cancel _ (1 : ℝ)).le hc6) hc8
  have hg : G * (0.265 + 0.345 / G) = 0.265 * G + 0.345 := by
    rw [mul_add, mul_div_cancel₀ _ hG.ne', mul_comm G]
  exact self_ab_payment hq h2 hg hh ha

end HarmonicMap
