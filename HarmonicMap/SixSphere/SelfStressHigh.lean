module

public import HarmonicMap.SixSphere.SelfZDHigh

/-!
# Higher even degrees in the two full stress tests

In `main.tex` III.1.16, lines 8383–8414, the unweighted fourth-degree
estimate (ZD) already gives the smaller constant 5.22 in row I.
We can therefore discard the remaining slope in the fourth-degree angle.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem stress_high_tail {H G J L b X : ℝ} (hH : 0.57375 ≤ H)
    (hG : 0 ≤ G) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hb : b + L * (85 * X / 8) ≤ 5)
    (j : ℕ) (hj : 8 ≤ j) :
    let Z := 0.4 * sphericalEigenvalue 6 j + 2.1
      - 13 / 44 * 0.44 * (sphericalEigenvalue 6 j - 24) + 8 * G + J
      + L * (36.25 + 12.5 / nuDegree j)
    0.21 * sphericalEigenvalue 6 j ≤ H * (sphericalEigenvalue 6 j - 24)
      + 0.3 * (sphericalEigenvalue 6 j - 6) + 8 * G - b
      + J + L * (36.25 + 100 / nuDegree j - 85 * X / 8)
      - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z := by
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

private theorem stress_high_coeffs {H β τ u₀ k₄ k₆ X d : ℝ}
    (hrow : (β = 0.425 ∧ τ = 0.030 ∧ u₀ = 1.15 ∧ k₄ = 5.22 ∧ k₆ = 3.50 ∧
        X ≤ 1.89 ∧ d ≤ 0.25 ∧ 0.57375 ≤ H) ∨
      (β = 0.48 ∧ τ = 0.0475 ∧ u₀ = 0.95 ∧ k₄ = 5.60 ∧ k₆ = 3.80 ∧
        X ≤ 1.693 ∧ d ≤ 0.08 ∧ 0.648 ≤ H)) :
    let a : ℝ := 0.60
    let G := 0.36 + β * (0.756 - 7 * τ)
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let b := G * 0.265 * d + u₀
    let Z := fun j => 0.4 * sphericalEigenvalue 6 j + 2.1
      - 13 / 44 * 0.44 * (sphericalEigenvalue 6 j - 24) + 8 * G + J
      + L * (36.25 + 12.5 / nuDegree j)
    let HC := fun j => H * (sphericalEigenvalue 6 j - 24)
      + 0.3 * (sphericalEigenvalue 6 j - 6) + 8 * G - b
      + J + L * (36.25 + 100 / nuDegree j - 85 * X / 8)
      - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z j
    0 ≤ G ∧ 0 ≤ J ∧ 0 ≤ L ∧ 0.57375 ≤ H ∧ b + L * (85 * X / 8) ≤ 5 ∧
      5 * L * 5.90 ≤ 8 / 15 * Z 4 ∧
      12 * H + k₄ ≤ HC 4 + L * (85 * X / 8 - X) ∧ 42 * H + k₆ ≤ HC 6 := by
  rcases hrow with ⟨rfl, rfl, rfl, rfl, rfl, hX, hd, hH⟩ | ⟨rfl, rfl, rfl, rfl, rfl, hX, hd, hH⟩
  all_goals
    intro a G L J b Z HC
    norm_num [HC, Z, b, G, L, J, a, sphericalEigenvalue, nuDegree]
    exact ⟨by linarith only [hH], by linarith only [hX, hd],
      by linarith only [hX, hd], by linarith only [hX, hd]⟩

/-- Higher diagonal contributions after paying the common loss on the even tail. -/
theorem self_stress_high {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {H β τ u₀ k₄ k₆ : ℝ}
    (hrow : (β = 0.425 ∧ τ = 0.030 ∧ u₀ = 1.15 ∧ k₄ = 5.22 ∧ k₆ = 3.50 ∧
        x 0 ≤ 1.89 ∧ spread x ≤ 0.25 ∧ 0.57375 ≤ H) ∨
      (β = 0.48 ∧ τ = 0.0475 ∧ u₀ = 0.95 ∧ k₄ = 5.60 ∧ k₆ = 3.80 ∧
        x 0 ≤ 1.693 ∧ spread x ≤ 0.08 ∧ 0.648 ≤ H)) :
    let D := sixHarmonics u x
    let d := spread x
    let a : ℝ := 0.60
    let G := 0.36 + β * (0.756 - 7 * τ)
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + 0.3 * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * 0.44 * (sphericalEigenvalue 6 j - 24)
          + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L * (contractionCost u j / D.t)
    (12 * H + k₄) * D.q 4 + (42 * H + k₆) * D.q 6 +
      (∑' i : ℕ, 0.21 * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)) ≤
      -(G * 0.265 * d + u₀) * D.U + ∑' i : ℕ, tail (2 * i + 4) := by
  intro D d a G L J tail
  obtain ⟨hG, hJ, hL, hH, hb, hz, h₄, h₆⟩ := stress_high_coeffs hrow
  have h := self_zd_high_bound hu hharm hF hs ht hG hJ hL (γ := 0)
    le_rfl (by norm_num) H (G * 0.265 * d + u₀) (12 * H + k₄) (42 * H + k₆) 0.21
  simp only [mul_zero, add_zero] at h
  exact h hz h₄ h₆ (stress_high_tail hH hG hJ hL hb)

end HarmonicMap
