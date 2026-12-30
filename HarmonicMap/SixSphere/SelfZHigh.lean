module

public import HarmonicMap.SixSphere.SelfZDHigh

/-!
# The high even degrees after the diagonal variations

III.1.13, `main.tex` lines 7782–7803. At degree four the slope in (HC)
allows the improved contraction estimate (ZD). Deduct the common cost
`1.31 U` before bounding the remaining diagonal terms.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem z_high_coeffs {H d X : ℝ} (hX : X ≤ 1.89) (hd : d ≤ 0.30) (hH : 0.52426 ≤ H) :
    let β : ℝ := 0.4
    let γ : ℝ := 0.02
    let a : ℝ := 0.58
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let b := G * 0.265 * d + 1.31
    let Z := fun j => 0.4 * sphericalEigenvalue 6 j + 2.1
      - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24) + 8 * G + J
      + L * (36.25 + 12.5 / nuDegree j)
    let HC := fun j => H * (sphericalEigenvalue 6 j - 24)
      + (0.3 + γ) * (sphericalEigenvalue 6 j - 6) + 8 * G - b
      + J + L * (36.25 + 100 / nuDegree j - 85 * X / 8)
      - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z j
    5 * L * 5.90 ≤ 8 / 15 * Z 4 ∧
      12 * H + 5.90 ≤ HC 4 + L * (85 * X / 8 - X) ∧
      42 * H + 5.36 ≤ HC 6 ∧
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
  refine le_trans (b := 0.48 * sphericalEigenvalue 6 j - 26) (by linarith only [hΛ]) ?_
  dsimp only [HC, Z, b, G, L, J, T, h₀, a, Q, β, γ] at h ⊢
  rw [show 12.5 / nuDegree j = 12.5 * (1 / nuDegree j) by ring] at h ⊢
  rw [show 100 / nuDegree j = 100 * (1 / nuDegree j) by ring]
  linarith only [h, hX, hd, hΛ, hpos, mul_nonneg (sub_nonneg.mpr hH)
    (show 0 ≤ sphericalEigenvalue 6 j - 24 by linarith only [hΛ])]

/-- **III.1.13**, the higher diagonal terms available for the adjacent pairs in (J3). -/
theorem self_z_high {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 1.89)
    (hd : spread x ≤ 0.30) {H : ℝ} (hH : 0.52426 ≤ H) :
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
    (12 * H + 5.90) * D.q 4 + (42 * H + 5.36) * D.q 6 +
      (∑' i : ℕ, 0.23 * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)) ≤
      -(G * 0.265 * d + 1.31) * D.U + ∑' i : ℕ, tail (2 * i + 4) := by
  intro β γ D d a h₀ T Q G L J tail
  have hG : 0 ≤ G := by norm_num [G, T, h₀, a, β, γ]
  have hJ : 0 ≤ J := by norm_num [J, h₀, a, β]
  have hL : 0 ≤ L := by norm_num [L, a, β]
  obtain ⟨hz, h₄, h₆, h₈⟩ := z_high_coeffs hX hd hH
  exact self_zd_high_bound hu hharm hF hs ht hG hJ hL (γ := γ)
    (by norm_num [γ]) (by norm_num [γ]) H (G * 0.265 * d + 1.31)
    (12 * H + 5.90) (42 * H + 5.36) 0.23 hz h₄ h₆ h₈

end HarmonicMap
