module

public import HarmonicMap.SixSphere.SelfZDHigh

/-!
# Higher even degrees for (J9)

III.1.22, `main.tex` lines 9416–9528. The unweighted degree-four estimate
suffices after reserving 2U. Above six use the bound 2j / (2j + 7) ≤ 1.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem g_fourteen_high_tail {H G J L b X : ℝ} (hH : 0.9045 ≤ H)
    (hG : 0 ≤ G) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hb : b + L * (85 * X / 8) ≤ 7)
    (j : ℕ) (hj : 8 ≤ j) :
    let Z := 0.4 * sphericalEigenvalue 6 j + 2.1
      - 13 / 44 * 0.44 * (sphericalEigenvalue 6 j - 24) + 8 * G + J
      + L * (36.25 + 12.5 / nuDegree j)
    0.4 * sphericalEigenvalue 6 j ≤ H * (sphericalEigenvalue 6 j - 24)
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

/-- Higher diagonal contributions after paying the common loss on the even tail. -/
theorem self_g_fourteen_high {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {H : ℝ}
    (hX : x 0 ≤ 1.754) (hd : spread x ≤ 0.226) (hH : 0.9045 ≤ H) :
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
    (12 * H + 7.3) * D.q 4 + (42 * H + 3.50) * D.q 6 +
      (∑' i : ℕ, 0.4 * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)) ≤
      -(G * 0.265 * d + 0.113 + 2) * D.U + ∑' i : ℕ, tail (2 * i + 4) := by
  intro D d a G L J tail
  have hG : 0 ≤ G := by norm_num [G, a]
  have hL : 0 ≤ L := by norm_num [L, a]
  have hJ : 0 ≤ J := by norm_num [J, a]
  have hb : G * 0.265 * d + 0.113 + 2 + L * (85 * x 0 / 8) ≤ 7 := by
    unfold G L a d
    linarith only [hd, hX]
  have h := self_zd_high_bound hu hharm hF hs ht hG hJ hL (γ := 0)
    le_rfl (by norm_num) H (G * 0.265 * d + 0.113 + 2) (12 * H + 7.3) (42 * H + 3.50) 0.4
  simp only [mul_zero, add_zero] at h
  refine h ?_ ?_ ?_ (g_fourteen_high_tail hH hG hJ hL hb)
  all_goals
    norm_num [G, L, J, a, d, sphericalEigenvalue, nuDegree]
  all_goals linarith only [hd, hX]

end HarmonicMap
