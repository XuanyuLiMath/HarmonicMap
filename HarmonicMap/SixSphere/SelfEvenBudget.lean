module

public import HarmonicMap.SixSphere.SelfHighBound
public import HarmonicMap.SixSphere.SelfHighRows
public import HarmonicMap.SixSphere.SelfEvenRows
public import HarmonicMap.SixSphere.SelfAdjacentSum
public import HarmonicMap.SixSphere.SpreadBasic

/-!
# The centered even cost for the first two comparisons

III.1.8, equation (22). Cancel the higher-degree series and account
for the remaining degree-two and variance costs using the same mass.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem self_even_payment {q U R v B V P W K T A c₄ c₆ S : ℝ}
    (hq : 0 ≤ q) (hU : 0 ≤ U) (hv : R * v = 8 * q + 30 * U)
    (hB : 0 ≤ B) (hV : 0 ≤ V) (hP : P - K ≤ B) (hW : W ≤ V)
    (hh : c₄ + c₆ + S ≤ T)
    (ha : -(P * q + c₄ + c₆ + S) ≤ A) :
    -(R * v * ((B + V) / 8)) ≤ K * q + T + A - W * (q + U) := by
  rw [hv]
  linarith only [hh, ha, mul_le_mul_of_nonneg_right hP hq,
    mul_le_mul_of_nonneg_right hW (add_nonneg hq hU), mul_nonneg hB hU, mul_nonneg hV hU]

private theorem self_eight_le {j : ℕ} (hj : 8 ≤ j) : 104 ≤ sphericalEigenvalue 6 j := by
  have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
  unfold sphericalEigenvalue
  push_cast
  nlinarith only [hj', sq_nonneg ((j : ℝ) - 8)]

/-- **(22)** with the variance term included in each of the two budgets. -/
theorem self_even_budget {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 2.963)
    (hd : spread x ≤ 1.51) (β γ H : ℝ) :
    let D := sixHarmonics u x
    let d := spread x
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let W := 52.5 * L + 16 * G + 135 / 11 * Q
    let QC := 8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9) * D.θ
    let P := 0.098 * d + 0.036
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + (0.3 + γ) * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L * (contractionCost u j / D.t)
    let cost := QC * D.q 2 + (-G * 0.40 * d * D.U + ∑' i, tail (2 * i + 4))
      + (∑' i, A (2 * i + 2) * D.N (2 * i + 2))
    (β = 0.30 → γ = 0.02 → 0.3818 + G * d / 18 ≤ H →
      let B := max (10 * H - 5.53 + 101.5 * P / (12 * H + 2.04 - 0.242 * d)) 0
      (-(D.R₀ * D.vStar * ((B + 0.845 * d) / 8))) ≤
        cost - W ^ 2 * (0.024 * d) / (4 * 3) * (D.q 2 + D.U)) ∧
    (β = 0.42 → γ = 0.08 → 1.4 * 0.3818 + G * d / 18 ≤ H →
      let B := max (10 * H - 7.73 + 166 * P / (12 * H + 4.15 - 0.48 * d)) 0
      (-(D.R₀ * D.vStar * ((B + 1.02 * d) / 8))) ≤
        cost - W ^ 2 * (0.022 * d) / (4 * 3.6) * (D.q 2 + D.U) ∧
      -(D.R₀ * D.vStar * (B / 8)) ≤ cost) := by
  intro D d a h₀ T Q G L J W QC P A tail cost
  have hd0 : 0 ≤ d := spread_nonneg x
  obtain ⟨-, -, -, hθ, -⟩ := degree_coupling hu hF hs ht
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have hR : 0 < D.R₀ := by
    have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) (sub_pos.mpr ht).le
    change 0 < 1 + 6 * D.eStar
    linarith
  have hv : D.R₀ * D.vStar = 8 * D.q 2 + 30 * D.U := mul_div_cancel₀ _ hR.ne'
  constructor
  · rintro rfl rfl hH B
    have hG : 0 ≤ G := by norm_num [G, T, h₀, a]
    have hJ : 0 ≤ J := by norm_num [J, h₀, a]
    have hL : 0 ≤ L := by norm_num [L, a]
    have hH' : 0.3818 ≤ H :=
      le_trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg hG hd0) (by norm_num))) hH
    obtain ⟨h4, h6, h46, h2, hw⟩ :=
      (self_even_rows 0.30 0.02 (H := H) hX hd0 hd hθ).1 rfl rfl hH
    obtain ⟨hc4, hc6, hc8⟩ :=
      (self_high_rows 0.30 0.02 (H := H) hX hd0 hd).1 rfl rfl hH'
    have ha := (self_adjacent_sum hu hharm hF hs ht hX 0.30 0.02 h4 h6).1 rfl rfl
    have hh := self_high_bound hu hharm hF hs ht hG hJ hL (γ := 0.02)
      (by norm_num) (by norm_num) H 0.40 _ _ 0.20
      (h46.trans hc4) (le_trans (by
        change 42 * H + 4.72 - 0.242 * d + 1 ≤ 42 * H + 5.72 - 0.242 * d
        linarith) hc6)
      (fun j hj => le_trans (by linarith only [self_eight_le hj]) (hc8 j hj))
    exact self_even_payment (hq 2) hU hv (le_max_right _ _) (by positivity) h2 hw hh ha
  · rintro rfl rfl hH B
    have hG : 0 ≤ G := by norm_num [G, T, h₀, a]
    have hJ : 0 ≤ J := by norm_num [J, h₀, a]
    have hL : 0 ≤ L := by norm_num [L, a]
    have hH' : 1.4 * 0.3818 ≤ H :=
      le_trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg hG hd0) (by norm_num))) hH
    obtain ⟨h4, h6, h46, h2, hw⟩ :=
      (self_even_rows 0.42 0.08 (H := H) hX hd0 hd hθ).2 rfl rfl hH
    obtain ⟨hc4, hc6, hc8⟩ :=
      (self_high_rows 0.42 0.08 (H := H) hX hd0 hd).2 rfl rfl hH'
    have ha := (self_adjacent_sum hu hharm hF hs ht hX 0.42 0.08 h4 h6).2 rfl rfl
    have hh := self_high_bound hu hharm hF hs ht hG hJ hL (γ := 0.08)
      (by norm_num) (by norm_num) H 0.40 _ _ 0.30
      (h46.trans hc4) (le_trans (by
        change 42 * H + 9.16 - 0.29 * d + 1 ≤ 42 * H + 10.16 - 0.29 * d
        linarith) hc6)
      (fun j hj => le_trans (by linarith only [self_eight_le hj]) (hc8 j hj))
    refine ⟨self_even_payment (hq 2) hU hv (le_max_right _ _) (by positivity) h2 hw hh ha, ?_⟩
    have h := self_even_payment (hq 2) hU hv (le_max_right _ _) (le_refl 0) h2 (le_refl 0) hh ha
    simpa only [add_zero, zero_mul, sub_zero] using h

end HarmonicMap
