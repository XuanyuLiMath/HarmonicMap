module

public import HarmonicMap.SixSphere.SelfHighBound
public import HarmonicMap.SixSphere.SelfHighRows
public import HarmonicMap.SixSphere.SelfShortAdjacent
public import HarmonicMap.SixSphere.SelfShortPayments
public import HarmonicMap.SixSphere.SpreadBasic

/-!
# Short-range even-degree comparison

III.1.9, (26)–(28). Cancel all degrees above two with the projection
and adjacent-degree losses. The variance payment is kept separate.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem short_even_payment {B q P Q T A c₄ c₆ S : ℝ}
    (hq : 0 ≤ q) (hp : P - Q ≤ B)
    (hh : c₄ + c₆ + S ≤ T) (ha : -(P * q + c₄ + c₆ + S) ≤ A) :
    -(B * q) ≤ Q * q + T + A := by
  linarith only [mul_le_mul_of_nonneg_right hp hq, hh, ha]

/-- In rows I and II use the full lowering payment. In the third row use
a fraction .70. The estimates are on the original harmonic coefficients. -/
theorem self_short_even {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 2.6)
    (hd : spread x ≤ 0.75) (β γ H : ℝ) :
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
    let cost := fun α : ℝ => QC α * D.q 2 + (-G * 0.40 * d * D.U + ∑' i, tail (2 * i + 4))
      + (∑' i, A (2 * i + 2) * D.N (2 * i + 2))
    (β = 0.30 → γ = 0.02 → 0.3818 ≤ H →
      let B := max (10 * H - 5.588 + 101.5 * (0.098 * d + 0.036) /
        (12 * H + 2.73 - 0.472 * d)) 0
      (-(B * D.q 2)) ≤ cost 1) ∧
    (β = 0.42 → γ = 0.08 → 0.53452 ≤ H →
      let B := max (10 * H - 7.81 + 166 * (0.098 * d + 0.036) /
        (12 * H + 5 - 0.56 * d)) 0
      (-(B * D.q 2)) ≤ cost 1) ∧
    (β = 0.47 → γ = 0.08 → x 0 ≤ 2.32 → 0.5981 ≤ H →
      let B := max (10 * H - 8.62 + 193 * (0.098 * d + 0.036) /
        (12 * H + 5.6 - 0.590 * d)) 0
      (-(B * D.q 2)) ≤ cost 0.70) := by
  intro D d a h₀ T Q G L J Dm QC A tail cost
  have hd0 : 0 ≤ d := spread_nonneg x
  obtain ⟨-, -, -, hθ, -⟩ := degree_coupling hu hF hs ht
  have hq : 0 ≤ D.q 2 := (even_degree_identity (x := x) hu hs ht).2.2.2.1 2
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl rfl hH B
    have hG : 0 ≤ G := by norm_num [G, T, h₀, a]
    have hJ : 0 ≤ J := by norm_num [J, h₀, a]
    have hL : 0 ≤ L := by norm_num [L, a]
    obtain ⟨h4, h6, h46, h2⟩ :=
      (self_short_payments 0.30 0.02 (H := H) hX hd hθ).1 rfl rfl hH
    obtain ⟨hc4, hc6, hc8⟩ :=
      (self_short_high_rows 0.30 0.02 (H := H) hX hd0 hd).1 rfl rfl hH
    have ha := (self_short_adjacent hu hharm hF hs ht hX 0.30 0.02 h4 h6).1 rfl rfl
    have hh := self_high_bound hu hharm hF hs ht hG hJ hL (γ := 0.02)
      (by norm_num) (by norm_num) H 0.40 _ _ 0.20
      (h46.trans hc4) (le_trans (sub_add_cancel _ (1 : ℝ)).le hc6) hc8
    exact short_even_payment hq h2 hh ha
  · rintro rfl rfl hH B
    have hG : 0 ≤ G := by norm_num [G, T, h₀, a]
    have hJ : 0 ≤ J := by norm_num [J, h₀, a]
    have hL : 0 ≤ L := by norm_num [L, a]
    obtain ⟨h4, h6, h46, h2⟩ :=
      (self_short_payments 0.42 0.08 (H := H) hX hd hθ).2.1 rfl rfl hH
    obtain ⟨hc4, hc6, hc8⟩ :=
      (self_short_high_rows 0.42 0.08 (H := H) hX hd0 hd).2.1 rfl rfl hH
    have ha := (self_short_adjacent hu hharm hF hs ht hX 0.42 0.08 h4 h6).2.1 rfl rfl
    have hh := self_high_bound hu hharm hF hs ht hG hJ hL (γ := 0.08)
      (by norm_num) (by norm_num) H 0.40 _ _ 0.30
      (h46.trans hc4) (le_trans (sub_add_cancel _ (1 : ℝ)).le hc6) hc8
    exact short_even_payment hq h2 hh ha
  · rintro rfl rfl hX' hH B
    have hG : 0 ≤ G := by norm_num [G, T, h₀, a]
    have hJ : 0 ≤ J := by norm_num [J, h₀, a]
    have hL : 0 ≤ L := by norm_num [L, a]
    obtain ⟨h4, h6, h46, h2⟩ :=
      (self_short_payments 0.47 0.08 (H := H) hX hd hθ).2.2 rfl rfl hX' hH
    obtain ⟨hc4, hc6, hc8⟩ :=
      (self_short_high_rows 0.47 0.08 (H := H) hX hd0 hd).2.2 rfl rfl hX' hH
    have ha := (self_short_adjacent hu hharm hF hs ht hX 0.47 0.08 h4 h6).2.2 rfl rfl hX'
    have hh := self_high_bound hu hharm hF hs ht hG hJ hL (γ := 0.08)
      (by norm_num) (by norm_num) H 0.40 _ _ 0.30
      (h46.trans hc4) (le_trans (sub_add_cancel _ (1 : ℝ)).le hc6) hc8
    exact short_even_payment hq h2 hh ha

end HarmonicMap
