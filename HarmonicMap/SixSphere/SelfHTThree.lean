module

public import HarmonicMap.SixSphere.SelfHTCubic
public import HarmonicMap.SixSphere.SelfHTCubicInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The remaining cubic density

III.5B.4 of `main.tex`. The input L is the squared norm of the lowering
part, Z the complementary squared norm and T the squared norm of the
radial derivative or its residual. Account for (5A.2), (HT4) and (HT3)
in a single inequality for each parity.
-/

public section

namespace HarmonicMap

private theorem ht_cubic_odd {P Q B W r L Z T : ℝ}
    (hl : 0 ≤ L) (hz : 0 ≤ Z) (ht : 0 ≤ T)
    (hp : 9.3 < P - 150 * r) (hq : 21 < Q - 100 * r) (hb : 3.85 ≤ B - 2.5)
    (hw : 15 * W / 1.6 ≤ 9.3) (hw' : 15 * W ≤ 15) :
    3.85 * T + (2.5 * T + W * (15 * (L + Z - 0.375 * L))) +
      r * (150 * L + 100 * Z) ≤ B * T + P * L + Q * Z := by
  rw [show 15 * W / 1.6 = 15 * 0.625 * W by ring] at hw
  linarith only [mul_le_mul_of_nonneg_right hp.le hl,
    mul_le_mul_of_nonneg_right hq.le hz, mul_le_mul_of_nonneg_right hb ht,
    mul_le_mul_of_nonneg_right hw hl, mul_le_mul_of_nonneg_right hw' hz, hz]

private theorem ht_cubic_even {P Q B W r L Z T s σ : ℝ}
    (hl : 0 ≤ L) (hz : 0 ≤ Z) (ht : 0 ≤ T) (hσ : 0 ≤ σ)
    (hp : 41 < P - 155 * r + (31.76 + 7.98 * s))
    (hq : 19 < Q - 155 * r + (31.76 + 7.98 * s))
    (hb : 3.85 ≤ B - 2.5) (hw : 19 * W ≤ 19 * σ) :
    3.85 * T + ((41 + 24 * σ) * L + (19 + 17 * σ) * Z) +
      (2.5 * T + W * (19 * (L + Z - 0.375 * L))) + r * (155 * (L + Z)) ≤
      B * T + P * L + Q * Z + (31.76 + 7.98 * s + 36 * σ) * (L + Z) := by
  linarith only [mul_le_mul_of_nonneg_right hp.le hl, mul_le_mul_of_nonneg_right hq.le hz,
    mul_le_mul_of_nonneg_right hb ht, mul_le_mul_of_nonneg_right hw hl,
    mul_le_mul_of_nonneg_right hw hz, mul_nonneg hσ hl]

/-- Pay the cubic entries of (5A.2) and (HT4), keeping all three terms in (HT3). -/
theorem self_ht_three (odd : Bool) {r σ L Z T : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hl : 0 ≤ L) (hz : 0 ≤ Z) (ht : 0 ≤ T) :
    let s := r ^ 2
    let x := 1 - s
    let κ := 1 + 0.10 * x
    let lam := 5.1 * κ ^ 2 - 4.5 * 0.68 * κ
    let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let D₀ := r * (39.6812 - 9.8865 * x)
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * x)
    let B := selfWRBc + 1.14 * s
    let K := 114.3 - 171.5 * r + 143 * s
    let W := σ * K / (K + 4.5 * σ / s)
    let P := 16 * A + 2 * lam - D₀ + V₀ / 4 - (12.75 * r + 15.13)
    let Q := 16 * A - 8 * lam - D₀ - (12.75 * r + 9.73)
    let V := if odd then 0 else (31.76 + 7.98 * s + 36 * σ) * (L + Z)
    let C := if odd then 150 * L + 100 * Z else 155 * (L + Z)
    let R := if odd then 0 else (41 + 24 * σ) * L + (19 + 17 * σ) * Z
    let c : ℝ := if odd then 15 else 19
    3.85 * T + R + (2.5 * T + W * (c * (L + Z - 0.375 * L))) + r * C ≤
      B * T + P * L + Q * Z + V := by
  intro s x κ lam V₀ D₀ A B K W P Q V C R c
  have h := self_ht_cubic_coefficients (show 1 - s ≤ 1 from sub_le_self _ (sq_nonneg _))
  rw [sub_sub_cancel] at h
  obtain ⟨hp, hq⟩ := self_ht_cubic_input hr.le hr' h.1
  obtain ⟨hp₁, hq₁, hp₂, hq₂⟩ := self_ht_cubic hr.le hr'
  obtain ⟨hw, hw', hw₀⟩ := self_ht_cubic_cost hr hr' hσ hσ'
  rw [mul_assoc (15 : ℝ), mul_div_assoc (15 : ℝ)] at hw hw'
  rw [mul_assoc (19 : ℝ), mul_div_assoc (19 : ℝ)] at hw₀
  change 83.52 + 132.74 * r ^ 2 - 192.545 * r - 9.887 * r ^ 3 ≤
    16 * A + 2 * lam - D₀ + V₀ / 4 - (162.75 * r + 15.13) at hp
  change 60.87 + 133.80 * r ^ 2 - 142.545 * r - 9.887 * r ^ 3 ≤
    16 * A - 8 * lam - D₀ - (112.75 * r + 9.73) at hq
  cases odd <;> simp only [R, c, C, V, ↓reduceIte, add_zero]
  · exact ht_cubic_even (P := P) (Q := Q) (r := r) (s := r ^ 2) hl hz ht hσ
      (by unfold P; linarith only [hp₂, hp]) (by unfold Q; linarith only [hq₂, hq]) h.2 hw₀
  · exact ht_cubic_odd (P := P) (Q := Q) (r := r) hl hz ht
      (by unfold P; linarith only [hp₁, hp]) (by unfold Q; linarith only [hq₁, hq]) h.2 hw hw'

end HarmonicMap
