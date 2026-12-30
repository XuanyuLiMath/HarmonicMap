module

public import HarmonicMap.SixSphere.SelfRERho

/-!
# The full sum of squares for the angular cubic

III.3A.3, (RE13), `main.tex` lines 12035–12068. Sum each row first,
retaining the squared row mean. The mixed term then reduces to the
weighted pair differences in the numerator of ρ.
-/

open Finset

public section

namespace HarmonicMap

private theorem re_q_entry (a b d t m y C H : ℝ) (hb : b ^ 2 = y + t) :
    (-C * a * t - H * ((d - t) * b - m)) ^ 2 =
      C ^ 2 * a ^ 2 * t ^ 2 +
      2 * C * H * a * (d * (b * t) - b * t ^ 2 - m * t) +
      H ^ 2 * (d ^ 2 * (y + t) - 2 * d * (y * t + t ^ 2) + y * t ^ 2 + t ^ 3 -
        2 * m * (d * b - b * t) + m ^ 2) := by
  linear_combination H ^ 2 * (d - t) ^ 2 * hb

/-- The squared norm of all six centered rows, including at zero variance. -/
theorem self_re_q_total (a δ : Fin 6 → ℝ) {y v : ℝ} (hδ : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (ha : ∀ i, a i ^ 2 = y + δ i) (C H : ℝ) :
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let R := ∑ i, ∑ j ∈ Ioi i, a i * a j * (δ i - δ j) ^ 2
    let Q := fun i j => -C * a i * δ j - H * ((δ i - δ j) * a j - (S * δ i - T) / 6)
    (∑ i, ∑ j, Q i j ^ 2) = (42 * v * y) * C ^ 2 - 2 * R * C * H +
      (84 * v * y + 6 * (∑ i, δ i ^ 3) - (7 * v * S ^ 2 + 6 * T ^ 2) / 6) * H ^ 2 := by
  intro S T R Q
  let M := ∑ i, a i * δ i ^ 2
  let U := ∑ i, δ i ^ 3
  have hr : S * M - T ^ 2 = R := self_re_rho a δ
  have hrow (i) : (∑ j, Q i j ^ 2) =
      C ^ 2 * (7 * v * (y + δ i)) +
      2 * C * H * (T * (a i * δ i) - M * a i) +
      H ^ 2 * (6 * y * δ i ^ 2 - 14 * v * δ i + 7 * v * y + U -
        1 / 6 * (S ^ 2 * δ i ^ 2 - 2 * S * T * δ i + T ^ 2)) := by
    rw [sum_congr rfl fun j _ => re_q_entry (a i) (a j) (δ i) (δ j)
      ((S * δ i - T) / 6) y C H (ha j)]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hδ, hv, ha i,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    unfold S T M U
    ring
  rw [← hr]
  simp only [hrow, sum_add_distrib, sum_sub_distrib, ← mul_sum, hδ, hv,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold S T U
  ring

end HarmonicMap
