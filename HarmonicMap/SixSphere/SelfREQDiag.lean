module

public import HarmonicMap.SixSphere.SelfRERho

/-!
# The diagonal sum for the angular cubic

III.3A.3, (RE13), `main.tex` lines 12035–12068. Centering the
multiplier rows leaves a mixed term given by the numerator of ρ.
The expansion uses no division by the variance.
-/

open Finset

public section

namespace HarmonicMap

/-- The sum of squares of the six diagonal entries in the centered multiplier. -/
theorem self_re_q_diag (a δ : Fin 6 → ℝ) {y v : ℝ} (hδ : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (ha : ∀ i, a i ^ 2 = y + δ i) (C H : ℝ) :
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let R := ∑ i, ∑ j ∈ Ioi i, a i * a j * (δ i - δ j) ^ 2
    let Q := fun i j => -C * a i * δ j - H * ((δ i - δ j) * a j - (S * δ i - T) / 6)
    (∑ i, Q i i ^ 2) = (7 * v * y + (∑ i, δ i ^ 3)) * C ^ 2 - R / 3 * C * H +
      (7 * v * S ^ 2 + 6 * T ^ 2) / 36 * H ^ 2 := by
  intro S T R Q
  have hr : S * (∑ i, a i * δ i ^ 2) - T ^ 2 = R := self_re_rho a δ
  have hdiag (i) : Q i i ^ 2 =
      C ^ 2 * (y * δ i ^ 2 + δ i ^ 3) -
      C * H / 3 * (S * (a i * δ i ^ 2) - T * (a i * δ i)) +
      H ^ 2 / 36 * (S ^ 2 * δ i ^ 2 - 2 * S * T * δ i + T ^ 2) := by
    unfold Q
    linear_combination C ^ 2 * δ i ^ 2 * ha i
  rw [← hr]
  simp only [hdiag, sum_add_distrib, sum_sub_distrib, ← mul_sum, hδ, hv,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold T
  ring

end HarmonicMap
