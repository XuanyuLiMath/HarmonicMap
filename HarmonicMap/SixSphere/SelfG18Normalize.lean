module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Normalizing the comparison between degrees two and four

III.1.26, `main.tex` lines 10158–10240. Keep the mixed mass and its
weighted moment in the same units as the two savings from the mean.
-/

public section

namespace HarmonicMap

/-- Divide the signed comparison by the energy excess after changing frames. -/
theorem self_g_eighteen_normalize
    {t q q₄ B H ℓ M V θ Q F W m n r QC N N₄ X : ℝ}
    (ht : 0 < t) (hN : N = t * q) (h₄ : N₄ = t * q₄) (hX : X = θ * (t * q))
    (hQ : Q / t = n + 12 * (9 / 22) * 0.30 / (2.16 + 21.182886) * r)
    (hm : W / t = m)
    (hc : (7.028 - 10 * H + 6.08 * θ) * q ≤ QC * q)
    (ha : (0.55 + 2.41 * ℓ) * (N - M) + (4.41 - 2.19 * B + 2.84 * ℓ) * M +
      (2.16 + 21.182886) * Q + 0.893 * B * (22 / 18 * F) ≤
        (7.029 - 10 * H - 0.417) * N + 6.08 * X +
          0.061047 * (4 / 11) * (N - X) - 0.30 * (13 / 44) * 10 * W +
          (12 * H + 5.1) * N₄ + 0.200 * M + 1.2 * 0.672741 * V) :
    (0.55 + 2.41 * ℓ) * (q - M / t) + (4.41 - 2.19 * B + 2.84 * ℓ) * (M / t) -
      (0.200 * M + 1.2 * 0.672741 * V) / t ≤
      (QC + 0.061047 * (4 / 11) * (1 - θ) - 0.416) * q +
      0.30 * (13 / 44) * (((14 : ℝ) - 24) * m) + (12 * H + 5.1) * q₄ +
      ((0.18 * ((10 : ℝ) - 22) - 21.182886) * n +
        (9 / 22) * 0.30 * (10 - 22) * r - 0.893 * B * (22 / 18 * (F / t))) := by
  rw [hN, h₄, hX, (div_eq_iff ht.ne').mp hQ, (div_eq_iff ht.ne').mp hm] at ha
  apply le_of_mul_le_mul_left _ ht
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) ha + t * hc

end HarmonicMap
