module

public import HarmonicMap.SixSphere.SelfHTInteraction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorption of the high angular interactions

III.5B.2 of `main.tex`, (HT). The angular spectral gap bounds the
energy-to-mass ratio from below when the mass is positive.
-/

public section

namespace HarmonicMap

/-- Pay the interactions from angular energy and retain the 7.68σ/s reserve. -/
theorem self_ht_absorb {A E s σ : ℝ} (ha : 0 ≤ A) (he : 32 * A ≤ E)
    (hs : 0 < s) (hs' : s ≤ 1) (hσ : 0 ≤ σ) :
    43.5 * Real.sqrt σ * A + 6.306 * Real.sqrt σ * Real.sqrt E * Real.sqrt A +
      2 * σ * A + 7.68 * σ / s * A ≤ σ / s * E + 72.4 * s * A := by
  have hE : 0 ≤ E := le_trans (by positivity) he
  rcases ha.eq_or_lt with h | h
  · subst A
    simp only [Real.sqrt_zero, mul_zero, add_zero]
    positivity
  let n := Real.sqrt (E / A)
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hn₂ : n ^ 2 = E / A := Real.sq_sqrt (by positivity)
  have hgap : 32 ≤ n ^ 2 := by rw [hn₂]; exact (le_div_iff₀ h).mpr he
  have hmass : n ^ 2 * A = E := by rw [hn₂, div_mul_cancel₀ _ h.ne']
  have hroot : n * A = Real.sqrt E * Real.sqrt A := by
    rw [← hmass, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn, mul_assoc,
      Real.mul_self_sqrt ha]
  have hi := (self_ht_interaction (c := 6.306) hn (by norm_num) hs hs' hσ
    (Or.inl ⟨hgap, by norm_num⟩)).2
  calc
    _ = ((43.5 + 6.306 * n) * Real.sqrt σ + 2 * σ + 7.68 * σ / s) * A := by
      rw [mul_assoc (6.306 * Real.sqrt σ), ← hroot]
      ring
    _ ≤ (σ * n ^ 2 / s + 72.4 * s) * A := mul_le_mul_of_nonneg_right hi ha
    _ = _ := by rw [← hmass]; ring

end HarmonicMap
