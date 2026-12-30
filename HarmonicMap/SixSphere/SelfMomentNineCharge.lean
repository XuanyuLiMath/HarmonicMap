module

public import HarmonicMap.SixSphere.SelfMomentNineHigh
import HarmonicMap.SixSphere.ReductionRows
import Mathlib.Tactic.Linarith

/-!
# Summing the adjacent charges above degree five

III.3E.5, `main.tex` lines 13397–13411. For each pair use one
eighth of the lower energy and at most 0.475 of the upper energy.
Only the first degree in the tail lacks a preceding pair, so it
can retain the full degree-six reserve.
-/

public section

namespace HarmonicMap

private theorem moment_nine_charge_sum (E F : ℕ → ℝ) (R : ℝ)
    (he : ∀ i, 0 ≤ E i) (se : Summable E) (sf : Summable F)
    (hr : R + 0.125 * E 0 ≤ 0.757 * E 0)
    (hf : ∀ i, F i ≤ 0.125 * E i + 0.475 * E (i + 1)) :
    R + (∑' i, F i) ≤
      0.757 * (∑' i, E (2 * i)) + 0.60 * (∑' i, E (2 * i + 1)) := by
  have st := (summable_nat_add_iff 1).mpr se
  have hsum := sf.tsum_le_tsum hf ((se.mul_left 0.125).add (st.mul_left 0.475))
  rw [(se.mul_left 0.125).tsum_add (st.mul_left 0.475), tsum_mul_left, tsum_mul_left] at hsum
  have sev : Summable (fun i : ℕ => E (2 * i)) :=
    se.comp_injective (i := fun i : ℕ => 2 * i) (mul_right_injective₀ two_ne_zero)
  have sod : Summable (fun i : ℕ => E (2 * i + 1)) :=
    se.comp_injective (i := fun i : ℕ => 2 * i + 1) fun _ _ h => by simpa using h
  have h₀ : E 0 ≤ ∑' i, E (2 * i) := le_hasSum sev.hasSum 0 fun i _ => he _
  linarith only [hsum, se.tsum_eq_zero_add, tsum_even_add_odd (f := E) sev sod, hr, h₀]

/-- The even and odd tail energies pay for (M.9) and retain 41.71 at degree six. -/
theorem self_moment_nine_charge {n A : ℕ → ℝ} (hn : ∀ k, 0 ≤ n k)
    (hs : Summable fun k => sphericalEigenvalue 6 k * n k) (ha : Summable A)
    (h : ∀ k, 6 ≤ k → A k ≤ sphericalEigenvalue 6 k / 8 * (n k + n (k + 1))) :
    41.71 * n 6 + (∑' k : ℕ, A (k + 6)) ≤
      0.757 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 6) * n (2 * i + 6)) +
      0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * n (2 * i + 7)) := by
  let E := fun i : ℕ => sphericalEigenvalue 6 (i + 6) * n (i + 6)
  refine moment_nine_charge_sum E (fun i => A (i + 6)) (41.71 * n 6)
    (fun i => mul_nonneg (eig6_nonneg _) (hn _)) ((summable_nat_add_iff 6).mpr hs)
    ((summable_nat_add_iff 6).mpr ha) ?_ ?_
  · change 41.71 * n 6 + 0.125 * (sphericalEigenvalue 6 6 * n 6) ≤
      0.757 * (sphericalEigenvalue 6 6 * n 6)
    linarith only [mul_le_mul_of_nonneg_right self_moment_nine_six (hn 6)]
  · intro i
    refine (h (i + 6) (by omega)).trans ?_
    have hc := self_moment_nine_energy (i + 6 + 1) (by omega)
    rw [Nat.add_sub_cancel] at hc
    unfold E
    rw [show i + 1 + 6 = i + 6 + 1 by omega]
    linarith only [mul_le_mul_of_nonneg_right hc (hn (i + 6 + 1))]

end HarmonicMap
