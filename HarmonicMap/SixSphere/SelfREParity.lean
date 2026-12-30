module

public import HarmonicMap.SixSphere.SelfRESeries

/-!
# The two parity sums of the rotation identity

III.3A.2–3B, `main.tex` lines 11922–11958 and 12145–12159.
Separate degree one and leave all four constrained sums explicit.
-/

public section

namespace HarmonicMap

private theorem re_parity_split (F : ℕ → ℝ) (h : Summable F) :
    (∑' i : ℕ, F (2 * i)) + F 1 + (∑' i : ℕ, F (2 * i + 3)) = ∑' j, F j := by
  have he : Summable (fun i : ℕ => F (2 * i)) :=
    h.comp_injective (i := fun i : ℕ => 2 * i) (mul_right_injective₀ two_ne_zero)
  have ho : Summable (fun i : ℕ => F (2 * i + 1)) :=
    h.comp_injective (i := fun i : ℕ => 2 * i + 1) fun _ _ e => by simpa using e
  rw [← tsum_even_add_odd (f := F) he ho, ho.tsum_eq_zero_add, add_assoc]
  simp only [mul_zero, zero_add, mul_add, mul_one, add_assoc]

/-- The scalar version of (3A.2), with the first diagonal moved to the left. -/
theorem self_re_parity {M C : ℕ → ℝ} {s v ℓ l A B R : ℝ}
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hl : l = s * ℓ)
    (hm : Summable M) (hc : Summable C) (h : HasSum (fun j => -M j - 2 * C j) 0)
    (h₁ : -M 1 = 23 * (s - s * ℓ) / 63 + 4 * s * v)
    (h₂ : C 1 = R)
    (hde : A + B ≤ 0.3393 * s + 0.8873 * s * v - 0.3838 * l) :
    (A - (∑' i : ℕ, M (2 * i)) - 2 * (∑' i : ℕ, C (2 * i))) +
      (B - 2 * R - (∑' i : ℕ, M (2 * i + 3)) - 2 * (∑' i : ℕ, C (2 * i + 3))) ≤
      -0.02577 * s - 3.112 * s * v + (23 / 63 - 0.3838) * l := by
  have ht := h.tsum_eq
  rw [hm.neg.tsum_sub (hc.mul_left 2), tsum_neg, tsum_mul_left] at ht
  linarith only [ht, re_parity_split M hm, re_parity_split C hc, h₁, h₂, hde, hs, hl,
    mul_nonneg hs hv]

end HarmonicMap
