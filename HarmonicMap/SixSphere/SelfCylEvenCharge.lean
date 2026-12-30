module

public import HarmonicMap.SixSphere.SelfCylCharges
public import HarmonicMap.SixSphere.SelfCylHighRate
public import HarmonicMap.SixSphere.SelfCylStartRate
public import HarmonicMap.SixSphere.SelfCylReindex
import Mathlib.Tactic.Linarith

/-!
# The weak even round allocation

III.2A.1 and III.4E.3 of `main.tex`. Use the degrees zero and
two separately. The angular mean above them and the angular first
mode above two retain the amounts needed in III.4F.4 and III.4G.1.
-/

public section

namespace HarmonicMap

/-- The even contribution to (RE11) for the final target coordinate. -/
theorem self_cyl_even_charge
    {x : ℕ → ℕ → ℝ} {q N : ℕ → ℝ} {X : ℕ → ℝ} {Q : ℝ}
    (hm : ∀ i, HasSum (fun j => x j i) (X i)) (hq : HasSum q Q)
    (hL : Summable (fun j => sphericalEigenvalue 6 j * x j 2))
    (hx : ∀ j i, 0 ≤ x j i) (hn : ∀ j, 0 ≤ q j)
    (hrow : ∀ j, N j = x j 0 + x j 1 + x j 2 + x j 3 + q j)
    (hz : ∀ j i, j < i → x j i = 0) (hl : ∀ j, j < 4 → q j = 0)
    (hodd : ∀ j, (∀ i, x (2 * j + 1) i = 0) ∧ q (2 * j + 1) = 0)
    (hsum : Summable (fun j => sphericalEigenvalue 6 (2 * j + 4) * N (2 * j + 4)))
    {a t s G : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hsa : s ≤ 0.60 * a) (hst : s ≤ 0.60 * t)
    (hG : G ≤ ∑' j, (sphericalEigenvalue 6 j - 11.26) * x j 2) :
    36 * s * (X 0 - x 0 0 - x 2 0) +
      8.88 * a * X 1 + 32.35 * s * (X 1 - x 2 1) + s * G + 36 * s * X 3 + 34 * s * Q ≤
      8.88 * a * x 2 1 + 1.644 * t * x 2 2 +
      a * (∑' j, sphericalEigenvalue 6 (2 * j + 4) * N (2 * j + 4)) := by
  let C := fun j => 36 * s * x j 0 + (8.88 * a + 32.35 * s) * x j 1 +
    s * (sphericalEigenvalue 6 j - 11.26) * x j 2 + 36 * s * x j 3 + 34 * s * q j
  have h := self_cyl_charges (hm 0) (hm 1) (hm 2) (hm 3) hq hL (36 * s)
    (8.88 * a + 32.35 * s) (36 * s) (b := 1) (d := 11.26) (G := G) hs (by
      simpa only [one_mul] using hG)
  simp only [one_mul] at h
  have hc : Summable C := h.1
  have he (j : ℕ) : C (2 * j + 1) = 0 := by simp [C, (hodd j).1, (hodd j).2]
  have hb (j : ℕ) : C (2 * j + 4) ≤
      a * (sphericalEigenvalue 6 (2 * j + 4) * N (2 * j + 4)) := by
    rw [hrow, ← mul_assoc]
    exact self_cyl_high_even ha hs hsa (self_cyl_lambda_even j)
      (hx _ _) (hx _ _) (hx _ _) (hx _ _) (hn _)
  have ht' := self_cyl_reindex_even hc (hsum.mul_left a) he hb
  rw [tsum_mul_left] at ht'
  have hc₀ : C 0 = 36 * s * x 0 0 := by
    simp [C, hz 0 1 (by decide), hz 0 2 (by decide), hz 0 3 (by decide), hl 0 (by decide)]
  have hc₂ : C 2 ≤ 36 * s * x 2 0 + 32.35 * s * x 2 1 + 8.88 * a * x 2 1 +
      1.644 * t * x 2 2 := by
    simpa only [C, hz 2 3 (by decide), hl 2 (by decide), mul_zero, add_zero] using
      self_cyl_start_even (x₀ := x 2 0) (x₁ := x 2 1) (a := a) ht hst (hx 2 2)
  have htot := h.2.trans ht'
  linarith only [htot, hc₀, hc₂]

end HarmonicMap
