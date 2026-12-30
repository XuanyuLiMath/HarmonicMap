module

public import HarmonicMap.SixSphere.SelfCylCharges
public import HarmonicMap.SixSphere.SelfCylHighRate
public import HarmonicMap.SixSphere.SelfCylStartRate
public import HarmonicMap.SixSphere.SelfCylReindex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The weak odd round allocation

III.2A.1 and III.4E.3 of `main.tex`. Separate the zonal
term before charging angular degrees one and above. The coefficient
of degree one increases after the cubic row.
-/

public section

namespace HarmonicMap

/-- The nonzonal odd allocation after the angular mean is removed in III.4A.5. -/
theorem self_cyl_odd_charge
    {x : ℕ → ℕ → ℝ} {q N : ℕ → ℝ} {X : ℕ → ℝ} {Q : ℝ}
    (hm : ∀ i, HasSum (fun j => x j i) (X i)) (hq : HasSum q Q)
    (hL : Summable (fun j => sphericalEigenvalue 6 j * x j 2))
    (hx : ∀ j i, 0 ≤ x j i) (hn : ∀ j, 0 ≤ q j)
    (hrow : ∀ j, N j = x j 0 + x j 1 + x j 2 + x j 3 + q j)
    (hz : ∀ j i, j < i → x j i = 0) (hl : ∀ j, j < 4 → q j = 0)
    (heven : ∀ j, (∀ i, x (2 * j) i = 0) ∧ q (2 * j) = 0)
    (hfirst : x 1 1 = 0)
    (hsum : Summable (fun j => (2.33 * sphericalEigenvalue 6 (2 * j + 7) - 47.78) *
      (N (2 * j + 7) - x (2 * j + 7) 0)))
    {t s G : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hst : s ≤ 0.60 * t)
    (hG : G ≤ ∑' j, (2 / 3 * sphericalEigenvalue 6 j - 6) * x j 2) :
    12 * t * X 1 + 5.25 * s * (X 1 - x 3 1) + s * G + 14 * s * X 3 + 34 * s * Q ≤
      12 * t * (x 3 1 + x 3 3) + 10 * s * x 3 2 +
      0.671 * t * (34 * (N 5 - x 5 0) +
        ∑' j, (2.33 * sphericalEigenvalue 6 (2 * j + 7) - 47.78) *
          (N (2 * j + 7) - x (2 * j + 7) 0)) := by
  let C := fun j => (12 * t + 5.25 * s) * x j 1 +
    s * (2 / 3 * sphericalEigenvalue 6 j - 6) * x j 2 + 14 * s * x j 3 + 34 * s * q j
  have h := self_cyl_charges (hm 0) (hm 1) (hm 2) (hm 3) hq hL 0
    (12 * t + 5.25 * s) (14 * s) (b := 2 / 3) (d := 6) hs hG
  simp only [zero_mul, zero_add] at h
  have hc : Summable C := h.1
  have he (j : ℕ) : C (2 * j) = 0 := by simp [C, (heven j).1, (heven j).2]
  have hc₁ : C 1 = 0 := by
    simp [C, hfirst, hz 1 2 (by decide), hz 1 3 (by decide), hl 1 (by decide)]
  have hh (j : ℕ) (M : ℝ) (hL' : 50 ≤ sphericalEigenvalue 6 j) (hM : 34 ≤ M)
      (hl' : 2 / 3 * sphericalEigenvalue 6 j - 6 ≤ M) :
      C j ≤ 0.671 * t * (M * (N j - x j 0)) := by
    have hr : N j - x j 0 = x j 1 + x j 2 + x j 3 + q j := by rw [hrow]; ring
    rw [hr, ← mul_assoc]
    exact self_cyl_high_odd ht hs hst hL' hM hl' (hx _ _) (hx _ _) (hx _ _) (hn _)
  have hc₅ := hh 5 34 (by norm_num [sphericalEigenvalue]) le_rfl
    (by norm_num [sphericalEigenvalue])
  have hb (j : ℕ) : C (2 * j + 7) ≤
      0.671 * t * ((2.33 * sphericalEigenvalue 6 (2 * j + 7) - 47.78) *
        (N (2 * j + 7) - x (2 * j + 7) 0)) := by
    have hu := self_cyl_lambda_odd j
    obtain ⟨hM, hM'⟩ := self_cyl_high_coeff hu
    exact hh _ _ (le_trans (by norm_num) hu) hM hM'
  have ht' := self_cyl_reindex_odd hc (hsum.mul_left (0.671 * t)) he hc₁ hb
  rw [tsum_mul_left] at ht'
  have hc₃ : C 3 ≤ 12 * t * (x 3 1 + x 3 3) + 10 * s * x 3 2 + 5.25 * s * x 3 1 := by
    simpa only [C, hl 3 (by decide), mul_zero, add_zero] using
      self_cyl_start_odd (x₁ := x 3 1) (x₂ := x 3 2) ht hst (hx 3 3)
  have htot := h.2.trans ht'
  linarith only [htot, hc₃, hc₅]

end HarmonicMap
