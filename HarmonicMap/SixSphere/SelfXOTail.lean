module

public import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.SelfEvenCollect
import Mathlib.Tactic.Ring

/-!
# The even mass above degree two

III.4D.3, (4D.2) of `main.tex`. The first eigenvalue in the remaining
even degrees is 36. The weighted and unweighted Parseval sums therefore
control the mass left after removing the constant and quadratic terms.
-/

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

/-- The energy in the even tail controls 36 times its mass. -/
theorem self_xo_tail {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) :
    let n := degreeMass u
    36 * (∑' i : ℕ, n (2 * i + 4)) ≤
      ∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * n (2 * i + 4) := by
  intro n
  obtain ⟨hm, he, -, -, hn⟩ := degreeMass_sums hu
  have hs := self_even_affine_sum (n := n) hm.summable he.summable 1 36 4
  simp only [one_mul] at hs
  apply sub_nonneg.mp
  rw [← hs]
  exact tsum_nonneg fun i =>
    mul_nonneg (sub_nonneg.mpr (sphericalEigenvalue_six_ge (Nat.le_add_left 4 (2 * i)))) (hn _)

/-- The even tail equals the even mass minus the two lowest even degrees. -/
theorem self_xo_tail_mass {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) :
    let n := degreeMass u
    (∑' i : ℕ, n (2 * i + 4)) = (∑' i : ℕ, n (2 * i)) - n 0 - n 2 := by
  intro n
  have h : (∑' i : ℕ, n (2 * i)) = n 0 + n 2 + ∑' i : ℕ, n (2 * i + 4) :=
    self_even_two_terms (degreeMass_sums hu).1.summable 0
  rw [h]
  ring

end HarmonicMap
