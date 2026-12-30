module

public import HarmonicMap.SixSphere.SelfWHMasses
import Mathlib.Tactic.Linarith

/-!
# Strong charges on the higher modes

III.4E.2 of `main.tex`. Raising and lowering use orthogonal
subspaces of the strong field. For degrees four and above this
allows the uniform charge in III.5B.
-/

public section

namespace HarmonicMap

/-- Group the two sides of (AW3) according to their receiving strong degree. -/
theorem self_wh_high_strong {A L M : ℕ → ℝ} (ha : Summable A) (hl : Summable L)
    (hm : Summable M) (hA : ∀ i, 0 ≤ A i) (hL : ∀ i, 0 ≤ L i)
    (h : ∀ i, A (i + 2) + L i ≤ M (i + 2)) :
    12.1 * L 2 + 11.6 * L 3 + (∑' i, (9 * A (i + 4) + 9 * L (i + 4))) ≤
      12.1 * (∑' i, M (i + 4)) := by
  have h₄ := (summable_nat_add_iff 4).mpr ha
  have h₄' := (summable_nat_add_iff 4).mpr hl
  have h₂ := (summable_nat_add_iff 2).mpr hl
  have h₃ := (summable_nat_add_iff 3).mpr hl
  have hp : (∑' i, A (i + 4)) + (∑' i, L (i + 2)) ≤ ∑' i, M (i + 4) := by
    rw [← h₄.tsum_add h₂]
    exact (h₄.add h₂).tsum_le_tsum (fun i => h (i + 2)) ((summable_nat_add_iff 4).mpr hm)
  have hs : (∑' i, L (i + 2)) = L 2 + (L 3 + ∑' i, L (i + 4)) := by
    rw [h₂.tsum_eq_zero_add]
    exact congrArg (L 2 + ·) h₃.tsum_eq_zero_add
  rw [hs] at hp
  rw [(h₄.mul_left 9).tsum_add (h₄'.mul_left 9), tsum_mul_left, tsum_mul_left]
  have na : 0 ≤ ∑' i, A (i + 4) := tsum_nonneg fun i => hA (i + 4)
  have nl : 0 ≤ ∑' i, L (i + 4) := tsum_nonneg fun i => hL (i + 4)
  linarith only [hp, hL 3, na, nl]

end HarmonicMap
