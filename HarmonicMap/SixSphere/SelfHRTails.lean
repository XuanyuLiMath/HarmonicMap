module

public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-!
# Collecting the three spherical energy tails

III.5B.2–4 of `main.tex`. The two reflection signs are interchanged
in odd angular degrees. Add both signs before using the common
coefficient σ from (HT3) and (HT4).
-/

public section

namespace HarmonicMap

/-- The three reserves cover both radial parities at every angular degree from four on. -/
theorem self_hr_tails {A C X Y : ℕ → ℝ} {a t σ : ℝ}
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i)
    (ha : ∀ i, 0 ≤ A (i + 4)) (hc : ∀ i, 0 ≤ C (i + 4))
    (hm : ∀ i, X i + Y i = A (i + 4) + C (i + 4))
    (sa : Summable (fun i => A (i + 4)))
    (se : Summable (fun i => C (2 * i + 4)))
    (so : Summable (fun i => C (2 * i + 5)))
    (hb : σ ≤ a) (ht : σ ≤ 0.60 * t) :
    Summable X ∧ Summable Y ∧
      σ * ((∑' i, X i) + ∑' i, Y i) ≤ a * (∑' i, A (i + 4)) +
        a * (∑' i, C (2 * i + 4)) + 0.60 * t * (∑' i, C (2 * i + 5)) := by
  let Z := fun i => C (i + 4)
  have sc : Summable Z := Summable.even_add_odd (f := Z) se so
  have sp : Summable (fun i => X i + Y i) := (sa.add sc).congr fun i => (hm i).symm
  have sx : Summable X := Summable.of_nonneg_of_le hx
    (fun i => le_add_of_nonneg_right (hy i)) sp
  have sy : Summable Y := Summable.of_nonneg_of_le hy
    (fun i => le_add_of_nonneg_left (hx i)) sp
  refine ⟨sx, sy, ?_⟩
  have he : (∑' i, X i) + (∑' i, Y i) =
      (∑' i, A (i + 4)) + ((∑' i, C (2 * i + 4)) + ∑' i, C (2 * i + 5)) := by
    rw [← sx.tsum_add sy, tsum_congr hm]
    change (∑' i, (A (i + 4) + Z i)) = _
    rw [sa.tsum_add sc]
    exact congrArg ((∑' i, A (i + 4)) + ·) (tsum_even_add_odd (f := Z) se so).symm
  rw [he]
  have he' : 0 ≤ ∑' i, C (2 * i + 4) := tsum_nonneg fun i => hc (2 * i)
  have ho' : 0 ≤ ∑' i, C (2 * i + 5) := tsum_nonneg fun i => hc (2 * i + 1)
  have ha' : 0 ≤ ∑' i, A (i + 4) := tsum_nonneg ha
  linarith only [mul_le_mul_of_nonneg_right hb ha',
    mul_le_mul_of_nonneg_right hb he', mul_le_mul_of_nonneg_right ht ho']

end HarmonicMap
