module

public import HarmonicMap.SixSphere.SelfEvenCollect
public import HarmonicMap.Defs.Harmonics
import HarmonicMap.SixSphere.SelfG12Parity
import HarmonicMap.SixSphere.ReductionRows
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Replacing the high odd weights by the first one

III.6A.1 and III.6B of `main.tex`. Only degrees one, three and five
need separate radial factors. The remaining shifted norm follows by
subtraction from the first angular mass in (RE12).
-/

public section

namespace HarmonicMap

/-- The exact excess over the first three terms receives the rate 50.4 in (FL3). -/
theorem self_hr_floor {m : ℕ → ℝ} {N : ℝ} (hm : ∀ j, 0 ≤ m j)
    (hz : ∀ j, m (2 * j) = 0) (hs : HasSum m N)
    (h₇ : Summable (fun i => sphericalEigenvalue 6 (2 * i + 7) * m (2 * i + 7))) :
    18.8 * m 5 + 50.4 * (N - m 1 - m 3 - m 5) ≤
      18.8 * m 5 + 0.60 * (∑' i, sphericalEigenvalue 6 (2 * i + 7) * m (2 * i + 7)) := by
  have h (k : ℕ) : Summable (fun i => m (2 * i + k)) :=
    hs.summable.comp_injective (i := fun i => 2 * i + k) fun _ _ he => by simpa using he
  have he := tsum_even_add_odd (f := m) (h 0) (h 1)
  simp only [hz, tsum_zero, zero_add, hs.tsum_eq] at he
  rw [self_g_twelve_odd_step hs.summable 1, self_even_two_terms hs.summable 3] at he
  have h' : 84 * (∑' i, m (2 * i + 7)) ≤
      ∑' i, sphericalEigenvalue 6 (2 * i + 7) * m (2 * i + 7) := by
    rw [← tsum_mul_left]
    refine ((h 7).mul_left 84).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_right ?_ (hm _)) h₇
    exact le_trans (by norm_num [sphericalEigenvalue]) (eig6_mono (i := 7) (by omega))
  linarith only [he, h']

end HarmonicMap
