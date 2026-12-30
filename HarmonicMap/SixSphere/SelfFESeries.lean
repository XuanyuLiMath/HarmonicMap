module

public import HarmonicMap.SixSphere.SelfFEFinite
public import HarmonicMap.SixSphere.SelfFETail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The even angular average after the two projections

III.5C.2 of `main.tex`. Use summability only at the chosen value of d.
The omitted terms all have nonnegative coefficients.
-/

public section

namespace HarmonicMap

/-- The whole series in (5C.2) yields the polygonal lower bound of (FE2). -/
theorem self_fe_series {d : ℝ} (hd : 0.01 ≤ d) (b v : ℝ) (f : ℕ → ℝ) (hf : f 2 = 0)
    {S : ℝ} (hs : HasSum (fun i => selfFERow d f (2 * i + 4)) S) :
    let β := Real.sqrt 3 / 4 * selfZonalC 2 * selfZonalC 3
    let γ := selfZonalC 4 * selfZonalC 5
    (selfFEValue d + 0.011) * b ^ 2 + 0.65 * v ^ 2 + (-0.26 + 45.53 / 7 - 7.1) * b * v ≤
      0.65 * (v - 0.2 * b) ^ 2 + (45.53 / 7 - 7.1) * b * (v - 0.2 * b) +
      (2.40 - 36 / 44) * b ^ 2 - 2 * (1313357 / 27500 * β) * b * f 4 +
      1.25 * f 4 ^ 2 + 1.14 * (40 / 11 * f 4 - 3 * β * b - 22 / 3 * γ * f 6) ^ 2 + S := by
  intro β γ
  obtain ⟨ht, he⟩ := self_fe_split f hs.summable
  rw [← hs.tsum_eq, he]
  exact (self_fe_finite hd b v f hf).trans
    (add_le_add le_rfl (add_le_add le_rfl (self_fe_tail hd f ht)))

end HarmonicMap
