module

public import HarmonicMap.Defs.SixSphereComparison

/-!
# II.7: contradiction in the seven-column test

`main.tex` lines 2553–2619. A statement about eight real numbers `x_1, …, x_7, z`.
-/

@[expose] public section

namespace HarmonicMap

/-- **Chapter II.7.** The inequalities (E.25a) and (E.25b) are impossible for `∑ x_i = 7`,
`.16 < x_i < 1.84`, `d < .1176` and `0 < z < .16`. -/
theorem lastSums_exclusion {x : Fin 7 → ℝ} {z : ℝ} (hsum : ∑ i, x i = 7)
    (hx : ∀ i, 0.16 < x i) (hx' : ∀ i, x i < 1.84) (hd : spread x < 0.1176)
    (hz : 0 < z) (hz' : z < 0.16)
    (hI : 0.08 ≤ spread x → lastSumI x z ≤ 0) (hII : spread x < 0.08 → lastSumII x z ≤ 0) :
    False := by
  sorry

end HarmonicMap
