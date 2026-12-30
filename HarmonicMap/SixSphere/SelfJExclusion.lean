module

public import HarmonicMap.SixSphere.SelfJPairWeight
public import HarmonicMap.SixSphere.SelfJPairTable
public import HarmonicMap.SixSphere.SelfJMinimum
public import HarmonicMap.SixSphere.SpreadBasic

/-!
# From the two comparisons to (G6) and (G7)

III.1.12, `main.tex` lines 7470–7542. The two eliminations use
the same seven singular axes. The second comparison uses the
strict improvement of the spread from the first.
-/

public section

namespace HarmonicMap

/-- Nonnegativity also holds under the zero-spread convention. -/
theorem self_pair_ratio_nonneg {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ pairRatio x := by
  classical
  rw [pairRatio]
  split
  · exact zero_le_one
  unfold pairAverage
  have hd := spread_nonneg x
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (sq_nonneg _) (by positivity))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hx _)) (hx _)) (sq_nonneg _))

/-- Both lower bounds on the pair ratio needed in the two comparisons. -/
theorem self_j_pair_ratio {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 7)
    (hanti : Antitone x) (hX : x 0 ≤ 2) (hd : 0.265 ≤ spread x) (hd' : spread x ≤ 0.312) :
    0.14 < pairRatio x ∧ (0.30 ≤ spread x → 0.17 < pairRatio x) := by
  obtain ⟨h1, h2⟩ := self_j_pair_weight hx hs hanti hX
  exact self_j_pair_table (hx _) hd hd' h1 h2

/-- (J1) implies the strict improvement (G6). -/
theorem self_g6_of_j_one {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 7)
    (hanti : Antitone x) (hX : x 0 ≤ 2) (hd : spread x ≤ 0.335)
    {z : ℝ} (hz : 0 < z) (hz' : z ≤ 0.50)
    (hj : 1.38 / (1 - 0.2407 * z) - 1.6844 - 0.00689 * z +
      (0.0986 + 0.308 * spreadGain x + 0.070 * pairRatio x) * spread x / z -
      0.0348 * spread x ≤ 0.0015) : spread x < 0.30 := by
  refine self_j_one_minimum (spread_nonneg x) hd hz hz' (self_pair_ratio_nonneg hx) ?_ hj
  exact fun h h' => (self_j_pair_ratio hx hs hanti hX (le_trans (by norm_num) h) h').2 h

/-- (J2) and the first spread improvement imply (G7). -/
theorem self_g7_of_j_two {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 7)
    (hanti : Antitone x) (hX : x 0 ≤ 2) (hd : spread x ≤ 0.30)
    {z : ℝ} (hz : 0 < z) (hz' : z ≤ 0.50)
    (hj : 2.04 / (1 - 0.2407 * z) - 2.1556 - 0.01053 * z +
      (-0.2823 + 0.308 * spreadGain x + 0.0819 * pairRatio x) * spread x / z -
      0.0416 * spread x ≤ 0.0051 + (1.5 / 8) * max (z - 0.44) 0) : z < 0.44 := by
  refine self_j_two_minimum (spread_nonneg x) hd hz hz' (self_pair_ratio_nonneg hx) ?_ hj
  exact fun h => (self_j_pair_ratio hx hs hanti hX h (hd.trans (by norm_num))).1

end HarmonicMap
