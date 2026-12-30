module

public import HarmonicMap.SixSphere.SelfEvenSkewMixed
public import HarmonicMap.SixSphere.SelfEvenFourthSpread
public import HarmonicMap.Defs.SelfOdd

/-!
# The mixed cost in the angular-linear estimate

III.3C.3, `main.tex` lines 12543–12580. The input array in the
pairing is the normalized mixed entry. Its squared norm is bounded
by half the full mass, including the last target component.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_skew_input (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2) :
    2 * (∑ i : Fin 6, ∑ j : Fin 6, selfEvenEntry e (V i.castSucc) j.castSucc (Fin.last 6) ^ 2) ≤
      selfOddMass V := by
  unfold selfOddMass
  rw [Fin.sum_univ_castSucc (n := 6), mul_sum]
  exact le_add_of_le_of_nonneg
    (sum_le_sum fun i _ => (self_even_mixed_mass e (hV i.castSucc)).1) (sq_nonneg _)

private theorem even_skew_scalar_cost {q Z N B X v : ℝ}
    (hv : 0 ≤ v) (hn : 0 ≤ N) (hN : 2 * N ≤ B)
    (hx : |X| ≤ 4 / 121 * (q / 2 * Z * N))
    (hz : 2 * q * (16 * (2 * 2 + 7) / 9) / 121 * Z ≤ 430 * v) :
    2 * (16 * (2 * 2 + 7) / 9) * X ≤ 430 * v * B := by
  linarith only [le_abs_self X, hx, mul_le_mul_of_nonneg_right hz hn,
    mul_le_mul_of_nonneg_left hN hv]


/-- The skew pairing costs at most `430 v` per squared input norm. -/
theorem self_even_skew_cost (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hm : ∀ r, ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    (δ : Fin 6 → ℝ) {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0) (a q : ℝ)
    (hd : ∀ i : Fin 6, c i.castSucc + c (Fin.last 6) = a - q * δ i)
    (hq : 0 ≤ q) (hq' : q ≤ 49.48) {v : ℝ} (hv : 0 ≤ v)
    (hs : ∑ i, δ i = 0) (hs' : ∑ i, δ i ^ 2 = 7 * v) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) c
    let L := selfRESkew e (selfREArray δ) V
    2 * (16 * (2 * 2 + 7) / 9) * (∑ r, ⟪L r,
      (sphericalHarmonic 6 2).starProjection (Q (V r))⟫) ≤ 430 * v * selfOddMass V := by
  intro Q L
  exact even_skew_scalar_cost hv
    (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _)
    (even_skew_input e V hV) (self_even_skew_mixed e V hV hm δ hc a q hd hq)
    ((self_even_fourth_spread hv hs hs').2.2 q hq hq')

end HarmonicMap
