module

public import HarmonicMap.SixSphere.CubicCoupling
public import HarmonicMap.SixSphere.SpreadBasic
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The cubic estimates of III.1.4

In the square completion of Part II we can choose the same shift on every row.
Pairing the two orders of each edge gives a quadratic in this shift. Minimizing
it gives the rational coefficient of (TC). Scaling both the shift and the
multiplier then gives the squared estimate by the discriminant criterion.
-/

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

/-- The two sums of squares needed to pair the ordered edges. -/
private theorem third_edge_sums (h7 : ∑ i, x i = 7) :
    (∑ i, x i ^ 2) = 7 + 7 * spread x ∧
    (∑ i, ∑ j, (x i ^ 2 + x j ^ 2)) = 14 * ∑ i, x i ^ 2 ∧
    (∑ i, ∑ j, (x i - x j) ^ 2) = 98 * spread x := by
  have hs : ∑ i, x i ^ 2 = 7 + 7 * spread x := by
    rw [spread]
    simp_rw [sub_sq, one_pow, mul_one]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h7,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hss : ∑ i, ∑ j, (x i ^ 2 + x j ^ 2) = 14 * ∑ i, x i ^ 2 := by
    simp_rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    push_cast
    ring
  refine ⟨hs, hss, ?_⟩
  simp_rw [show ∀ a b : ℝ, (a - b) ^ 2 = (a ^ 2 + b ^ 2) - 2 * (a * b) from
    fun a b => by ring]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hss, hs, ← Finset.sum_mul, h7]
  ring

/-- Cost for the constant multiplier one, with an arbitrary common shift. -/
private theorem third_row_cost (hx : ∀ i, 0 ≤ x i) (h7 : ∑ i, x i = 7) (l : ℝ) :
    let d := spread x
    let H := pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
    rowCost x (fun _ _ => 1) l =
      49 * d * (1 - 3 * H - 2 * l * (1 - 2 * H)) +
        7 / 3 * (9 + 23 * d - 28 * d * H) * l ^ 2 := by
  obtain ⟨hs, hss, hdiff⟩ := third_edge_sums h7
  let f : ℝ → ℝ → ℝ := fun a b => a * b / ((a + 2 * b) * (b + 2 * a))
  have hf := sum_sum_eq_pairAverage (x := x) f (fun a b => by dsimp [f]; ring)
  let g := fun i j => x i * ((x i - x j) * 1 - l * x i) ^ 2 / (x i + 2 * x j)
  have h : 2 * (∑ i, ∑ j, g i j) =
      ∑ i, ∑ j, ((1 - 2 * l + 2 / 3 * l ^ 2) * (x i - x j) ^ 2
        - (3 - 4 * l + 4 / 3 * l ^ 2) * ((x i - x j) ^ 2 * f (x i) (x j))
        + l ^ 2 / 3 * (x i ^ 2 + x j ^ 2)) := by
    rw [two_mul]
    nth_rewrite 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g, f]
    rw [rowCost_pair (hx i) (hx j) l]
    ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  simp only [Finset.sum_add_distrib] at hss
  rw [hdiff, hf, hss, hs] at h
  dsimp only [rowCost]
  rw [hs]
  dsimp only [g, f] at h
  linear_combination (1 / 2) * h

/-- The denominator stays positive by the cost at shift zero. This proof uses
only `d (1 - 3 H) ≥ 0`, so the constant spectrum needs no separate case. -/
private theorem third_shift {d A H : ℝ} (hd : 0 ≤ d) (hA : A * (9 + 23 * d) = 21 * d)
    (h0 : 0 ≤ 49 * d * (1 - 3 * H)) :
    let W := 1 - 3 * H - A * (1 - 2 * H) ^ 2 / (1 - 4 * A * H / 3)
    W ≤ 1 - A - (3 - 2 * A) ^ 2 / 3 * H ∧
      ∃ l : ℝ, 49 * d * (1 - 3 * H - 2 * l * (1 - 2 * H)) +
        7 / 3 * (9 + 23 * d - 28 * d * H) * l ^ 2 = 49 * d * W := by
  have hd' : 0 < 9 + 23 * d := by positivity
  have ha : 0 ≤ A := nonneg_of_mul_nonneg_left (by rw [hA]; positivity) hd'
  have hq : (1 - 4 * A * H / 3) * (9 + 23 * d) = 9 + 23 * d - 28 * d * H := by
    linear_combination -(4 / 3) * H * hA
  have hpos : 0 < 1 - 4 * A * H / 3 := by
    apply pos_of_mul_pos_left _ hd'.le
    rw [hq]
    linarith only [h0, hd]
  dsimp only
  constructor
  · rw [sub_le_comm, le_div_iff₀ hpos]
    linear_combination mul_nonneg ha (sq_nonneg ((2 - 4 * A / 3) * H))
  · let l := A * (1 - 2 * H) / (1 - 4 * A * H / 3)
    have hl : (9 + 23 * d - 28 * d * H) * l = 21 * d * (1 - 2 * H) := by
      rw [← hq, mul_comm (1 - 4 * A * H / 3), mul_assoc]
      dsimp only [l]
      rw [mul_div_cancel₀ _ hpos.ne', ← hA]
      ring
    refine ⟨l, ?_⟩
    rw [show A * (1 - 2 * H) ^ 2 / (1 - 4 * A * H / 3) = l * (1 - 2 * H) from by
      dsimp only [l]; ring]
    linear_combination (7 / 3) * l * hl

/-- Simultaneously scaling the multiplier and the shift scales the cost quadratically. -/
private theorem third_row_scale (x : Fin 7 → ℝ) (r l : ℝ) :
    rowCost x (fun _ _ => r) (r * l) = r ^ 2 * rowCost x (fun _ _ => 1) l := by
  have he : ∀ a b : ℝ, a * ((a - b) * r - r * l * a) ^ 2 / (a + 2 * b) =
      r ^ 2 * (a * ((a - b) * 1 - l * a) ^ 2 / (a + 2 * b)) := by
    intro a b
    ring
  unfold rowCost
  simp_rw [he, ← Finset.mul_sum]
  ring

/-- The optimal common shift realizes `49 d W₀` including when a pair of axes vanishes. -/
private theorem third_optimal_cost (hx : ∀ i, 0 ≤ x i) (h7 : ∑ i, x i = 7) :
    let A := spreadGain x
    let H := pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
    let W := 1 - 3 * H - A * (1 - 2 * H) ^ 2 / (1 - 4 * A * H / 3)
    0 ≤ H ∧ W ≤ 1 - A - (3 - 2 * A) ^ 2 / 3 * H ∧
      ∃ l, rowCost x (fun _ _ => 1) l = 49 * spread x * W := by
  intro A H W
  have hd := spread_nonneg x
  have hH : 0 ≤ H := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hi := hx i
    have hj := hx j
    positivity
  have hA : A * (9 + 23 * spread x) = 21 * spread x :=
    div_mul_cancel₀ _ (by positivity)
  have h0 : 0 ≤ rowCost x (fun _ _ => 1) 0 := by
    unfold rowCost
    refine add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    have hi := hx i
    have hj := hx j
    positivity
  rw [third_row_cost hx h7] at h0
  obtain ⟨hW, l, hl⟩ := third_shift (H := H) hd hA (by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero, sub_zero, H] using h0)
  exact ⟨hH, hW, l, (third_row_cost hx h7 l).trans hl⟩

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}

/-- Square completion with a free scalar multiplier, divided by the excess energy. -/
private theorem third_scaled_completion (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (r l : ℝ) :
    let D := sixHarmonics u x
    let P := 9 * weightedPair u 1 / (linkEnergy u - 6)
    let C := 11.7 * (6 / 13 * D.q 3 - D.M 3)
    0 ≤ (0.396 / 63 * firstHarmonicMass u * rowCost x (fun _ _ => 1) l /
        (linkEnergy u - 6)) * (r * r) + (-(0.44 * P)) * r + C := by
  have h := cubic_square_completion hu hF hs (fun _ _ => r) (r * l)
  have hsum : ∑ i, ∑ j, (x i - x j) * r * cubicEntry u e i j = r * weightedPair u 1 := by
    rw [weightedPair_one hu hF hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [third_row_scale, hsum] at h
  have ht' := sub_pos.mpr ht
  simp only [sixHarmonics, ite_eq_right (by decide : (3 : ℕ) ≠ 1)]
  linear_combination (1 / (linkEnergy u - 6)) * h

/-- **III.1.4, (TC) and (TC1).** The degree-one pairing here is the raw integral
`weightedPair u 1`, before removing degree one from the spectral sequences.
The case `d = 0` uses the zero value of the pair average. -/
theorem self_third_estimates (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    let P := 9 * weightedPair u 1 / (linkEnergy u - 6)
    let C := 11.7 * (6 / 13 * D.q 3 - D.M 3)
    let A := spreadGain x
    let H := pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
    let W := 1 - 3 * H - A * (1 - 2 * H) ^ 2 / (1 - 4 * A * H / 3)
    P ^ 2 ≤ 70 / 11 * D.m * C * W ∧
      W ≤ 1 - A - (3 - 2 * A) ^ 2 / 3 * H ∧
      0.44 * P - 0.308 * (1 - A) * D.m ≤ C := by
  intro D P C A H W
  obtain ⟨hx, -, h7⟩ := frame_weights hF hs
  obtain ⟨hH, hW, l, hl⟩ := third_optimal_cost hx h7
  have hm : D.m = firstHarmonicMass u * spread x / (linkEnergy u - 6) := by
    change spread x / ((linkEnergy u - 6) / firstHarmonicMass u) = _
    rw [div_div_eq_mul_div, mul_comm]
  have hc : 0.396 / 63 * firstHarmonicMass u * rowCost x (fun _ _ => 1) l /
      (linkEnergy u - 6) = 0.308 * D.m * W := by
    rw [hl, hm]
    dsimp only [W, A, H]
    ring
  have h : ∀ r : ℝ, 0 ≤ (0.308 * D.m * W) * (r * r) + (-(0.44 * P)) * r + C := by
    intro r
    rw [← hc]
    exact third_scaled_completion hu hF hs ht r l
  refine ⟨?_, hW, ?_⟩
  · have hdisc := discrim_le_zero h
    rw [discrim] at hdisc
    linarith only [hdisc]
  · have hm0 : 0 ≤ D.m := by
      rw [hm]
      exact div_nonneg (mul_nonneg hs.le (spread_nonneg x)) (sub_pos.mpr ht).le
    have hW' : W ≤ 1 - A := hW.trans (sub_le_self _ (mul_nonneg (by positivity) hH))
    linarith only [h 1, mul_le_mul_of_nonneg_right hW' hm0]

end HarmonicMap
