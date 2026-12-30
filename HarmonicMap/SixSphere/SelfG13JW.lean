module

public import HarmonicMap.SixSphere.SelfJW
import HarmonicMap.SixSphere.SelfG13Pair
import HarmonicMap.SixSphere.SelfG13Jensen
import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.SelfG8Moments
import HarmonicMap.SixSphere.OddReservePair
import HarmonicMap.SixSphere.AngularFrame

/-!
# The seventh-axis gain in (J8)

III.1.21, `main.tex` lines 9338–9373. Keep only the six pairs with
the last axis in (JW) and average their three contributions. The
centered variance permits the closed endpoints for both input bounds.
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem thirteen_axes {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl : 0.10 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) ≤ 0.16)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    spreadGain x ≤ 0.303 ∧ ∀ i : Fin 6, 0.553 ≤ x i.castSucc ∧ x i.castSucc ≤ 1.754 := by
  constructor
  · have hb := pow_le_pow_left₀ (by linarith only [hl'] : 0 ≤ 1 - x (Fin.last 6))
      (by linarith only [hl] : 1 - x (Fin.last 6) ≤ 0.90) 2
    rw [spreadGain, div_le_iff₀ (by linarith only [spread_nonneg x])]
    linarith only [hb, hv]
  let y := (7 - x (Fin.last 6)) / 6
  let r := fun i : Fin 6 => x i.castSucc - y
  have hr : ∑ i, r i = 0 := by
    rw [Fin.sum_univ_castSucc] at hs
    simp only [r, y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [hs]
  intro i
  have h := (self_g_eight_moments hr (self_ea_split hs (hl'.trans (by norm_num))).1).2.2 i
  have h' : |r i| < 0.587 := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 0.587), ← sq_lt_sq]
    linarith only [h, hv]
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h'
  unfold r y at h₁ h₂
  constructor <;> linarith only [h₁, h₂, hl, hl']

private theorem thirteen_keep_last (F : Fin 7 → Fin 7 → ℝ) (hF : ∀ i j, 0 ≤ F i j) :
    (∑ i : Fin 6, F i.castSucc (Fin.last 6)) ≤ ∑ i, ∑ j ∈ Ioi i, F i j := by
  rw [Fin.sum_univ_castSucc (n := 6)]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_) (sum_nonneg fun j _ => hF _ j)
  exact single_le_sum (fun j _ => hF i.castSucc j) (mem_Ioi.mpr (Fin.castSucc_lt_last i))

/-- The odd gain of (J8), with only the pairs involving the smallest axis. -/
theorem self_g_thirteen_jw {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u)
    (hl : 0.10 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) ≤ 0.16)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    let ℓ := x (Fin.last 6)
    let y := (7 - ℓ) / 6
    let n := 0.03 * (1 / y + 1 / ℓ)
    firstHarmonicMass u * (((1 - ℓ) ^ 2 / 6) * (4 * y * ℓ / (y + ℓ) ^ 2) *
        (0.090 + 0.419 * n + 1.72 * n ^ 2)) ≤
      26.25 * 0.425 * oddReserve u e (sevenTest 0.030 x) +
        0.308 * (1 - spreadGain x) * (firstHarmonicMass u * spread x)
        + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1 := by
  intro ℓ y n
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs
  obtain ⟨hA, haxes⟩ := thirteen_axes hsum hl hl' hv
  have hℓ : 0 < ℓ := lt_of_lt_of_le (by norm_num) hl
  have hsum' : ∑ i : Fin 6, x i.castSucc = 7 - ℓ := by
    rw [Fin.sum_univ_castSucc] at hsum
    exact eq_sub_of_add_eq hsum
  let T := sevenTest 0.030 x
  let A := spreadGain x
  let b := fun i => T.a + T.p i
  let m := fun i j => (T.p j - T.p i) * (x i + x j) / (x i - x j)
  let L := fun i j => m i j * (1 + ((1 - A) * x i - x j) / (5 * (x i + 2 * x j)))
      + b i * (3 - 2 * A) * (x i + x j) ^ 2 / (5 * (x i + 2 * x j) * (x j + 2 * x i))
  let D := fun i j => 1 + (52.5 * 0.425 / 3.96) / 5 *
      (x j * b j ^ 2 / (x i + 2 * x j) + x i * b i ^ 2 / (x j + 2 * x i))
  let R := fun i j => 4 * x i * x j / (x i + x j) ^ 2
  let F := fun i j => (x i - x j) ^ 2 / 49 *
    (0.308 * (3 - 2 * A) ^ 2 / 3 * (x i * x j / ((x i + 2 * x j) * (x j + 2 * x i))) +
      (245 * 0.425 / 12) * R i j * L i j ^ 2 / (4 * D i j))
  have hpos (i j) : 0 ≤ F i j := by
    have hi := hx i
    have hj := hx j
    unfold F D R
    positivity
  refine le_trans ?_ (self_jw hu hF hs T (by norm_num : (0 : ℝ) ≤ 0.425))
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  refine le_trans (self_g_thirteen_jensen (x := fun i : Fin 6 => x i.castSucc)
    hℓ (hl'.trans (by norm_num)) (fun i => hF.antitone (Fin.le_last _)) hsum') ?_
  refine le_trans (sum_le_sum fun i _ => ?_) (thirteen_keep_last F hpos)
  obtain ⟨hi, hi'⟩ := haxes i
  have hxi : 0 < x i.castSucc := lt_of_lt_of_le (by norm_num) hi
  have hr : ℓ ≤ 0.29 * x i.castSucc := by unfold ℓ; linarith only [hl', hi]
  have hb : 0.587 ≤ b i.castSucc ∧ b i.castSucc ≤ 0.625 := by
    simp only [b, T, sevenTest]
    constructor <;> linarith only [one_div_le_one_div_of_le hxi hi',
      one_div_le_one_div_of_le (by norm_num) hi]
  have hc : 0 ≤ b (Fin.last 6) ∧ b (Fin.last 6) ≤ 0.87 := by
    simp only [b, T, sevenTest]
    constructor <;> linarith only [one_div_le_one_div_of_le hℓ hl',
      one_div_le_one_div_of_le (by norm_num) hl]
  have hm : m i.castSucc (Fin.last 6) = 0.03 * (1 / x i.castSucc + 1 / ℓ) := by
    change (0.030 * (1 / ℓ - 1) - 0.030 * (1 / x i.castSucc - 1)) *
      (x i.castSucc + ℓ) / (x i.castSucc - ℓ) = _
    have hsep : 0 < x i.castSucc - ℓ := by linarith only [hr, hxi]
    field_simp
    ring
  have hm0 : 0 ≤ m i.castSucc (Fin.last 6) := by rw [hm]; positivity
  dsimp only
  rw [mul_assoc, ← hm]
  exact mul_le_mul_of_nonneg_left
    (self_g_thirteen_pair hxi hℓ hr hb.1 hb.2 hc.1 hc.2 hA hm0)
    (div_nonneg (sq_nonneg _) (by norm_num))

end HarmonicMap
