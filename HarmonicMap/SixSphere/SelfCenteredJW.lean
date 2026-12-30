module

public import HarmonicMap.SixSphere.SelfJW
public import HarmonicMap.SixSphere.SelfCenteredPair
public import HarmonicMap.SixSphere.SelfCenteredFrameSum
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.OddReservePair

/-!
# The odd reserve for the centered trial

III.1.14, `main.tex` lines 8017–8035. Keep the baseline for all
seven axes and use the extra projected squares on the first six.
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The contribution from the centered pair weights, with the .62
lower bound used at the end of III.1.15. -/
theorem self_centered_jw {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hd : spread x ≤ 0.30)
    (T : TestCoeffs) (ha : T.a = 0.58)
    (hX : x 0 ≤ 1.89) (hp : ∀ i, -0.026 ≤ T.p i) (hp' : ∀ i, T.p i ≤ 0.10)
    (h₆ : 0.45 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.20) {τ : ℝ} (hτ : 0 ≤ τ)
    (hp₆ : ∀ i : Fin 6, T.p i.castSucc = -τ * (x i.castSucc - (7 - x (Fin.last 6)) / 6) /
      x i.castSucc) (hp₇ : T.p (Fin.last 6) = 0) :
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    firstHarmonicMass u * (0.055 * (spread x * pairRatio x) +
      (0.015 * 0.62 + 0.32 * τ) * v + 0.80 * T.correction x) ≤
      26.25 * 0.4 * oddReserve u e T + 0.308 * (1 - spreadGain x) * (firstHarmonicMass u * spread x)
        + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1 := by
  intro v
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs
  have hA : spreadGain x ≤ 0.397 := by
    unfold spreadGain
    rw [div_le_iff₀ (by linarith only [spread_nonneg x])]
    linarith only [hd]
  let A := spreadGain x
  let b := fun i => 0.58 + T.p i
  let Q := fun i j => (x i - x j) ^ 2 / 49
  let n := fun i j => (T.p j - T.p i) * (x i + x j) / (x i - x j)
  let R := fun i j => 4 * x i * x j / (x i + x j) ^ 2
  let W := fun i j => (x i - x j) ^ 2 / 49 * R i j
  let L := fun i j => n i j * (1 + ((1 - A) * x i - x j) / (5 * (x i + 2 * x j)))
    + b i * (3 - 2 * A) * (x i + x j) ^ 2 / (5 * (x i + 2 * x j) * (x j + 2 * x i))
  let D := fun i j => 1 + (52.5 * 0.4 / 3.96) / 5 *
      (x j * b j ^ 2 / (x i + 2 * x j) + x i * b i ^ 2 / (x j + 2 * x i))
  let P := fun i j => Q i j * (245 * 0.4 / 12 * R i j * L i j ^ 2 / (4 * D i j))
  have hratio : spread x * pairRatio x = ∑ i, ∑ j ∈ Ioi i, W i j := by
    refine Eq.trans ?_ (self_pair_average_mul x (fun a b => 4 * a * b / (a + b) ^ 2)
      (by intro a b; ring))
    unfold pairRatio
    split
    · rename_i h
      rw [h, zero_mul, zero_mul]
    · rfl
  have hpos (i j) : 0 ≤ P i j := by
    have hi := hx i
    have hj := hx j
    unfold P Q R D
    positivity
  have hmono (i j : Fin 6) (hij : i < j) : T.p i.castSucc ≤ T.p j.castSucc := by
    have hxj := h₆.trans (hF.antitone
      (show j.castSucc ≤ (5 : Fin 7) from Nat.le_of_lt_succ j.isLt))
    have hji := hF.antitone (Fin.castSucc_lt_castSucc_iff.mpr hij).le
    have hj : 0 < x j.castSucc := lt_of_lt_of_le (by norm_num) hxj
    have hi := hj.trans_le hji
    rw [hp₆, hp₆, div_le_div_iff₀ hi hj]
    have hy : 0 ≤ (7 - x (Fin.last 6)) / 6 := by linarith only [hl]
    linarith only [mul_le_mul_of_nonneg_left hji (mul_nonneg hτ hy)]
  have hpay : (0.015 * 0.62 + 0.32 * τ) * v + 0.80 * T.correction x ≤
      ∑ i, ∑ j ∈ Ioi i, P i j := by
    refine (self_centered_frame_sum hx hsum hF.antitone hX h₆ hl hτ hp₆ hp₇).2.trans
      (le_trans ?_ (self_centered_restrict P hpos))
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
    have hij := mem_Ioi.mp hj
    have hji := hF.antitone (Fin.castSucc_lt_castSucc_iff.mpr hij).le
    have h := self_centered_pair (hx _) hji (hp _) (hmono i j hij) (hp' _)
      (spreadGain_nonneg x) hA
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  refine le_trans ?_ (self_jw hu hF hs T (by norm_num : (0 : ℝ) ≤ 0.4))
  apply mul_le_mul_of_nonneg_left _ hs.le
  rw [hratio, ha, add_assoc]
  refine (add_le_add le_rfl hpay).trans ?_
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
  have hji := hF.antitone (mem_Ioi.mp hj).le
  have h : 0.055 * R i j ≤ 0.308 * (3 - 2 * A) ^ 2 / 3 *
      (x i * x j / ((x i + 2 * x j) * (x j + 2 * x i))) :=
    self_centered_baseline (hx j) hji (spreadGain_nonneg x) hA
  rw [mul_add]
  apply add_le_add _ le_rfl
  unfold W
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end HarmonicMap
