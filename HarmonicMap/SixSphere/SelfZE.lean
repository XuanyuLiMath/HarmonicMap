module

public import HarmonicMap.SixSphere.SelfJW
public import HarmonicMap.SixSphere.SelfZEPair
public import HarmonicMap.SixSphere.SelfZEMoments
import HarmonicMap.SixSphere.OddReservePair
import HarmonicMap.SixSphere.AngularFrame

/-!
# Summing the odd wedge gain for positive diagonal variations

III.1.13, `main.tex` lines 7813–7844. The division by the spread is avoided.
The first and second moments of the pair correction use the same axes.
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- (JW) and (ZE) with the parameters of (J3), before division by t. -/
theorem self_ze {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hd : spread x ≤ 0.30)
    (T : TestCoeffs) (ha : T.a = 0.58) (hp : ∀ i, 0 ≤ T.p i) (hp' : ∀ i, T.p i ≤ 0.22)
    (hmono : ∀ i j, x j ≤ x i → T.p i ≤ T.p j) :
    let S := ∑ i, x i * T.p i
    let P := ∑ i, x i * T.p i * (1 - x i) / (1 + x i)
    firstHarmonicMass u * (0.073 * (spread x * pairRatio x) + 0.309 * (4 / 7 * P)
        + 1.329 * (4 / 7 * (T.correction x - S ^ 2 / 7))) ≤
      26.25 * 0.4 * oddReserve u e T + 0.308 * (1 - spreadGain x) * (firstHarmonicMass u * spread x)
        + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1 := by
  intro S P
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs
  have hA : spreadGain x ≤ 0.397 := by
    unfold spreadGain
    rw [div_le_iff₀ (by linarith only [spread_nonneg x])]
    linarith only [hd]
  have he : ∀ i j, x i = x j → T.p i = T.p j :=
    fun i j h => le_antisymm (hmono i j h.ge) (hmono j i h.le)
  let n := fun i j => (T.p j - T.p i) * (x i + x j) / (x i - x j)
  let R := fun i j => 4 * x i * x j / (x i + x j) ^ 2
  let W := fun i j => (x i - x j) ^ 2 / 49 * R i j
  have hratio : spread x * pairRatio x = ∑ i, ∑ j ∈ Ioi i, W i j := by
    refine Eq.trans ?_ (self_pair_average_mul x (fun a b => 4 * a * b / (a + b) ^ 2)
      (by intro a b; ring))
    unfold pairRatio
    split
    · rename_i h
      rw [h, zero_mul, zero_mul]
    · rfl
  obtain ⟨h2, h1⟩ := self_ze_moments hx hsum hp he
  change (∑ i, ∑ j ∈ Ioi i, W i j * n i j ^ 2) = 4 / 7 * (T.correction x - S ^ 2 / 7) at h2
  change 4 / 7 * P ≤ ∑ i, ∑ j ∈ Ioi i, W i j * n i j at h1
  refine le_trans ?_ (self_jw hu hF hs T (by norm_num : (0 : ℝ) ≤ 0.4))
  apply mul_le_mul_of_nonneg_left _ hs.le
  rw [hratio, ← h2]
  refine le_trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 0.309))) le_rfl) ?_
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
  have hji := hF.antitone (mem_Ioi.mp hj).le
  have h := self_ze_pair (hx j) hji (hp i) (hmono i j hji) (hp' j) (spreadGain_nonneg x) hA
  dsimp only at h
  rw [ha]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h
    (by positivity : (0 : ℝ) ≤ (x i - x j) ^ 2 / 49))
  unfold W R n
  exact le_of_eq (by ring)

end HarmonicMap
