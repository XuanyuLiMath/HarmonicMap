module

public import HarmonicMap.SixSphere.SelfJW
public import HarmonicMap.SixSphere.SelfJWZeroPair
public import HarmonicMap.SixSphere.SelfOddWedge
import HarmonicMap.SixSphere.AngularFrame

/-!
# The gain without a diagonal correction (JW0)

`main.tex` III.1.11. Express the gain in terms of the exterior masses and
the pair ratio of the same singular frame.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- The gain (JW0) before division by the energy excess. -/
theorem self_jw_zero (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u)
    {β : ℝ} (hβ : 0 ≤ β) (a : ℝ) :
    let v := 175 * β * a ^ 2 / 66
    firstHarmonicMass u * (0.308 * (3 - 2 * spreadGain x) ^ 2 / 3 *
        ((1 + 2 * v) / (9 + 6 * v)) * (spread x * pairRatio x))
      ≤ 26.25 * β * (a ^ 2 * (wedgeMass u - evenWedgeMass u) / firstHarmonicMass u)
        + 0.308 * (1 - spreadGain x) * (firstHarmonicMass u * spread x)
        + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1 := by
  intro v
  have hx := (frame_facts hF hs).1
  let T : TestCoeffs := ⟨6, a, 0, 0, 0, 0, fun _ => 0⟩
  have hp : ∀ i, T.p i = 0 := fun _ => rfl
  have h := self_jw hu hF hs T hβ
  rw [self_odd_reserve_eq hu hs e T hp] at h
  simp only [hp, sub_self, zero_mul, zero_div, zero_add, add_zero] at h
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_left _ hs.le
  have hratio : spread x * pairRatio x = spread x *
      pairAverage x (fun X Y => 4 * X * Y / (X + Y) ^ 2) := by
    unfold pairRatio
    split
    · rename_i hd
      rw [hd, zero_mul, zero_mul]
    · rfl
  rw [hratio, self_pair_average_mul x _ (by intro X Y; ring), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (self_jw_zero_pair (hx i) (hx j) hβ (spreadGain x) a)
    (by positivity)

end HarmonicMap
