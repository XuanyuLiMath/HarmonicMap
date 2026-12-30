module

public import HarmonicMap.SixSphere.SelfJWRaw
public import HarmonicMap.SixSphere.SelfJWPair
public import HarmonicMap.SixSphere.SelfPairSum
import HarmonicMap.SixSphere.AngularFrame

/-!
# The odd exterior-product estimate (JW)

`main.tex` III.1.11. Use the increasing index order to orient pairs and the
same test weight in the two components. The factor of the spread is already
included in the weights, so the formula holds for constant axes as well.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- Combined row and projection gain for any diagonal adjustment (JW).
The gain is expressed before dividing by the energy excess. -/
theorem self_jw (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (T : TestCoeffs)
    {β : ℝ} (hβ : 0 ≤ β) :
    let A := spreadGain x
    let b := fun i => T.a + T.p i
    let n := fun i j => (T.p j - T.p i) * (x i + x j) / (x i - x j)
    let L := fun i j => n i j * (1 + ((1 - A) * x i - x j) / (5 * (x i + 2 * x j)))
      + b i * (3 - 2 * A) * (x i + x j) ^ 2 / (5 * (x i + 2 * x j) * (x j + 2 * x i))
    let D := fun i j => 1 + (52.5 * β / 3.96) / 5 *
        (x j * b j ^ 2 / (x i + 2 * x j) + x i * b i ^ 2 / (x j + 2 * x i))
    let R := fun i j => 4 * x i * x j / (x i + x j) ^ 2
    let N := 245 * β / 12
    firstHarmonicMass u * (∑ i, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 / 49 *
        (0.308 * (3 - 2 * A) ^ 2 / 3 * (x i * x j / ((x i + 2 * x j) * (x j + 2 * x i)))
          + N * R i j * L i j ^ 2 / (4 * D i j)))
      ≤ 26.25 * β * oddReserve u e T + 0.308 * (1 - spreadGain x) * (firstHarmonicMass u * spread x)
        + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1 := by
  intro A b n L D R N
  obtain ⟨hx, h7, -⟩ := frame_facts hF hs
  let F := fun i j => L i j / ((x i + x j) * D i j)
  let f := fun i j => if i < j then F i j else F j i
  have hf (i j : Fin 7) : f j i = f i j := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f, h, not_lt_of_ge h.le]
    · rw [h]
    · simp [f, h, not_lt_of_ge h.le]
  let τ := fun i j => (T.p j - T.p i) * (x i * x j) / (x i - x j)
  let G := fun i j => pairTerm β (τ i j) A (x i) (x j) (b j) (f i j)
  have hG (i : Fin 7) : G i i = 0 := by simp [G, pairTerm]
  have hpair (i j : Fin 7) (hij : i < j) :
      G i j + G j i = (x i - x j) ^ 2 / 49 * (N * R i j * L i j ^ 2 / (4 * D i j)) := by
    have hτ : τ j i = τ i j := by
      dsimp only [τ]
      rw [← neg_sub (x i) (x j), ← neg_sub (T.p j) (T.p i), neg_mul, neg_div_neg_eq,
        mul_comm (x j)]
    have h := self_jw_pair (hx i) (hx j) hβ A (T.a + T.p i) (T.a + T.p j)
    simp only [add_sub_add_left_eq_sub] at h
    dsimp only [G]
    rw [hτ, hf i j, show f i j = F i j by simp [f, hij]]
    exact h
  refine le_trans ?_ (self_odd_cubic_ge hu hF hs hx h7 T hβ hf)
  apply le_of_eq
  congr 1
  change _ = 0.308 * (3 - 2 * A) ^ 2 / 3 *
      (spread x * pairAverage x fun X Y => X * Y / ((X + 2 * Y) * (Y + 2 * X)))
      + ∑ i, ∑ j, G i j
  rw [self_pair_sum G hG, self_pair_average_mul x _ (by intro X Y; ring),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hpair i j (Finset.mem_Ioi.mp hj)]
  ring

end HarmonicMap
