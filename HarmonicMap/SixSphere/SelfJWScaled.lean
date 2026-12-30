module

public import HarmonicMap.SixSphere.SelfJWZero
public import HarmonicMap.Defs.SixSphereHarmonics
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.SpreadBasic
import HarmonicMap.SixSphere.TestWedge

/-!
# The gain (JW0) in the units of the scalar comparison

The even estimate uses only the even wedge. Keep the unused odd wedge
together with the cubic remainder from the first spectral identity.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- The gain from (JW0) is covered by the two unspent contributions to (GC). -/
theorem self_jw_scaled (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {β : ℝ} (hβ : 0 ≤ β) (a : ℝ) :
    let D := sixHarmonics u x
    let v := 175 * β * a ^ 2 / 66
    let Y := 0.308 * (3 - 2 * spreadGain x) ^ 2 / 3 * ((1 + 2 * v) / (9 + 6 * v)) *
      (D.m * pairRatio x)
    let Z := (11.7 * (6 / 13 * D.q 3 - D.M 3) -
        (0.44 * (9 * weightedPair u 1 / (linkEnergy u - 6)) - 0.308 * (1 - spreadGain x) * D.m))
    let P := 31.25 * wedgeMass u + 0.8 * currentDefect u
    let Pₑ := 31.25 * evenWedgeMass u + 0.8 * currentDefect u
    0 ≤ Y ∧ Y ≤ Z + β * a ^ 2 * (P - Pₑ) / (D.s * D.t) := by
  intro D v Y Z P Pₑ
  have ht0 := sub_pos.mpr ht
  have hm : D.m = firstHarmonicMass u * spread x / (linkEnergy u - 6) := by
    change spread x / ((linkEnergy u - 6) / firstHarmonicMass u) = _
    rw [div_div_eq_mul_div, mul_comm]
  have hd := spread_nonneg x
  constructor
  · have hr : 0 ≤ pairRatio x := by
      rw [pairRatio]
      split
      · norm_num
      · unfold pairAverage
        refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
        have hx := (frame_facts hF hs).1
        have hi := hx i
        have hj := hx j
        positivity
    unfold Y v
    rw [hm]
    positivity
  have h := self_jw_zero hu hF hs hβ a
  have hw := evenWedgeMass_le hu
  have hq : D.q 3 = degreeMass u 3 / (linkEnergy u - 6) := by simp [D, sixHarmonics]
  have hM : D.M 3 = weightedMass u 3 / (linkEnergy u - 6) := by simp [D, sixHarmonics]
  dsimp only [Y, Z, P, Pₑ, v]
  rw [hm, hq, hM]
  change _ ≤ _ + _ / (firstHarmonicMass u * (linkEnergy u - 6))
  rw [div_mul_eq_div_div _ (firstHarmonicMass u) (linkEnergy u - 6)]
  dsimp only at h
  linear_combination (1 / (linkEnergy u - 6)) * h +
    (5 * β * a ^ 2 / firstHarmonicMass u / (linkEnergy u - 6)) * hw

end HarmonicMap
