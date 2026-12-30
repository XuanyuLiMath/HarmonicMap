module

public import HarmonicMap.SixSphere.SelfMomentNineFour
import Mathlib.Tactic.Ring

/-!
# Choosing the sign of the four low edges

III.3E.4–5, `main.tex` lines 13309–13411. The parity sum is
zero, so either sign can be charged on the high tail. Apply
the four-edge estimate to the opposite pair of directions to
obtain K₄ times the mass bounded by the tail *plus* the low edges.
This gives the required minus sign in the lower bound for the tail.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Changing both directions negates the entire pairing. -/
theorem self_moment_pair_neg (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (g a : ℝ) (t d : Fin 6 → ℝ) (U V : Fin 7 → 𝓛) :
    selfMomentPair e g a (-t) (-d) U V = -selfMomentPair e g a t d U V := by
  have h (x y : ℝ) : -x + -y = -(x + y) := by ring
  simp only [selfMomentPair, Pi.neg_apply, neg_mul, mul_neg, sum_neg_distrib,
    h]

/-- Charge the positive signed high tail, leaving the positive low edges on the right. -/
theorem self_moment_pair_reverse {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b v : Fin 6 → ℝ) (m : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ^ 2 ≤ 1)
    (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let J := fun n r => harmonicProj 6 n (fun ξ => ⟪u ξ, f r⟫)
    let n := degreeMass u
    (16.1 + 6 * m) * (β ^ 2 * n 4) ≤
      β ^ 2 * selfMomentTail m n + 18.8 * n 5 +
      0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * n (2 * i + 7)) +
      β * (selfMomentPair e (-6) (-7) t d (J 0) (J 1) +
        selfMomentPair e 8 0 t d (J 2) (J 1) + selfMomentPair e (-10) 9 t d (J 2) (J 3) +
        selfMomentPair e 12 20 t d (J 4) (J 3)) := by
  intro t d J n
  have hn' : 12 * (∑ i, (-b) i ^ 2) + 168 * (∑ i, (-v) i ^ 2) = 1 := by
    simpa only [Pi.neg_apply, neg_sq] using hn
  have ht : (fun i => 0.6 * (-b) i + 8 * (-v) i) = -t := by
    funext i
    simp only [Pi.neg_apply, t]
    ring
  have hd : (fun i => -0.5 * (-b) i) = -d := by
    funext i
    simp only [Pi.neg_apply, d]
    ring
  have h := self_moment_nine_four hu hharm e f (-b) (-v) m hβ hβ' hn'
  dsimp only at h
  rw [ht, hd] at h
  have hneg (x y : ℝ) : -x + -y = -(x + y) := by ring
  simp only [self_moment_pair_neg, hneg, mul_neg, sub_neg_eq_add] at h
  exact h

end HarmonicMap
