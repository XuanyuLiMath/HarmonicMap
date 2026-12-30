module

public import HarmonicMap.SixSphere.SelfMomentNineEdge
public import HarmonicMap.SixSphere.SelfMomentNineContract
public import HarmonicMap.SixSphere.SelfMomentNineAbsorb
import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.SixSphere.ReductionRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reducing the signed parity series to the first four edges

III.3E.5, `main.tex` lines 13373–13411. Use the scaled even
masses and unchanged odd masses. After charging the high edges,
the sign of the four remaining edges agrees with (M.7).
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem moment_nine_product {u v l : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 0 ≤ l) :
    l / 4 * Real.sqrt u * Real.sqrt v ≤ l / 8 * (u + v) := by
  have h := sq_nonneg (Real.sqrt u - Real.sqrt v)
  rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv] at h
  linarith only [mul_nonneg hl h]

/-- In the contracted comparison the four remaining edges have a common factor −β. -/
theorem self_moment_nine_tail {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b v : Fin 6 → ℝ) (m : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ^ 2 ≤ 1)
    (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let J := fun n r => harmonicProj 6 n (fun ξ => ⟪u ξ, f r⟫)
    let A := fun i j => selfMomentPair e (sphericalEigenvalue 6 i - sphericalEigenvalue 6 j)
      ((sphericalEigenvalue 6 i + sphericalEigenvalue 6 j - 20) / 2) t d (J i) (J j)
    HasSum (fun k => β * (if Even k then A k (k + 1) else A (k + 1) k)) 0 →
    let n := degreeMass u
    (16.1 + 6 * m) * (β ^ 2 * n 4) ≤
      β ^ 2 * selfMomentTail m n + 18.8 * n 5 +
      0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * n (2 * i + 7)) -
      β * (A 0 1 + A 2 1 + A 2 3 + A 4 3) := by
  intro t d J A ha n
  let N := fun k => if Even k then β ^ 2 * n k else n k
  let F := fun k => -(β * (if Even k then A k (k + 1) else A (k + 1) k))
  have hf : HasSum F 0 := by simpa only [neg_zero] using ha.neg
  obtain ⟨-, hs, -, -, hp⟩ := degreeMass_sums hu
  obtain ⟨hN, hS, he, ho⟩ := self_moment_nine_contract hβ' hp hs.summable m
  obtain ⟨-, -, h4, h5, h6⟩ := self_moment_nine_directions b v hn
  have hl {k : ℕ} (hk : 2 ≤ k) (r : ℝ)
      (hr : (2 * (k : ℝ) + 6) * Real.sqrt (∑ i, t i ^ 2) +
        ((k : ℝ) - 1) * ((k : ℝ) + 7) * Real.sqrt (∑ i, b i ^ 2) / 4 ≤ r) :
      F k ≤ r * Real.sqrt (N k) * Real.sqrt (N (k + 1)) :=
    (self_moment_nine_edge hu e f b v hβ hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hh (k : ℕ) (hk : 6 ≤ k) :
      F k ≤ sphericalEigenvalue 6 k / 8 * (N k + N (k + 1)) :=
    (hl (k := k) (by omega) _ (h6 k hk)).trans
      (moment_nine_product (hN k) (hN _) (eig6_nonneg _))
  have h := self_moment_nine_absorb (n := N) m hN hS hf
    (hl (k := 4) (by decide) _ h4) (hl (k := 5) (by decide) _ h5) hh
  have h₄ : N 4 = β ^ 2 * n 4 := ite_eq_left (show Even 4 from ⟨2, rfl⟩)
  have h₅ : N 5 = n 5 := ite_eq_right (show ¬ Even 5 by decide)
  have he' : selfMomentTail m N = β ^ 2 * selfMomentTail m n := he
  have hF : F 0 + F 1 + F 2 + F 3 = -(β * (A 0 1 + A 2 1 + A 2 3 + A 4 3)) := by
    simp only [F, show Even 0 by decide, show ¬ Even 1 by decide, show Even 2 by decide,
      show ¬ Even 3 by decide, ite_true, ite_false, Nat.reduceAdd]
    ring
  rw [h₄, h₅, he', hF, ← sub_eq_add_neg] at h
  rw [← ho]
  exact h

end HarmonicMap
