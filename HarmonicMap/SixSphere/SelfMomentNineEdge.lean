module

public import HarmonicMap.SixSphere.SelfMomentNine
public import HarmonicMap.SixSphere.SelfRotationMass
import Mathlib.Tactic.Ring

/-!
# The signed and contracted adjacent pairing

III.3E.5, `main.tex` lines 13373–13411. The even mass always
carries the square of the contraction. The pairing carries one
factor, independently of the parity of the lower index.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Dominate the signed edge with a single contracted partner. -/
theorem self_moment_nine_edge {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b v : Fin 6 → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    {k : ℕ} (hk : 2 ≤ k) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let J := fun n r => harmonicProj 6 n (fun ξ => ⟪u ξ, f r⟫)
    let A := fun i j => selfMomentPair e (sphericalEigenvalue 6 i - sphericalEigenvalue 6 j)
      ((sphericalEigenvalue 6 i + sphericalEigenvalue 6 j - 20) / 2) t d (J i) (J j)
    let T := Real.sqrt (∑ i, t i ^ 2)
    let X := Real.sqrt (∑ i, b i ^ 2)
    let L := (2 * (k : ℝ) + 6) * T + ((k : ℝ) - 1) * ((k : ℝ) + 7) * X / 4
    let N := fun j => if Even j then β ^ 2 * degreeMass u j else degreeMass u j
    (-(β * (if Even k then A k (k + 1) else A (k + 1) k))) ≤
      L * Real.sqrt (N k) * Real.sqrt (N (k + 1)) := by
  intro t d J A T X L N
  have hm (j : ℕ) : selfOddMass (J j) = degreeMass u j := self_rotation_mass hu f j
  have hJ (j r) : J j r ∈ sphericalHarmonic 6 j := harmonicProj_mem _ _ _
  have h (i j : ℕ) (hij : i = k ∧ j = k + 1 ∨ i = k + 1 ∧ j = k) :
      -(β * A i j) ≤ β * (L * Real.sqrt (degreeMass u i) * Real.sqrt (degreeMass u j)) := by
    rw [← mul_neg, ← hm i, ← hm j]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans
      (self_moment_nine e b v hij hk (hJ i) (hJ j))) hβ
  by_cases he : Even k
  · simp only [N, Nat.even_add_one, he, not_true_eq_false, ite_true, ite_false,
      Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
    exact (h k (k + 1) (.inl ⟨rfl, rfl⟩)).trans_eq (by ring)
  · simp only [N, Nat.even_add_one, he, not_false_eq_true, ite_true, ite_false,
      Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
    exact (h (k + 1) k (.inr ⟨rfl, rfl⟩)).trans_eq (by ring)

end HarmonicMap
