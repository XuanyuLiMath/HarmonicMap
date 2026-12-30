module

public import HarmonicMap.Sphere.DirStepSums
import Mathlib.Algebra.BigOperators.Fin

/-!
# Strong lowering of a reflection-odd harmonic

III.3B.2, (RE5), `main.tex` lines 12215–12245. A strong lowering
preserves oddness in the seventh coordinate. Commute the next lowering
in that coordinate with the first step to compare their squared norms.
-/

open Finset MeasureTheory

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem odd_lower_sum {c : ℝ} (hc : 0 ≤ c) (F : Fin 7 → 𝓛) :
    (∑ i : Fin 6, c * ‖F i.castSucc‖ ^ 2) ≤ c * ∑ i, ‖F i‖ ^ 2 := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  exact (le_add_of_nonneg_right (sq_nonneg ‖F (Fin.last 6)‖)).trans_eq
    (Fin.sum_univ_castSucc (fun i : Fin 7 => ‖F i‖ ^ 2)).symm

/-- On a degree-`j+1` odd harmonic the first six downward slices together
have at most `j` times the squared norm of the seventh slice. -/
theorem self_odd_lower (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hd : ∀ j i φ, T (dirStep 6 j (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 j (e i) (T φ))
    (j : ℕ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 (j + 1)) (ho : T φ = -φ) :
    (∑ i : Fin 6, ‖dirStep 6 j (e i.castSucc) φ‖ ^ 2) ≤
      (j : ℝ) * ‖dirStep 6 j (e (Fin.last 6)) φ‖ ^ 2 := by
  have odd_step (k : ℕ) (i : Fin 6) (ψ : 𝓛) (hψ : T ψ = -ψ) :
      T (dirStep 6 k (e i.castSucc) ψ) = -dirStep 6 k (e i.castSucc) ψ := by
    rw [hd, ite_eq_right (Fin.castSucc_ne_last i).symm, hψ, map_neg, one_smul]
  induction j generalizing φ with
  | zero =>
    have hz (i : Fin 6) : dirStep 6 0 (e i.castSucc) φ = 0 := by
      have hi := odd_step 0 i φ ho
      rw [h₀ _ (dirStep_mem _ _ _)] at hi
      have h : (2 : ℝ) • dirStep 6 0 (e i.castSucc) φ = 0 := by
        rw [two_smul, ← sub_neg_eq_add, ← hi, sub_self]
      exact (smul_eq_zero.mp h).resolve_left (by norm_num)
    simp [hz]
  | succ j ih =>
    let U := fun k => dirStep 6 (j + 1) (e k) φ
    let c := 2 * (j : ℝ) + 6 + 1
    have hc : 0 ≤ c := by unfold c; positivity
    have hu (k) : U k ∈ sphericalHarmonic 6 (j + 1) := dirStep_mem _ _ _
    have hs (k) : c * (∑ i, ‖dirStep 6 j (e i) (U k)‖ ^ 2) =
        ((j : ℝ) + 1) * ‖U k‖ ^ 2 := by
      simpa only [Nat.cast_ofNat] using (sum_normSq_dirStep e j (hu k)).1
    have hstep (i : Fin 6) : ‖U i.castSucc‖ ^ 2 ≤
        c * ‖dirStep 6 j (e i.castSucc) (U (Fin.last 6))‖ ^ 2 := by
      apply le_of_mul_le_mul_left _ (show 0 < (j : ℝ) + 1 by positivity)
      rw [← hs, mul_left_comm ((j : ℝ) + 1) c]
      apply mul_le_mul_of_nonneg_left _ hc
      have hcomm : dirStep 6 j (e i.castSucc) (U (Fin.last 6)) =
          dirStep 6 j (e (Fin.last 6)) (U i.castSucc) :=
        dirStep_second_comm (l := j) _ _ hφ
      rw [Fin.sum_univ_castSucc, hcomm, add_mul, one_mul]
      exact add_le_add_left (ih (hu i.castSucc) (odd_step (j + 1) i φ ho)) _
    change (∑ i : Fin 6, ‖U i.castSucc‖ ^ 2) ≤ (j.succ : ℝ) * ‖U (Fin.last 6)‖ ^ 2
    rw [Nat.cast_succ]
    calc
      _ ≤ ∑ i : Fin 6, c * ‖dirStep 6 j (e i.castSucc) (U (Fin.last 6))‖ ^ 2 :=
        sum_le_sum fun i _ => hstep i
      _ ≤ c * ∑ i, ‖dirStep 6 j (e i) (U (Fin.last 6))‖ ^ 2 :=
        odd_lower_sum hc (fun i => dirStep 6 j (e i) (U (Fin.last 6)))
      _ = _ := hs (Fin.last 6)

end HarmonicMap
