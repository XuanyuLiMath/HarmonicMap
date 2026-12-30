module

public import HarmonicMap.SixSphere.SelfOddWeakLimit
public import HarmonicMap.SixSphere.SelfOddSeries
public import HarmonicMap.Defs.SelfOdd
import Mathlib.Tactic.Linarith

/-!
# Scalar tail on the weak target

III.3B.4, `main.tex` lines 12372–12422. The last column of the skew
array is zero. Only the scalar multiplier remains in the sum, including
the coupling of degrees three and five.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "L" => Fin.last 6

private theorem weak_target_pair (P V : Fin 7 → 𝓛) :
    (∑ r, ⟪P r, selfWeakTarget V r⟫) = ⟪P L, V L⟫ := by
  rw [sum_eq_single L]
  · simp only [selfWeakTarget, ite_true]
  · intro r _ hr
    simp only [selfWeakTarget, ite_eq_right hr, inner_zero_right]
  · simp

/-- Exact mass of the seventh target. -/
theorem self_odd_weak_mass (V : Fin 7 → 𝓛) :
    selfOddMass (selfWeakTarget V) = ‖V L‖ ^ 2 := by
  unfold selfOddMass
  rw [sum_eq_single L]
  · simp only [selfWeakTarget, ite_true]
  · intro r _ hr
    simp only [selfWeakTarget, ite_eq_right hr, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  · simp

private theorem weak_target_field (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (δ : Fin 6 → ℝ) (h : ℝ) (V W : Fin 7 → 𝓛) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    let F := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) h
    (∑ r, ⟪F (selfWeakTarget V) r, selfWeakTarget W r⟫) =
      ∑ r, ⟪Q (selfWeakTarget V r), selfWeakTarget W r⟫ := by
  intro Q F
  have hb : selfRESkew e (selfREArray δ) (selfWeakTarget V) L = 0 := by
    refine sum_eq_zero fun k _ => ?_
    induction k using Fin.lastCases <;>
      simp only [selfREArray, Fin.lastCases_last, Fin.lastCases_castSucc, zero_smul]
  rw [weak_target_pair, weak_target_pair (fun r => Q (selfWeakTarget V r))]
  simp only [F, Q, self_re_field_diagonal, hb, smul_zero, sub_zero]

/-- Sum the weak block given the cubic bound. -/
theorem self_odd_weak_tail (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {δ : Fin 6 → ℝ} (hd : ∀ i, |δ i| < 0.587) (P : Fin 7 → 𝓛)
    (V : ℕ → Fin 7 → 𝓛)
    (hV : ∀ i r, selfWeakTarget (V i) r ∈ sphericalHarmonic 6 (2 * i + 3))
    (hN : Summable (fun i => selfOddMass (selfWeakTarget (V i))))
    (hE : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) *
        selfOddMass (selfWeakTarget (V i))))
    (A : ℝ)
    (h₀ : let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
          ⟪Q (V 0 L), V 0 L⟫ + 2 * ⟪P L, V 0 L⟫ + 2 * ⟪Q (V 0 L), V 1 L⟫ ≤
            18 * ‖V 0 L‖ ^ 2 - A + (68.72 - 0.671 * 34) * ‖V 1 L‖ ^ 2) :
    let W := fun i => selfWeakTarget (V i)
    A + 0.671 * (34 * selfOddMass (W 1) + ∑' i : ℕ,
      (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * selfOddMass (W (i + 2))) ≤
        selfOddCost e δ P W := by
  intro W
  let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
  let N := fun i => selfOddMass (W i)
  let M := fun i => ∑ r, ⟪Q (W i r), W i r⟫
  let X := fun i => ∑ r, ⟪Q (W i r), W (i + 1) r⟫
  let h := fun i : ℕ => 16 * (2 * (↑(2 * i + 3) : ℝ) + 7) / 9
  let C := fun i => ∑ r, ⟪selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ)
    (h i) (W i) r, W (i + 1) r⟫
  obtain ⟨hM, hC⟩ := self_odd_series e (selfREWeight δ) (selfREArray δ)
    (fun i => 2 * i + 3) W hN hE
  have hc (i) : C i = X i := weak_target_field e δ (h i) (V i) (V (i + 1))
  have hL (i) (Z : Fin 7 → 𝓛) : (∑ r, ⟪Z r, W i r⟫) = ⟪Z L, V i L⟫ :=
    weak_target_pair Z (V i)
  let b := ∑ r, ⟪P r, W 0 r⟫
  have h₁ : M 0 + 2 * C 0 ≤ 18 * N 0 - (A + 2 * b) + (68.72 - 0.671 * 34) * N 1 := by
    rw [hc]
    unfold M X N b
    rw [hL 0 (fun r => Q (W 0 r)), hL 1 (fun r => Q (W 0 r)), hL 0 P]
    simp only [W, self_odd_weak_mass]
    simp only [selfWeakTarget, ite_true]
    dsimp only at h₀
    unfold Q
    linarith only [h₀]
  have hp (n : ℕ) : (∑ i ∈ range (n + 2), M (i + 1)) +
      2 * (∑ i ∈ range (n + 1), C (i + 1)) ≤
        9.86 * (∑ i ∈ range (n + 2), N (i + 1)) := by
    simp only [hc]
    exact self_odd_band e (self_odd_weight hd) (fun i => W (i + 1)) (l := 5)
      (fun i => hV (i + 1)) (n + 1)
  have hn (i) : 0 ≤ N i := sum_nonneg fun _ _ => sq_nonneg _
  have ht := self_odd_weak_limit M C N (A + 2 * b) hM hC hN hE hn h₁ hp
  change A + 0.671 * (34 * N 1 + ∑' i : ℕ,
      (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * N (i + 2)) ≤
    (18 * N 0 + ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) * N (i + 1)) -
      2 * b - (∑' i, M i) - 2 * (∑' i, C i)
  linarith only [ht]

end HarmonicMap
