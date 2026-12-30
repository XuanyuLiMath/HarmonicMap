module

public import HarmonicMap.Defs.SelfEvenForm
public import HarmonicMap.SixSphere.SelfEvenCoreRows
import HarmonicMap.SixSphere.SelfEvenEntryMass
import HarmonicMap.SixSphere.SelfMomentTwoDiagonal
import HarmonicMap.SixSphere.SelfRESpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The uncharged even form on a single target row

III.3E.2, `main.tex` lines 13151–13188. Discard the nonnegative
off-diagonal premium, then apply the zonal and trace-free diagonal
estimate and a uniform lower bound on the strong weights.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem moment_two_base (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    let δ := fun i : Fin 6 => x i.castSucc - (7 - x (Fin.last 6)) / 6
    let C := fun i => 9.8563 + 12.293 * x i - 4 / 11 * selfREWeight δ i
    (∑ i, C i * ∑ j, selfEvenEntry e φ i j ^ 2) ≤ selfEvenBase e x φ := by
  intro δ C
  have ho : 0 ≤ ∑ i, x i * ∑ j ∈ univ.erase i, selfEvenEntry e φ i j ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hx i) (sum_nonneg fun _ _ => sq_nonneg _)
  have he : (∑ i, C i * ∑ j, selfEvenEntry e φ i j ^ 2) =
      9.8563 * ‖φ‖ ^ 2 + 12.293 * (∑ i, x i * ∑ j, selfEvenEntry e φ i j ^ 2) -
        4 / 11 * ∑ i, selfREWeight δ i * ∑ j, selfEvenEntry e φ i j ^ 2 := by
    simp only [C, sub_mul, add_mul, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      self_even_entry_mass e hφ]
  rw [he]
  simp only [selfEvenBase, δ]
  linarith only [ho]

/-- The uncharged bound of (M.2) on a reflection-even quadratic harmonic row. -/
theorem self_moment_two_row (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) (r : Fin 7) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let m := Real.sqrt v
    let a := selfEvenAxis e V
    let F := selfEvenCore e V
    (8.916 + 10.24 * ℓ) * (42 * a r ^ 2) + (23.4 - 51.1 * m) * (∑ i, F r i i ^ 2) -
      15.4 * m * (Real.sqrt 42 * |a r|) * Real.sqrt (∑ i, F r i i ^ 2) +
      (23.4 - 51.1 * m) * (∑ i, ∑ j ∈ univ.erase i, F r i j ^ 2) ≤ selfEvenBase e x (V r) := by
  intro ℓ v m a F
  let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
  let C := fun i => 9.8563 + 12.293 * x i - 4 / 11 * selfREWeight δ i
  let T := selfEvenEntry e (V r)
  let A := 9.8563 + 12.293 * ((7 - ℓ) / 6) + 46 / 77
  let B : ℝ := 12.293 + 72 / 11
  let W := 9.8563 + 12.293 * ℓ - 276 / 77
  obtain ⟨hδ, h₂, hb, hb', -⟩ := self_re_spread hs hl hv'
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hm₂ : m ^ 2 = v := Real.sq_sqrt hv
  change ∑ i, δ i ^ 2 = 7 * v at h₂
  rw [← hm₂] at h₂
  have hx : ∀ i, 0 ≤ x i := by
    refine Fin.lastCases hl₀ (fun i => ?_)
    linarith only [hl, (abs_lt.mp (hb' i)).1]
  have cw : C (Fin.last 6) = W := by
    unfold C W ℓ
    rw [selfREWeight, Fin.lastCases_last]
    ring
  have ci (i : Fin 6) : C i.castSucc = A + B * δ i := by
    unfold C A B
    rw [selfREWeight, Fin.lastCases_castSucc]
    unfold δ
    ring
  have cb (i : Fin 6) : 23.4 - 51.1 * m ≤ C i.castSucc := by
    have hi : δ i ^ 2 ≤ 35 * v / 6 := hb i
    have hd : -2.416 * m ≤ δ i := by
      nlinarith only [hi, hm₂, hm, sq_nonneg m]
    rw [ci]
    unfold A B
    change ℓ ≤ 0.10 at hl
    linarith only [hd, hl, hm]
  obtain ⟨h₇, hd, hoff, hf, -⟩ := self_even_core e V hV r
  have hr (i : Fin 6) : T (Fin.last 6) i.castSucc = 0 :=
    hz r _ _ (fun h => Fin.castSucc_ne_last i (h.mp rfl))
  have hc (i : Fin 6) : T i.castSucc (Fin.last 6) = 0 :=
    hz r _ _ (fun h => Fin.castSucc_ne_last i (h.mpr rfl))
  have hlast : (∑ j, T (Fin.last 6) j ^ 2) = (6 * a r) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    simp only [hr, zero_pow (by decide : 2 ≠ 0), sum_const_zero, zero_add]
    exact congrArg (· ^ 2) h₇
  have hrow (i : Fin 6) : (∑ j, T i.castSucc j ^ 2) =
      (F r i i - a r) ^ 2 + ∑ j ∈ univ.erase i, F r i j ^ 2 := by
    rw [Fin.sum_univ_castSucc, hc, zero_pow (by decide), add_zero,
      ← add_sum_erase univ _ (mem_univ i)]
    refine congrArg₂ (· + ·) (congrArg (· ^ 2) (hd i)) (sum_congr rfl fun j hj => ?_)
    exact congrArg (· ^ 2) (hoff i j (mem_erase.mp hj).1.symm)
  refine le_trans ?_ (moment_two_base e (hV r) hx)
  change _ ≤ ∑ i, C i * ∑ j, T i j ^ 2
  rw [Fin.sum_univ_castSucc (n := 6), hlast, cw]
  simp only [hrow, mul_add, sum_add_distrib]
  rw [add_right_comm (∑ i : Fin 6, C i.castSucc * (F r i i - a r) ^ 2)]
  refine add_le_add ?_ ?_
  · simp only [ci]
    exact self_moment_two_diagonal δ (fun i => F r i i) hm hl₀ hl hδ h₂ hf (a r)
  · rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (cb i)
      (sum_nonneg fun _ _ => sq_nonneg _)

end HarmonicMap
