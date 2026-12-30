module

public import HarmonicMap.SixSphere.SpreadBasic
public import Mathlib.Analysis.Real.Sqrt
import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.SelfRotationEdges
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Normalized two-edge coefficients for the double swap

In `main.tex` III.1.18, lines 8800–8818, pass to the centered moments
of the first six axes. Skew-symmetry makes the last row vanish, so
the two-edge estimate holds for every row of the normalized matrix.
-/

public section

namespace HarmonicMap

/-- The normalized skew coefficients satisfy the weight bound in (SN3). -/
theorem self_rotation_edge_bound {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl : x (Fin.last 6) ≤ 0.16) (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.088)
    {w : Fin 7 → Fin 7 → ℝ} (hw : ∀ i h, w i h = -w h i) (hw₇ : ∀ i, w i (Fin.last 6) = 0)
    (hw' : ∀ i h, w i h ^ 2 ≤ (x i - x h) ^ 2) {A : ℝ}
    (hA : 42 * 0.684 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) ≤ A) :
    let b := fun i h => w i h / Real.sqrt A
    ∀ i h l, h ≠ l → h ≠ Fin.last 6 → l ≠ Fin.last 6 →
      b i h ^ 2 + b i l ^ 2 ≤ 1.33 * ((x h + x l) / 2 - 0.135) := by
  intro b i h l hne hh hl'
  let x' := fun j : Fin 6 => x j.castSucc
  let y := (7 - x (Fin.last 6)) / 6
  let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
  have hy : 1.14 ≤ y := by unfold y; linarith only [hl]
  have hs' : ∑ j, x' j = 6 * y := by
    rw [Fin.sum_univ_castSucc] at hs
    unfold x' y
    linarith only [hs]
  have hv' : ∑ j, (x' j - y) ^ 2 = 7 * v := (self_ea_split hs (hl.trans (by norm_num))).1
  have hv0 : 0 ≤ 7 * v := hv' ▸ Finset.sum_nonneg fun j _ => sq_nonneg (x' j - y)
  change 42 * 0.684 * v ≤ A at hA
  have hA0 : 0 ≤ A := by linarith only [hA, hv0]
  have hcast (j : Fin 7) (hj : j ≠ Fin.last 6) : ∃ k : Fin 6, j = k.castSucc := by
    induction j using Fin.lastCases with
    | last => exact False.elim (hj rfl)
    | cast k => exact ⟨k, rfl⟩
  obtain ⟨h, rfl⟩ := hcast h hh
  obtain ⟨l, rfl⟩ := hcast l hl'
  have hne' : h ≠ l := fun e => hne (congrArg Fin.castSucc e)
  have he (j) := self_rotation_edges hs' hv' hy hv j h l hne'
  unfold b
  rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hA0]
  refine self_rotation_edge_cost hA ?_ (he h).1.le
  induction i using Fin.lastCases with
  | last =>
    have hz (j) : w (Fin.last 6) j = 0 := by rw [hw, hw₇, neg_zero]
    rw [hz, hz]
    linarith only [hv0]
  | cast j => exact (add_le_add (hw' _ _) (hw' _ _)).trans (he j).2

end HarmonicMap
