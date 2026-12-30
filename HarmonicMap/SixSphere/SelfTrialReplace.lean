module

public import HarmonicMap.SixSphere.OmittedColumns
import Mathlib.Tactic.Ring

/-!
# Replacing the seventh column in a trial array

III.2A.3, `main.tex` lines 10604–10629. The first six columns come
from one smooth array. Keep its full trace and adjust only the last
summand, using invariance under the change to the matched target basis.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

/-- Stability and the exact adjustment of the trace after one column replacement. -/
theorem self_trial_replace {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) {v : 𝔼 → 𝔼}
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (M : 𝔼 →L[ℝ] 𝔼)
    {W : 𝔼 → 𝔼} (hW : IsLinkVariation u W) :
    let H := shiftedJacobiForm (hShift 6) u
    let A := arrayColumn (d := 6) u v M
    let S := (∑ i : Fin 6, H (A (f i.castSucc))) + H W
    (∀ i : Fin 6, IsLinkVariation u (A (f i.castSucc))) ∧
      0 ≤ S ∧ S = reducedTrace (d := 6) 6 (hShift 6) u v M - H (A (f (Fin.last 6))) + H W := by
  intro H A S
  have h (i : Fin 6) : IsLinkVariation u (A (f i.castSucc)) :=
    arrayColumn_isLinkVariation (d := 6) hu.toIsSmoothLink hv M _
  refine ⟨h, add_nonneg (Finset.sum_nonneg fun i _ => hu.stable _ (h i)) (hu.stable _ hW), ?_⟩
  have he := sum_shiftedJacobiForm_arrayColumn hu.toIsSmoothLink hu.harmonic (hShift 6) hv M
    (EuclideanSpace.basisFun (Fin 7) ℝ) f
  simp only [EuclideanSpace.basisFun_apply] at he
  rw [reducedTrace, he, Fin.sum_univ_castSucc]
  norm_num only [Nat.cast_ofNat, sub_self, zero_mul, sub_zero]
  unfold S H A
  ring

end HarmonicMap
