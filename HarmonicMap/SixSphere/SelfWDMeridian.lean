module

public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The odd radial profile at angular degree two

III.4E.3 of `main.tex`. The odd part vanishes at the equator.
Differentiating the reflected profile reverses its sign, so the
weighted derivative is the even part of the original one.
-/

open Set

public section

namespace HarmonicMap

/-- Regularity and the weighted derivative of the odd part on a meridian. -/
theorem self_wd_meridian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f D : ℝ → V} (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) :
    let O := fun t => (1 / 2 : ℝ) • (f t - f (-t))
    let E := fun t => (1 / 2 : ℝ) • (D t + D (-t))
    ContinuousOn O (Icc (-1) 1) ∧ ContinuousOn E (Icc (-1) 1) ∧ O 0 = 0 ∧
      ∀ t ∈ Ioo (-1) 1, HasDerivAt O ((1 - t ^ 2)⁻¹ • E t) t := by
  intro O E
  have hn : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have cf : ContinuousOn (fun t => f (-t)) (Icc (-1) 1) := hf.comp continuousOn_id.neg hn
  have cD : ContinuousOn (fun t => D (-t)) (Icc (-1) 1) := hD.comp continuousOn_id.neg hn
  refine ⟨(hf.sub cf).const_smul (1 / 2 : ℝ), (hD.add cD).const_smul (1 / 2 : ℝ),
    by simp [O], ?_⟩
  intro t ht
  have dr := (hd (-t) ⟨neg_lt_neg ht.2, neg_lt.mp ht.1⟩).scomp t (hasDerivAt_neg' t)
  rw [neg_sq, neg_one_smul] at dr
  refine (((hd t ht).sub dr).const_smul (1 / 2 : ℝ)).congr_deriv ?_
  unfold E
  rw [sub_neg_eq_add, ← smul_add, smul_comm]

end HarmonicMap
