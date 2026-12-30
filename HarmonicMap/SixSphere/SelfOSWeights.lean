module

public import HarmonicMap.Defs.SelfOS
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Radius derivatives of the mixed terms

III.5F.1–2 of `main.tex`. Expand the two weights before
differentiating with respect to radius.
-/

public section

namespace HarmonicMap

/-- The skew weight in (5F.2) has its stated continuous derivative. -/
theorem self_on_z :
    (∀ r, HasDerivAt selfONZ (selfONZ' r) r) ∧ Continuous selfONZ' := by
  refine ⟨?_, by unfold selfONZ'; fun_prop⟩
  intro r
  have he : selfONZ = fun r =>
    -79612343 / 11200000 + 23155077 / 5600000 * r + 2190217307 / 1120000000 * r ^ 2 +
    558867 / 1120000 * r ^ 3 + 94392733 / 140000000 * r ^ 4 + 5661 / 400000 * r ^ 5 -
    3154017 / 8960000 * r ^ 6 + 624807 / 80000000 * r ^ 8 := by
    funext x
    unfold selfONZ selfOSB selfOSNu selfONEta selfONB selfONV
    ring
  rw [he]
  have h1 := ((hasDerivAt_id' r).const_mul (23155077 / 5600000)).const_add (-79612343 / 11200000)
  have h2 := h1.add ((hasDerivAt_pow 2 r).const_mul (2190217307 / 1120000000))
  have h3 := h2.add ((hasDerivAt_pow 3 r).const_mul (558867 / 1120000))
  have h4 := h3.add ((hasDerivAt_pow 4 r).const_mul (94392733 / 140000000))
  have h5 := h4.add ((hasDerivAt_pow 5 r).const_mul (5661 / 400000))
  have h6 := h5.sub ((hasDerivAt_pow 6 r).const_mul (3154017 / 8960000))
  have h8 := h6.add ((hasDerivAt_pow 8 r).const_mul (624807 / 80000000))
  refine h8.congr_deriv ?_
  norm_num [selfONZ']
  ring

/-- The symmetric weight in (5F.2) has its stated continuous derivative. -/
theorem self_os_u :
    (∀ r, HasDerivAt selfOSU (selfOSU' r) r) ∧ Continuous selfOSU' := by
  refine ⟨?_, by unfold selfOSU'; fun_prop⟩
  intro r
  have he : selfOSU = fun r =>
    -2434067 / 4800000 + 11913 / 3125 * r - 3184773769 / 480000000 * r ^ 2 +
    171 / 250 * r ^ 3 + 530453267 / 180000000 * r ^ 4 + 451993 / 1280000 * r ^ 6 -
    37961 / 80000000 * r ^ 8 := by
    funext x
    unfold selfOSU selfOSB selfOSNu selfOSCB selfOSCV selfOSM
    ring
  rw [he]
  have h1 := ((hasDerivAt_id' r).const_mul (11913 / 3125)).const_add (-2434067 / 4800000)
  have h2 := h1.sub ((hasDerivAt_pow 2 r).const_mul (3184773769 / 480000000))
  have h3 := h2.add ((hasDerivAt_pow 3 r).const_mul (171 / 250))
  have h4 := h3.add ((hasDerivAt_pow 4 r).const_mul (530453267 / 180000000))
  have h6 := h4.add ((hasDerivAt_pow 6 r).const_mul (451993 / 1280000))
  have h8 := h6.sub ((hasDerivAt_pow 8 r).const_mul (37961 / 80000000))
  refine h8.congr_deriv ?_
  norm_num [selfOSU']
  ring

end HarmonicMap
