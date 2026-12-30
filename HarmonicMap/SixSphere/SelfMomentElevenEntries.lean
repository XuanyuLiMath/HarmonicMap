module

public import HarmonicMap.SixSphere.SelfEvenEntryMass
public import HarmonicMap.Defs.SelfOdd
import HarmonicMap.Sphere.SphereMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular degree-two entries in the signed pairing

III.3E.6, `main.tex` lines 13511–13564. The zero axial step
kills the last column and row. The six-dimensional matrices are
therefore symmetric and traceless with the original round norm.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- Matrix coefficient of a quadratic paired with a linear coordinate. -/
theorem self_moment_eleven_entry (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (i j : Fin 7) (Q : 𝓛) {L : 𝓛}
    (hl : ⇑L =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e j⟫) :
    ⟪sphereMul 6 (e i) Q, L⟫ = selfEvenEntry e Q i j / Real.sqrt (63 / 2) := by
  rw [selfEvenEntry, mul_div_cancel_left₀ _ (by positivity : Real.sqrt (63 / 2) ≠ 0),
    inner_eq_integral_of_aeeq _ _ (coeFn_sphereMul 6 (e i) Q) hl]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  ring

/-- The normalized slice on the first six coordinates preserves mass. -/
theorem self_moment_eleven_entries (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (Q : Fin 7 → 𝓛)
    (hQ : ∀ r, Q r ∈ sphericalHarmonic 6 2)
    (hd : ∀ r, dirStep 6 1 (e (Fin.last 6)) (Q r) = 0) (hz : Q (Fin.last 6) = 0) :
    let E := fun r i j : Fin 6 => selfEvenEntry e (Q r.castSucc) i.castSucc j.castSucc
    (∀ r i j, E r i j = E r j i) ∧ (∀ r, (∑ i, E r i i) = 0) ∧
      (∑ r, ∑ i, ∑ j, E r i j ^ 2) = selfOddMass Q := by
  intro E
  have h₇ (r j : Fin 7) : selfEvenEntry e (Q r) (Fin.last 6) j = 0 := by
    have h := (self_even_entry e (hQ r) (Fin.last 6) j).2
    rw [hd r, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
    exact sq_eq_zero_iff.mp (by linarith only [h])
  have h₇' (r i : Fin 7) : selfEvenEntry e (Q r) i (Fin.last 6) = 0 :=
    (self_even_entry_symm e _ _ _).trans (h₇ r i)
  refine ⟨fun _ _ _ => self_even_entry_symm _ _ _ _, fun r => ?_, ?_⟩
  · have h := self_even_entry_trace e (hQ r.castSucc)
    rwa [Fin.sum_univ_castSucc, h₇, add_zero] at h
  · rw [selfOddMass, Fin.sum_univ_castSucc (n := 6), hz, norm_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero]
    refine sum_congr rfl fun r _ => ?_
    have h := self_even_entry_mass e (hQ r.castSucc)
    simpa only [Fin.sum_univ_castSucc (n := 6), h₇, h₇', zero_pow (by decide : 2 ≠ 0),
      sum_const_zero, add_zero, E] using h

end HarmonicMap
