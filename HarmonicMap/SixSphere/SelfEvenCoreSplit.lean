module

public import HarmonicMap.Defs.SelfEvenCore
public import HarmonicMap.Defs.SelfOdd
import HarmonicMap.SixSphere.SelfEvenCoreRows
import HarmonicMap.SixSphere.SelfEvenZonalEntry
import HarmonicMap.SixSphere.SelfEvenBaseFlip
import HarmonicMap.SixSphere.SelfEvenEntryMass
import Mathlib.Tactic.Positivity

/-!
# Separating the zonal harmonic from the strong matrix

III.3C.4, `main.tex` lines 12620–12639. Subtract the normalized
zonal harmonic from each row. The seventh row of the remaining
matrix vanishes, so its full mass is the strong Frobenius norm.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem even_core_mass (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {G : Fin 7 → 𝓛} (hG : ∀ r, G r ∈ sphericalHarmonic 6 2)
    (h₇ : ∀ r j, selfEvenEntry e (G r) (Fin.last 6) j = 0)
    {F : Fin 7 → Fin 6 → Fin 6 → ℝ}
    (hF : ∀ r (i j : Fin 6), selfEvenEntry e (G r) i.castSucc j.castSucc = F r i j) :
    selfOddMass G = selfEvenDiagSq F + selfEvenOffSq F := by
  unfold selfOddMass selfEvenDiagSq selfEvenOffSq
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [← self_even_entry_mass e (hG r), Fin.sum_univ_castSucc (n := 6)]
  simp only [h₇, zero_pow (by decide : 2 ≠ 0), sum_const_zero, add_zero]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc (n := 6), self_even_entry_symm e (G r) i.castSucc (Fin.last 6),
    h₇, zero_pow (by decide), add_zero]
  simp only [hF]
  exact (add_sum_erase univ (fun j => F r i j ^ 2) (mem_univ i)).symm

/-- The reflection-even field is a zonal profile plus a pure strong quadratic field. -/
theorem self_even_core_split (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0) :
    ∃ G : Fin 7 → 𝓛, (∀ r, G r ∈ sphericalHarmonic 6 2) ∧
      (∀ r, dirStep 6 1 (e (Fin.last 6)) (G r) = 0) ∧
      (∀ r (i j : Fin 6), selfEvenEntry e (G r) i.castSucc j.castSucc = selfEvenCore e V r i j) ∧
      (∀ r, ⇑(V r - G r) =ᵐ[μ] fun ξ => Real.sqrt 42 * selfEvenAxis e V r *
        (Real.sqrt 147 / 2 * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7))) ∧
      selfOddMass G = selfEvenDiagSq (selfEvenCore e V) + selfEvenOffSq (selfEvenCore e V) := by
  obtain ⟨Z, hZ, hae, -, hT⟩ := self_even_zonal_entry e
  let b := fun r => Real.sqrt 42 * selfEvenAxis e V r
  let G := fun r => V r - b r • Z
  have hG (r) : G r ∈ sphericalHarmonic 6 2 :=
    Submodule.sub_mem _ (hV r) (Submodule.smul_mem _ _ hZ)
  have he (r i j) : selfEvenEntry e (G r) i j =
      selfEvenEntry e (V r) i j - b r * selfEvenEntry e Z i j := by
    apply eq_sub_iff_add_eq.mpr
    rw [← self_even_entry_smul, ← self_even_entry_add_lp, show G r + b r • Z = V r from
      sub_add_cancel _ _]
  have hb (r) (t : ℝ) : b r * (t / Real.sqrt 42) = t * selfEvenAxis e V r := by
    unfold b
    rw [mul_right_comm, mul_div_cancel₀ _ (by positivity)]
  have h₇ (r j) : selfEvenEntry e (G r) (Fin.last 6) j = 0 := by
    rw [he, hT]
    by_cases hj : Fin.last 6 = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, hb, (self_even_core e V hV r).1, sub_self]
    · rw [ite_eq_right hj, mul_zero, sub_zero]
      exact hz r _ _ (fun h => hj (h.mp rfl).symm)
  have hF (r) (i j : Fin 6) :
      selfEvenEntry e (G r) i.castSucc j.castSucc = selfEvenCore e V r i j := by
    rw [he, hT, selfEvenCore]
    simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, ite_false]
    split <;> simp [hb]
  refine ⟨G, hG, fun r => ?_, hF, fun r => ?_, even_core_mass e hG h₇ hF⟩
  · apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [self_even_entry_row e (hG r)]
    simp only [h₇, zero_pow (by decide : 2 ≠ 0), sum_const_zero, mul_zero]
  · rw [show V r - G r = b r • Z from sub_sub_cancel _ _]
    filter_upwards [Lp.coeFn_smul (b r) Z, hae] with ξ hs heq
    rw [hs, Pi.smul_apply, smul_eq_mul, heq]

end HarmonicMap
