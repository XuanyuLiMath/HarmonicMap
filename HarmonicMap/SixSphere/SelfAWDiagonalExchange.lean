module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Integrating a series with a controlled negative part

III.4C.2, (4C.2) of `main.tex`. A multiple of the two
opposite angular variances bounds the negative part. Adding
twice this bound gives a summable majorant for the absolute value.
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- Exchange summation with integration, including integrability of every term. -/
theorem self_aw_diagonal_exchange {ν : Measure ℝ} {T N : ℕ → ℝ → ℝ} {m : ℝ → ℝ}
    (hi : Integrable (fun z => ∑' n, T n z) ν) (hm : Integrable m ν)
    (ht : ∀ n, AEStronglyMeasurable (T n) ν)
    (hs : ∀ᵐ z ∂ν, Summable (fun n => T n z) ∧ HasSum (fun n => N n z) (m z) ∧
      ∀ n, 0 ≤ N n z ∧ 0 ≤ T n z + N n z) :
    (∀ n, Integrable (T n) ν) ∧
      HasSum (fun n => ∫ z, T n z ∂ν) (∫ z, ∑' n, T n z ∂ν) := by
  let B := fun n z => T n z + 2 * N n z
  have hb : ∀ᵐ z ∂ν, HasSum (fun n => B n z) ((∑' n, T n z) + 2 * m z) ∧
      ∀ n, ‖T n z‖ ≤ B n z := by
    filter_upwards [hs] with z hz
    refine ⟨hz.1.hasSum.add (hz.2.1.mul_left 2), fun n => ?_⟩
    obtain ⟨h₁, h₂⟩ := hz.2.2 n
    rw [Real.norm_eq_abs, abs_le]
    unfold B
    constructor <;> linarith only [h₁, h₂]
  have iB : Integrable (fun z => ∑' n, B n z) ν := by
    refine (hi.add (hm.const_mul 2)).congr ?_
    filter_upwards [hb] with z hz
    exact hz.1.tsum_eq.symm
  constructor
  · intro n
    refine iB.mono' (ht n) ?_
    filter_upwards [hb] with z hz
    exact (hz.2 n).trans (hz.1.summable.le_tsum n
      (fun i _ => (norm_nonneg _).trans (hz.2 i)))
  · refine hasSum_integral_of_dominated_convergence (F := T) B ht ?_ ?_ iB ?_
    · exact fun n => hb.mono (fun _ h => h.2 n)
    · exact hb.mono (fun _ h => h.1.summable)
    · exact hs.mono (fun _ h => h.1.hasSum)

end HarmonicMap
