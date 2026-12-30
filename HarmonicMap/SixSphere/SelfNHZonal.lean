module

public import HarmonicMap.Defs.SelfMQ
public import HarmonicMap.SixSphere.SelfMYZonal
import HarmonicMap.SixSphere.SelfZonalDerivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted derivatives of the two low even modes

III.7B.5 of `main.tex`, (7B.4). Differentiate the normalized polynomials
and identify their weighted derivatives away from the poles. Continuity
then gives the values at both poles as well.
-/

public section

namespace HarmonicMap

private theorem nh_weighted (j : ℕ) {d : ℝ → ℝ} (hc : Continuous d)
    (hd : ∀ t, HasDerivAt (selfZonal j) (d t) t) :
    selfMQT j = fun t => d t * (1 - t ^ 2) := by
  have hs := (dense_compl_singleton (1 : ℝ)).inter_of_isOpen_left
    (dense_compl_singleton (-1 : ℝ)) isOpen_compl_singleton
  have hw : Continuous (selfMQT j) :=
    (continuous_const.mul (self_zonal_continuous (j - 1))).sub
      ((continuous_const.mul continuous_id).mul (self_zonal_continuous j))
  refine Continuous.ext_on hs hw (hc.mul (continuous_const.sub (continuous_id.pow 2))) ?_
  intro t ht
  have hn : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr (sq_ne_one_iff.mpr ⟨ht.1, ht.2⟩).symm
  exact (div_eq_iff hn).mp ((self_zonal_derivative j t hn).unique (hd t))

/-- The single and double quadratic factors of the weighted derivatives in (7B.4). -/
theorem self_nh_zonal (t : ℝ) :
    selfMQT 2 t = Real.sqrt (147 / 4) * (2 * t * (1 - t ^ 2)) ∧
    selfMQT 4 t = Real.sqrt (99099 / 128) * (2 * t * (1 - t ^ 2) * (2 * t ^ 2 - 6 / 11)) := by
  have hx (z : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have h₂ (z : ℝ) : HasDerivAt (selfZonal 2) (Real.sqrt (147 / 4) * (2 * z)) z := by
    rw [show selfZonal 2 = fun x => Real.sqrt (147 / 4) * (x ^ 2 - 1 / 7) from
      funext fun x => (self_my_zonal x).1]
    exact ((hx z).sub_const (1 / 7)).const_mul _
  have h₄ (z : ℝ) : HasDerivAt (selfZonal 4)
      (Real.sqrt (99099 / 128) * (2 * z * (2 * z ^ 2 - 6 / 11))) z := by
    rw [show selfZonal 4 = fun x =>
      Real.sqrt (99099 / 128) * ((x ^ 2) ^ 2 - 6 / 11 * x ^ 2 + 1 / 33) from
      funext fun x => (self_my_zonal x).2]
    have h := (((hx z).pow 2).sub ((hx z).const_mul (6 / 11 : ℝ))).add_const (1 / 33)
    refine (h.const_mul (Real.sqrt (99099 / 128))).congr_deriv ?_
    norm_num
    ring
  rw [nh_weighted 2 (by fun_prop) h₂, nh_weighted 4 (by fun_prop) h₄]
  constructor <;> ring

end HarmonicMap
