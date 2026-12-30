module

public import HarmonicMap.SixSphere.SelfEvenCoreSplit
public import HarmonicMap.Defs.SelfSphere
public import HarmonicMap.SixSphere.SelfWHZonal
import HarmonicMap.SixSphere.SelfZonalBasic
import HarmonicMap.Analysis.L2Parseval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The angular quadratic mass in the even comparison

III.2A.1 and III.4E.3 of `main.tex`. The trace-free core
of a quadratic with no mixed axial entries is what remains after
subtracting its zonal term. The normalization of that term follows
from the raising recurrence in the height variable.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem cyl_zonal_polynomial (t : ℝ) :
    selfZonalC 0 * selfZonalC 1 * selfZonal 2 t = t ^ 2 - 1 / 7 := by
  have hm : selfZonalC 0 ^ 2 = 1 / 7 := by rw [self_zonal_c_sq]; norm_num
  have h₀ := self_zonal_step 0 t
  have h₁ := self_zonal_step 1 t
  norm_num only [selfZonalLower, Nat.reduceAdd, Nat.reduceSub, zero_mul, add_zero] at h₀ h₁
  have h : selfZonal 0 t = 1 := by rw [selfZonal]
  rw [h] at h₀ h₁
  rw [mul_assoc, eq_sub_of_add_eq h₁.symm]
  linarith only [congrArg (t * ·) h₀, hm]

private theorem cyl_core_norm {V G Z : 𝓛} (hz : ‖Z‖ ^ 2 = 1)
    (ho : ⟪Z, G⟫ = 0) {c : ℝ} (h : V - G = c • Z) :
    ‖G‖ ^ 2 = ‖V‖ ^ 2 - ⟪Z, V⟫ ^ 2 := by
  have he : V = c • Z + G := sub_eq_iff_eq_add.mp h
  rw [he, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hz,
    real_inner_smul_left, ho, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hz, ho]
  ring

/-- The angular degree-two term of (RE11) is the mass left after removing degree zero. -/
theorem self_cyl_core (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0) :
    let a := e (Fin.last 6)
    selfEvenAngularMass e V =
      ∑ r, (‖V r‖ ^ 2 - (∫ ξ, selfZonal 2 ⟪(ξ : 𝔼), a⟫ * V r ξ ∂μ) ^ 2) := by
  intro a
  obtain ⟨G, hG, hg, -, hdiff, hmass⟩ := self_even_core_split e V hV hz
  obtain ⟨P, hp, hn, -, -, hd, hu, -⟩ := self_wh_zonal a (e.norm_eq_one _)
  refine hmass.symm.trans (Finset.sum_congr rfl fun r _ => ?_)
  have ho : ⟪P 2, G r⟫ = 0 := by
    have he : ⟪dirStep 6 2 a (P 1), G r⟫ = ⟪dirStep 6 1 a (G r), P 1⟫ := by
      rw [inner_dirStep_left _ _ _ (hG r), inner_dirStep_left _ _ _ (hd 1),
        ← sphereMul_symm, real_inner_comm]
    have hz' : dirStep 6 1 a (G r) = 0 := hg r
    rw [hu 1, hz', inner_zero_left, real_inner_smul_left] at he
    exact (mul_eq_zero.mp he).resolve_left (self_zonal_c_pos 1).ne'
  let c := Real.sqrt 42 * selfEvenAxis e V r * (Real.sqrt 147 / 2 * (selfZonalC 0 * selfZonalC 1))
  have he : V r - G r = c • P 2 := by
    apply Lp.ext
    filter_upwards [hdiff r, Lp.coeFn_smul c (P 2), hp 2] with ξ h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃, ← cyl_zonal_polynomial]
    unfold c a
    ring
  rw [cyl_core_norm (hn 2) ho he, inner_eq_integral_of_aeeq (P 2) (V r) (hp 2)
    Filter.EventuallyEq.rfl]

end HarmonicMap
