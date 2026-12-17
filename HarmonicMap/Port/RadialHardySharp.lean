/-
Ported (statement copied verbatim, namespace changed from `TauCeti` to `HarmonicMap`) from
TauCetiProject/TauCeti, commit 0cbc0c7478bfe63a61e0380dde483d6e9017c1c2,
file TauCeti/Analysis/Calculus/Hardy/Radial/Sharp.lean, theorem
`exists_smooth_radialHardy_weighted_lt` (line 126). Authors: The Tau Ceti contributors.
License: Apache-2.0. Port unit: that theorem, its private `radialLogProfile` helpers,
`radialHardy_weighted_remainder` (Hardy/Radial/Basic.lean) and `integral_deriv_sq_comp_div`
(TauCeti/MeasureTheory/Integral/Dilation.lean). TauCeti pins a newer Mathlib; the proof was
adapted to our pin (Lean v4.36.0, Mathlib fc4f59e5).
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Sharpness of the weighted radial Hardy inequality (port)

For `m : ℕ` and `c > ((m + 1) / 2)²` there is a smooth compactly supported profile vanishing near
`0` with `∫ r^(m+2) f'² < c ∫ r^m f²` (log substitution `r = eˣ`, dilated bump).
The inequality itself, with the constant `((m + 1) / 2)²`, is `radialHardy_weighted_le`; it is not
part of the port.
-/

open MeasureTheory Set Filter Function
open scoped ContDiff Topology

@[expose] public section

namespace HarmonicMap

/-
The private helpers below are ported (with adaptation to our Mathlib pin) from
TauCetiProject/TauCeti, commit 0cbc0c7478bfe63a61e0380dde483d6e9017c1c2.
Authors: The Tau Ceti contributors. License: Apache-2.0.
Source files: TauCeti/Analysis/Calculus/Hardy/Radial/Basic.lean,
TauCeti/MeasureTheory/Integral/Dilation.lean, and
TauCeti/Analysis/Calculus/Hardy/Radial/Sharp.lean.
-/

/-- The cross term `r^(m+1) f f'` of the weighted Hardy remainder is integrable. -/
private theorem integral_radial_hardy_cross_integrable {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (m : ℕ) :
    Integrable (fun r : ℝ ↦ r ^ (m + 1) * f r * deriv f r) := by
  refine (((continuous_id.pow (m + 1)).mul hf.continuous).mul
    (hf.continuous_deriv le_rfl)).integrable_of_hasCompactSupport ?_
  exact hfc.deriv.mul_left (f := fun r : ℝ ↦ r ^ (m + 1) * f r)

/-- Integration by parts for the cross term: the boundary at `0` vanishes because the power is
`m + 1`. -/
private theorem integral_radial_hardy_cross {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (m : ℕ) :
    (m + 1 : ℝ) * (∫ r in Ioi (0 : ℝ), r ^ m * f r ^ 2) +
      2 * (∫ r in Ioi (0 : ℝ), r ^ (m + 1) * f r * deriv f r) = 0 := by
  have hD : ∀ r : ℝ, deriv (fun x ↦ x ^ (m + 1) * f x ^ 2) r =
      (m + 1 : ℝ) * (r ^ m * f r ^ 2) + 2 * (r ^ (m + 1) * f r * deriv f r) := by
    intro r
    have hd := ((hasDerivAt_id r).pow (m + 1)).mul
      (((hf.differentiable one_ne_zero r).hasDerivAt).pow 2)
    refine hd.deriv.trans ?_
    simp only [Pi.pow_apply, id_eq, Nat.cast_succ, Nat.add_sub_cancel]
    ring
  have hc : ContDiff ℝ 1 (fun x ↦ x ^ (m + 1) * f x ^ 2) :=
    (contDiff_id.pow _).mul (hf.pow _)
  have hsqSupport : HasCompactSupport (fun r ↦ f r ^ 2) :=
    hfc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
  have hs : HasCompactSupport (fun x ↦ x ^ (m + 1) * f x ^ 2) :=
    hsqSupport.mul_left (f := fun r : ℝ ↦ r ^ (m + 1))
  have hiA : Integrable (fun r ↦ r ^ m * f r ^ 2) :=
    ((continuous_id.pow m).mul (hf.continuous.pow 2)).integrable_of_hasCompactSupport
      (hsqSupport.mul_left (f := fun r : ℝ ↦ r ^ m))
  have hiB : Integrable (fun r ↦ r ^ (m + 1) * f r * deriv f r) :=
    integral_radial_hardy_cross_integrable hf hfc m
  have h := hs.integral_Ioi_deriv_eq hc 0
  simp_rw [hD] at h
  rw [integral_add (hiA.integrableOn.const_mul _) (hiB.integrableOn.const_mul _),
    integral_const_mul, integral_const_mul] at h
  simpa using h

/-- The difference between the two weighted Hardy energies is the integral of the completed
square. The boundary at zero disappears because the differentiated power is `m + 1`. -/
private theorem radialHardy_weighted_remainder {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (m : ℕ) :
    (∫ r in Ioi (0 : ℝ), r ^ (m + 2) * deriv f r ^ 2) -
      ((m + 1 : ℝ) / 2) ^ 2 * (∫ r in Ioi (0 : ℝ), r ^ m * f r ^ 2) =
      ∫ r in Ioi (0 : ℝ), r ^ m * (r * deriv f r + ((m + 1 : ℝ) / 2) * f r) ^ 2 := by
  let a : ℝ := (m + 1 : ℝ) / 2
  let A := fun r : ℝ ↦ r ^ m * f r ^ 2
  let B := fun r : ℝ ↦ r ^ (m + 1) * f r * deriv f r
  let D := fun r : ℝ ↦ r ^ (m + 2) * deriv f r ^ 2
  have hfd := hf.continuous_deriv le_rfl
  have hsqSupport : HasCompactSupport (fun r ↦ f r ^ 2) :=
    hfc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
  have hderivSqSupport : HasCompactSupport (fun r ↦ deriv f r ^ 2) :=
    hfc.deriv.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
  have hiA : Integrable A := ((continuous_id.pow m).mul (hf.continuous.pow 2)
    ).integrable_of_hasCompactSupport (hsqSupport.mul_left (f := fun r : ℝ ↦ r ^ m))
  have hiB : Integrable B := integral_radial_hardy_cross_integrable hf hfc m
  have hiD : Integrable D := ((continuous_id.pow (m + 2)).mul (hfd.pow 2)
    ).integrable_of_hasCompactSupport (hderivSqSupport.mul_left (f := fun r : ℝ ↦ r ^ (m + 2)))
  have hsq (r : ℝ) :
      r ^ m * (r * deriv f r + a * f r) ^ 2 = (D r + (2 * a) * B r) + a ^ 2 * A r := by
    dsimp only [A, B, D]
    rw [pow_add r m 2, pow_succ]
    ring
  have hlin : (∫ r in Ioi (0 : ℝ), (D r + (2 * a) * B r) + a ^ 2 * A r) =
      (∫ r in Ioi (0 : ℝ), D r + (2 * a) * B r) +
        ∫ r in Ioi (0 : ℝ), a ^ 2 * A r :=
    integral_add (hiD.integrableOn.add (hiB.integrableOn.const_mul (2 * a)))
      (hiA.integrableOn.const_mul (a ^ 2))
  have hadd : (∫ r in Ioi (0 : ℝ), D r + (2 * a) * B r) =
      (∫ r in Ioi (0 : ℝ), D r) + ∫ r in Ioi (0 : ℝ), (2 * a) * B r :=
    integral_add hiD.integrableOn (hiB.integrableOn.const_mul (2 * a))
  have hcross : (2 * a) * (∫ r in Ioi (0 : ℝ), A r) +
      2 * (∫ r in Ioi (0 : ℝ), B r) = 0 := by
    have ha : 2 * a = (m + 1 : ℝ) := by
      dsimp only [a]
      ring
    rw [ha]
    exact integral_radial_hardy_cross hf hfc m
  have hcancel := congrArg (fun x : ℝ ↦ a * x) hcross
  -- Fold the names of the two integrands and the coefficient before expanding the square.
  change (∫ r in Ioi (0 : ℝ), D r) - a ^ 2 * (∫ r in Ioi (0 : ℝ), A r) =
    ∫ r in Ioi (0 : ℝ), r ^ m * (r * deriv f r + a * f r) ^ 2
  simp_rw [hsq]
  rw [hlin, hadd, integral_const_mul, integral_const_mul]
  linear_combination -hcancel

/-- Dilation of the argument of a real function by a positive factor `L⁻¹` rescales its squared
derivative integral by the same factor. -/
private theorem integral_deriv_sq_comp_div (φ : ℝ → ℝ) {L : ℝ} (hLp : 0 < L) :
    (∫ x, deriv (fun y ↦ φ (y / L)) x ^ 2) = (∫ x, deriv φ x ^ 2) / L := by
  have hp (x : ℝ) :
      deriv (fun y ↦ φ (y / L)) x ^ 2 = L⁻¹ ^ 2 * deriv φ (x / L) ^ 2 := by
    simp only [div_eq_inv_mul, deriv_comp_mul_left, smul_eq_mul, mul_pow]
  simp_rw [hp]
  rw [integral_const_mul, Measure.integral_comp_div (fun y ↦ deriv φ y ^ 2) L,
    abs_of_pos hLp, smul_eq_mul]
  field_simp

/-- The critical radial profile `r^(-a) g(log r)`, extended by `0` at `r ≤ 0`. -/
private noncomputable def radialLogProfile (a : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then r ^ (-a) * g (Real.log r) else 0

/-- The weighted radial Hardy inequality: `((m + 1) / 2)² ∫₀^∞ r^m f² ≤ ∫₀^∞ r^(m + 2) f'²` for a
compactly supported `f` of class `C¹`. Immediate from the remainder identity above (this corollary
is ours, not part of the port). -/
theorem radialHardy_weighted_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (m : ℕ) :
    ((m + 1 : ℝ) / 2) ^ 2 * ∫ r in Ioi (0 : ℝ), r ^ m * f r ^ 2
      ≤ ∫ r in Ioi (0 : ℝ), r ^ (m + 2) * deriv f r ^ 2 := by
  have h1 := radialHardy_weighted_remainder hf hfc m
  have h2 : 0 ≤ ∫ r in Ioi (0 : ℝ), r ^ m * (r * deriv f r + ((m + 1 : ℝ) / 2) * f r) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (pow_nonneg (le_of_lt hr) m) (sq_nonneg _)
  linarith

private theorem radialLogProfile_eventuallyEq (a : ℝ) (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    radialLogProfile a g =ᶠ[𝓝 r] fun x ↦ x ^ (-a) * g (Real.log x) := by
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact ite_eq_left hx

private theorem radialLogProfile_regular {k : ℕ∞ω} {a : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ k g)
    (hgc : HasCompactSupport g) :
    ContDiff ℝ k (radialLogProfile a g) ∧ HasCompactSupport (radialLogProfile a g) ∧
      ∃ ε > 0, EqOn (radialLogProfile a g) 0 (Iio ε) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hgc.isCompact.isBounded
  have hz {r : ℝ} (hr : 0 < r) (hout : Real.log r ∉ Metric.closedBall (0 : ℝ) R) :
      radialLogProfile a g r = 0 := by
    have h := notMem_support.mp (fun hs ↦ hout (hR (subset_tsupport _ hs)))
    simp [radialLogProfile, hr, h]
  have hlo {r : ℝ} (hr : r < Real.exp (-R - 1)) : radialLogProfile a g r = 0 := by
    by_cases hp : 0 < r
    · apply hz hp
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have h := Real.log_lt_log hp hr
      rw [Real.log_exp] at h
      exact fun hh ↦ by linarith [neg_le_abs (Real.log r)]
    · simp [radialLogProfile, hp]
  have hhi {r : ℝ} (hr : Real.exp (R + 1) < r) : radialLogProfile a g r = 0 := by
    have hp := (Real.exp_pos _).trans hr
    apply hz hp
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    have h := Real.log_lt_log (Real.exp_pos _) hr
    rw [Real.log_exp] at h
    exact fun hh ↦ by linarith [le_abs_self (Real.log r)]
  refine ⟨contDiff_iff_contDiffAt.mpr fun r ↦ ?_, ?_,
    ⟨Real.exp (-R - 1), Real.exp_pos _, fun _ h ↦ hlo h⟩⟩
  · by_cases hp : 0 < r
    · exact ((Real.contDiffAt_rpow_const_of_ne hp.ne').mul
        (hg.contDiffAt.comp r (Real.contDiffAt_log.mpr hp.ne'))).congr_of_eventuallyEq
          (radialLogProfile_eventuallyEq a g hp)
    · have hr := (not_lt.mp hp).trans_lt (Real.exp_pos (-R - 1))
      have hz₀ : ContDiffAt ℝ k (fun _ : ℝ ↦ (0 : ℝ)) r := contDiffAt_const
      apply hz₀.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hr] with x hx
      exact hlo hx
  · refine (isCompact_Icc (a := Real.exp (-R - 1)) (b := Real.exp (R + 1))).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal ?_ isClosed_Icc)
    intro r hr
    exact ⟨le_of_not_gt (fun h ↦ hr (hlo h)), le_of_not_gt (fun h ↦ hr (hhi h))⟩

private theorem radialLogProfile_deriv_add {a : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {r : ℝ} (hr : 0 < r) :
    r * deriv (radialLogProfile a g) r + a * radialLogProfile a g r =
      r ^ (-a) * deriv g (Real.log r) := by
  have h := ((Real.hasDerivAt_rpow_const (p := -a) (Or.inl hr.ne')).mul
    ((hg.differentiable one_ne_zero (Real.log r)).hasDerivAt.comp r
      (Real.hasDerivAt_log hr.ne'))).congr_of_eventuallyEq (radialLogProfile_eventuallyEq a g hr)
  simp only [Function.comp_apply] at h
  rw [h.deriv, radialLogProfile, ite_eq_left hr, Real.rpow_sub_one hr.ne']
  field_simp
  ring

private theorem radialLogProfile_integral_sq (m : ℕ) (g : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), r ^ m * radialLogProfile ((m + 1 : ℝ) / 2) g r ^ 2) =
      ∫ x, g x ^ 2 := by
  let a : ℝ := (m + 1 : ℝ) / 2
  rw [← integral_comp_exp]
  apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [radialLogProfile, Real.exp_pos, ite_true, Real.log_exp, smul_eq_mul, mul_pow]
  have hm : Real.exp x * Real.exp x ^ m * (Real.exp x ^ (-a)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast (Real.exp x) m, ← Real.exp_mul x (m : ℝ),
      ← Real.exp_mul x (-a), ← Real.rpow_natCast (Real.exp (x * -a)) 2,
      ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    dsimp only [a]
    ring
  -- Identify the positive radial powers using the critical exponent a.
  change Real.exp x * (Real.exp x ^ m * ((Real.exp x ^ (-a)) ^ 2 * g x ^ 2)) = g x ^ 2
  rw [← mul_assoc, ← mul_assoc, hm, one_mul]

private theorem radialLogProfile_remainder (m : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ r in Ioi (0 : ℝ), r ^ m *
      (r * deriv (radialLogProfile ((m + 1 : ℝ) / 2) g) r +
        ((m + 1 : ℝ) / 2) * radialLogProfile ((m + 1 : ℝ) / 2) g r) ^ 2) =
      ∫ x, deriv g x ^ 2 := by
  rw [← radialLogProfile_integral_sq m (deriv g)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  let a : ℝ := (m + 1 : ℝ) / 2
  -- Expose the completed-square integrands before applying the derivative identity.
  change r ^ m * (r * deriv (radialLogProfile a g) r + a * radialLogProfile a g r) ^ 2 =
    r ^ m * radialLogProfile a (deriv g) r ^ 2
  rw [radialLogProfile_deriv_add (a := a) hg hr', radialLogProfile, ite_eq_left hr']

/-- Sharpness of the weighted radial Hardy constant `((m + 1) / 2)²` (TauCeti). -/
theorem exists_smooth_radialHardy_weighted_lt {m : ℕ} {c : ℝ} (hc : ((m + 1 : ℝ) / 2) ^ 2 < c) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∃ ε > 0, EqOn f 0 (Iio ε)) ∧
      (∫ r in Ioi (0 : ℝ), r ^ (m + 2) * deriv f r ^ 2) <
        c * ∫ r in Ioi (0 : ℝ), r ^ m * f r ^ 2 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  let M : ℝ := ∫ x, φ x ^ 2
  let E : ℝ := ∫ x, deriv φ x ^ 2
  have hM : 0 < M := by
    have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (by simp [φ])
    have hφc : HasCompactSupport (fun x ↦ φ x ^ 2) :=
      φ.hasCompactSupport.comp_left (g := fun x : ℝ ↦ x ^ 2) (by simp)
    exact ((hφ.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := 0) hφc (fun _ ↦ sq_nonneg _) (by simp [hφ0]))
  let a : ℝ := (m + 1 : ℝ) / 2
  have hgap : 0 < (c - a ^ 2) * M := mul_pos (sub_pos.mpr hc) hM
  obtain ⟨L, hL⟩ := exists_gt (max 1 (E / ((c - a ^ 2) * M)))
  have hL₁ : 1 < L := (le_max_left _ _).trans_lt hL
  have hLp : 0 < L := zero_lt_one.trans hL₁
  have hsmall : E / L < (c - a ^ 2) * (L * M) := by
    have hEL : E < L * ((c - a ^ 2) * M) :=
      (div_lt_iff₀ hgap).mp ((le_max_right _ _).trans_lt hL)
    have hLL : L * ((c - a ^ 2) * M) ≤ L * (L * ((c - a ^ 2) * M)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hgap.le hL₁.le) hLp.le
    apply (div_lt_iff₀ hLp).mpr
    convert hEL.trans_le hLL using 1
    ring
  let g := fun x : ℝ ↦ φ (x / L)
  have hg : ContDiff ℝ ∞ g := hφ.comp (contDiff_id.div_const _)
  have hgc : HasCompactSupport g := by
    simpa only [g, div_eq_inv_mul, smul_eq_mul] using
      (φ.hasCompactSupport.comp_smul (inv_ne_zero hLp.ne'))
  obtain ⟨hf, hfc, haway⟩ := radialLogProfile_regular (a := a) hg hgc
  have hgM : ∫ x, g x ^ 2 = L * M := by
    simpa only [g, M, abs_of_pos hLp, smul_eq_mul] using
      Measure.integral_comp_div (fun x ↦ φ x ^ 2) L
  have hgE := integral_deriv_sq_comp_div φ hLp
  refine ⟨radialLogProfile a g, hf, hfc, haway, ?_⟩
  have hrem := radialHardy_weighted_remainder (hf.of_le (by simp)) hfc m
  rw [radialLogProfile_remainder m (hg.of_le (by simp)), hgE,
    radialLogProfile_integral_sq m g, hgM] at hrem
  rw [radialLogProfile_integral_sq m g, hgM]
  dsimp only [a] at hsmall ⊢
  linarith

end HarmonicMap
