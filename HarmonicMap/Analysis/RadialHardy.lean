module

public import HarmonicMap.Defs.Link
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import HarmonicMap.Port.RadialHardySharp

/-!
# Sharpness of the radial Hardy constant

For every `d` and every `c > h = (d - 1)² / 4` there is a smooth, compactly supported profile `η`
vanishing near `0` whose radial Hardy quotient `∫ r^d η'² / ∫ r^{d-2} η²` is below `c`
(`main.tex` `pr:link`, lines 267–271). The weight `r^{d-2}` is written `r ^ d * (r ^ 2)⁻¹` so that
the statement makes sense for every natural `d`.
-/

open MeasureTheory
open scoped ContDiff
open Set Filter Function
open scoped Topology

@[expose] public section

namespace HarmonicMap

/-
The private helpers `lowProfile`, `lowProfile_eventuallyEq`, `lowProfile_regular`,
`lowProfile_deriv_add` and `integral_deriv_sq_comp_div` below are ported (statement and proof
copied with adaptation to our Mathlib pin, Lean v4.36.0, Mathlib fc4f59e5) from
TauCetiProject/TauCeti, commit 0cbc0c7478bfe63a61e0380dde483d6e9017c1c2
(https://github.com/TauCetiProject/TauCeti). Authors: The Tau Ceti contributors.
License: Apache-2.0. Source files: TauCeti/Analysis/Calculus/Hardy/Radial/Basic.lean,
TauCeti/MeasureTheory/Integral/Dilation.lean and
TauCeti/Analysis/Calculus/Hardy/Radial/Sharp.lean (the `radialLogProfile` family, renamed).
-/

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
private noncomputable def lowProfile (a : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then r ^ (-a) * g (Real.log r) else 0

private theorem lowProfile_eventuallyEq (a : ℝ) (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    lowProfile a g =ᶠ[𝓝 r] fun x ↦ x ^ (-a) * g (Real.log x) := by
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact ite_eq_left hx

private theorem lowProfile_regular {k : ℕ∞ω} {a : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ k g)
    (hgc : HasCompactSupport g) :
    ContDiff ℝ k (lowProfile a g) ∧ HasCompactSupport (lowProfile a g) ∧
      ∃ ε > 0, EqOn (lowProfile a g) 0 (Iio ε) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hgc.isCompact.isBounded
  have hz {r : ℝ} (hr : 0 < r) (hout : Real.log r ∉ Metric.closedBall (0 : ℝ) R) :
      lowProfile a g r = 0 := by
    have h := notMem_support.mp (fun hs ↦ hout (hR (subset_tsupport _ hs)))
    simp [lowProfile, hr, h]
  have hlo {r : ℝ} (hr : r < Real.exp (-R - 1)) : lowProfile a g r = 0 := by
    by_cases hp : 0 < r
    · apply hz hp
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have h := Real.log_lt_log hp hr
      rw [Real.log_exp] at h
      exact fun hh ↦ by linarith [neg_le_abs (Real.log r)]
    · simp [lowProfile, hp]
  have hhi {r : ℝ} (hr : Real.exp (R + 1) < r) : lowProfile a g r = 0 := by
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
          (lowProfile_eventuallyEq a g hp)
    · have hr := (not_lt.mp hp).trans_lt (Real.exp_pos (-R - 1))
      have hz₀ : ContDiffAt ℝ k (fun _ : ℝ ↦ (0 : ℝ)) r := contDiffAt_const
      apply hz₀.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hr] with x hx
      exact hlo hx
  · refine (isCompact_Icc (a := Real.exp (-R - 1)) (b := Real.exp (R + 1))).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal ?_ isClosed_Icc)
    intro r hr
    exact ⟨le_of_not_gt (fun h ↦ hr (hlo h)), le_of_not_gt (fun h ↦ hr (hhi h))⟩

private theorem lowProfile_deriv_add {a : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {r : ℝ} (hr : 0 < r) :
    r * deriv (lowProfile a g) r + a * lowProfile a g r =
      r ^ (-a) * deriv g (Real.log r) := by
  have h := ((Real.hasDerivAt_rpow_const (p := -a) (Or.inl hr.ne')).mul
    ((hg.differentiable one_ne_zero (Real.log r)).hasDerivAt.comp r
      (Real.hasDerivAt_log hr.ne'))).congr_of_eventuallyEq (lowProfile_eventuallyEq a g hr)
  simp only [Function.comp_apply] at h
  rw [h.deriv, lowProfile, ite_eq_left hr, Real.rpow_sub_one hr.ne']
  field_simp
  ring

-- `hd : d < 2` is part of the frozen interface (the general sibling uses it to select this case);
-- the log-substitution construction below is dimension-general and does not consume it.
set_option linter.unusedVariables false in
/-- Sharpness of the radial Hardy constant in the low dimensions `d ∈ {0, 1}`, where the mass
weight `r^{d-2}` is a negative power (log substitution `r = eᵗ`, `main.tex` line 267). -/
theorem exists_radialHardy_sharp_of_lt_two (d : ℕ) (hd : d < 2) {c : ℝ} (hc : hShift d < c) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∃ ε > 0, Set.EqOn η 0 (Set.Iio ε)) ∧
      0 < (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2) ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ d * deriv η r ^ 2) <
        c * ∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2 := by
  -- Critical exponent `a = (d - 1)/2`, with `a² = hShift d`.
  set a : ℝ := ((d : ℝ) - 1) / 2 with ha_def
  have h2a : 2 * a = (d : ℝ) - 1 := by rw [ha_def]; ring
  have ha2 : a ^ 2 = hShift d := by rw [ha_def, hShift]; ring
  -- Pointwise weight identity: on `Ioi 0`, `r^d (r²)⁻¹ (r^(-a))² = r⁻¹`.
  have key_pt : ∀ {r : ℝ}, 0 < r → r ^ d * (r ^ 2)⁻¹ * (r ^ (-a)) ^ 2 = r⁻¹ := by
    intro r hr
    have e1 : (r ^ (-a)) ^ 2 = r ^ (-a + -a) := by
      rw [pow_two, ← Real.rpow_add hr]
    have e2 : r ^ d * (r ^ 2)⁻¹ = r ^ ((d : ℝ) - 2) := by
      rw [← Real.rpow_natCast r d, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le,
        ← Real.rpow_add hr]
      congr 1
    rw [e1, e2, ← Real.rpow_add hr,
      show ((d : ℝ) - 2 + (-a + -a)) = (-1 : ℝ) from by linarith, Real.rpow_neg_one]
  -- Base bump profile and its energy/mass constants.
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
  have hca2 : 0 < c - a ^ 2 := by rw [ha2]; linarith
  have hgap : 0 < (c - a ^ 2) * M := mul_pos hca2 hM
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
  -- Dilated bump `g = φ(·/L)`.
  let g := fun x : ℝ ↦ φ (x / L)
  have hg : ContDiff ℝ ∞ g := hφ.comp (contDiff_id.div_const _)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hgc : HasCompactSupport g := by
    simpa only [g, div_eq_inv_mul, smul_eq_mul] using
      (φ.hasCompactSupport.comp_smul (inv_ne_zero hLp.ne'))
  obtain ⟨hηsmooth, hηsupp, hηaway⟩ := lowProfile_regular (a := a) hg hgc
  have hgM : ∫ x, g x ^ 2 = L * M := by
    simpa only [g, M, abs_of_pos hLp, smul_eq_mul] using
      Measure.integral_comp_div (fun x ↦ φ x ^ 2) L
  have hgE : (∫ x, deriv g x ^ 2) = E / L := by
    simpa only [g, E] using integral_deriv_sq_comp_div φ hLp
  -- Mass integral reduces, via the log substitution, to `∫ g²`.
  have hmass : (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * lowProfile a g r ^ 2)
      = ∫ x, g x ^ 2 := by
    have step : (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * lowProfile a g r ^ 2)
        = ∫ r in Set.Ioi (0 : ℝ), r⁻¹ • g (Real.log r) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      have hr0 : (0 : ℝ) < r := hr
      rw [smul_eq_mul]
      have hlp : lowProfile a g r = r ^ (-a) * g (Real.log r) := by
        simp only [lowProfile, ite_eq_left hr0]
      rw [hlp, mul_pow, ← mul_assoc, key_pt hr0]
    rw [step]
    exact integral_comp_log_Ioi_zero (fun t => g t ^ 2)
  -- Energy integral reduces, via the log substitution, to `∫ (g' - a g)²`.
  have henergy : (∫ r in Set.Ioi (0 : ℝ), r ^ d * deriv (lowProfile a g) r ^ 2)
      = ∫ x, (deriv g x - a * g x) ^ 2 := by
    have step : (∫ r in Set.Ioi (0 : ℝ), r ^ d * deriv (lowProfile a g) r ^ 2)
        = ∫ r in Set.Ioi (0 : ℝ),
            r⁻¹ • (deriv g (Real.log r) - a * g (Real.log r)) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      have hr0 : (0 : ℝ) < r := hr
      have hr' : r ≠ 0 := hr0.ne'
      rw [smul_eq_mul]
      have hlp : lowProfile a g r = r ^ (-a) * g (Real.log r) := by
        simp only [lowProfile, ite_eq_left hr0]
      have hrd : r * deriv (lowProfile a g) r
          = r ^ (-a) * (deriv g (Real.log r) - a * g (Real.log r)) := by
        have h1 := lowProfile_deriv_add (a := a) (g := g) hg1 hr0
        rw [hlp] at h1
        linear_combination h1
      have hrr : (r ^ 2)⁻¹ * r ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hr')
      have hrdsq : (r * deriv (lowProfile a g) r) ^ 2
          = (r ^ (-a)) ^ 2 * (deriv g (Real.log r) - a * g (Real.log r)) ^ 2 := by
        rw [hrd, mul_pow]
      calc r ^ d * deriv (lowProfile a g) r ^ 2
          = r ^ d * ((r ^ 2)⁻¹ * r ^ 2) * deriv (lowProfile a g) r ^ 2 := by
            rw [hrr, mul_one]
        _ = r ^ d * (r ^ 2)⁻¹ * (r * deriv (lowProfile a g) r) ^ 2 := by
            rw [mul_pow]; ring
        _ = r ^ d * (r ^ 2)⁻¹ * ((r ^ (-a)) ^ 2
              * (deriv g (Real.log r) - a * g (Real.log r)) ^ 2) := by rw [hrdsq]
        _ = (r ^ d * (r ^ 2)⁻¹ * (r ^ (-a)) ^ 2)
              * (deriv g (Real.log r) - a * g (Real.log r)) ^ 2 := by ring
        _ = r⁻¹ * (deriv g (Real.log r) - a * g (Real.log r)) ^ 2 := by rw [key_pt hr0]
    rw [step]
    exact integral_comp_log_Ioi_zero (fun t => (deriv g t - a * g t) ^ 2)
  -- The cross term `∫ g g'` vanishes.
  have hGC : ContDiff ℝ 1 (fun y => g y ^ 2) := (hg.pow 2).of_le (by simp)
  have hGS : HasCompactSupport (fun y => g y ^ 2) :=
    hgc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hpt : ∀ x, deriv (fun y => g y ^ 2) x = 2 * (g x * deriv g x) := by
    intro x
    have hdx : HasDerivAt g (deriv g x) x := (hg1.differentiable one_ne_zero x).hasDerivAt
    rw [(hdx.fun_pow 2).deriv]
    push_cast
    ring
  have hi : Integrable (fun x => deriv (fun y => g y ^ 2) x) :=
    (hGC.continuous_deriv (by simp)).integrable_of_hasCompactSupport hGS.deriv
  have h0 : (∫ x, deriv (fun y => g y ^ 2) x) = 0 := by
    rw [← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hi, compl_Iic,
      hGS.integral_Iic_deriv_eq hGC 0, hGS.integral_Ioi_deriv_eq hGC 0]
    ring
  have hcross : (∫ x, g x * deriv g x) = 0 := by
    calc (∫ x, g x * deriv g x)
        = ∫ x, (1 / 2 : ℝ) * deriv (fun y => g y ^ 2) x := by
          apply integral_congr_ae
          filter_upwards with x
          rw [hpt x]; ring
      _ = (1 / 2 : ℝ) * ∫ x, deriv (fun y => g y ^ 2) x := integral_const_mul _ _
      _ = 0 := by rw [h0]; ring
  -- Integrability for the expansion of the energy integrand.
  have hcont_dg : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hint_dg2 : Integrable (fun x => deriv g x ^ 2) :=
    ((continuous_pow 2).comp hcont_dg).integrable_of_hasCompactSupport
      (hgc.deriv.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  have hint_g2 : Integrable (fun x => g x ^ 2) :=
    ((continuous_pow 2).comp hg.continuous).integrable_of_hasCompactSupport
      (hgc.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  have hint_cross : Integrable (fun x => g x * deriv g x) :=
    (hg.continuous.mul hcont_dg).integrable_of_hasCompactSupport (hgc.deriv.mul_left (f := g))
  have henergy2 : (∫ x, (deriv g x - a * g x) ^ 2) = E / L + a ^ 2 * (L * M) := by
    have hsq : ∀ x, (deriv g x - a * g x) ^ 2
        = (deriv g x ^ 2 + (-(2 * a)) * (g x * deriv g x)) + a ^ 2 * g x ^ 2 := by
      intro x; ring
    -- Split the integral of the expanded square via term-mode identities (defeq-checked),
    -- then rewrite; a direct `rw [integral_add …]` would fail on the `Pi.add` mismatch.
    have hlin : (∫ x, (deriv g x ^ 2 + (-(2 * a)) * (g x * deriv g x)) + a ^ 2 * g x ^ 2)
        = (∫ x, deriv g x ^ 2 + (-(2 * a)) * (g x * deriv g x)) + ∫ x, a ^ 2 * g x ^ 2 :=
      integral_add (hint_dg2.add (hint_cross.const_mul (-(2 * a)))) (hint_g2.const_mul (a ^ 2))
    have hadd : (∫ x, deriv g x ^ 2 + (-(2 * a)) * (g x * deriv g x))
        = (∫ x, deriv g x ^ 2) + ∫ x, (-(2 * a)) * (g x * deriv g x) :=
      integral_add hint_dg2 (hint_cross.const_mul (-(2 * a)))
    simp_rw [hsq]
    rw [hlin, hadd, integral_const_mul, integral_const_mul, hgE, hgM, hcross]
    ring
  -- Assemble.
  refine ⟨lowProfile a g, hηsmooth, hηsupp, hηaway, ?_, ?_⟩
  · rw [hmass, hgM]
    exact mul_pos hLp hM
  · rw [henergy, hmass, henergy2, hgM]
    have hexp : (c - a ^ 2) * (L * M) = c * (L * M) - a ^ 2 * (L * M) := by ring
    linarith [hsmall, hexp]

/-- Sharpness of the radial Hardy constant `hShift d = (d - 1)² / 4`, for every `d`. -/
theorem exists_radialHardy_sharp (d : ℕ) {c : ℝ} (hc : hShift d < c) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∃ ε > 0, Set.EqOn η 0 (Set.Iio ε)) ∧
      0 < (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2) ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ d * deriv η r ^ 2) <
        c * ∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2 := by
  -- Low dimensions `d ∈ {0, 1}` use the dedicated leaf; for `2 ≤ d` we port the weighted
  -- sharpness result at `m = d - 2`, where `((m + 1) / 2)² = hShift d` and, on `Ioi 0`,
  -- `r ^ d * (r ^ 2)⁻¹ = r ^ (d - 2)` and `r ^ (d - 2 + 2) = r ^ d`.
  rcases Nat.lt_or_ge d 2 with hd | hle
  · exact exists_radialHardy_sharp_of_lt_two d hd hc
  · -- The weighted constant `((d - 2 + 1) / 2)²` equals `hShift d`.
    have hconst : ((((d - 2 : ℕ) : ℝ) + 1) / 2) ^ 2 = hShift d := by
      rw [hShift, Nat.cast_sub hle]; push_cast; ring
    have hc' : ((((d - 2 : ℕ) : ℝ) + 1) / 2) ^ 2 < c := by rw [hconst]; exact hc
    obtain ⟨f, hf_smooth, hf_supp, hf_eqon, hf_lt⟩ :=
      exists_smooth_radialHardy_weighted_lt (m := d - 2) hc'
    -- The child's mass `∫ r^(d-2) f²` equals the node's mass `∫ r^d (r²)⁻¹ f²` on `Ioi 0`.
    have hmass : (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * f r ^ 2)
        = ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 2) * f r ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro r hr
      have hr0 : (0 : ℝ) < r := hr
      have hr2 : (r : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hr0)
      have key : r ^ d * (r ^ 2)⁻¹ = r ^ (d - 2) := by
        have h2 : r ^ d = r ^ (d - 2) * r ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [h2, mul_assoc, mul_inv_cancel₀ hr2, mul_one]
      change r ^ d * (r ^ 2)⁻¹ * f r ^ 2 = r ^ (d - 2) * f r ^ 2
      rw [key]
    -- Rewrite the child inequality into the node's form.
    rw [Nat.sub_add_cancel hle, ← hmass] at hf_lt
    -- The derivative integral is nonnegative, so positivity of the mass follows.
    have hD : 0 ≤ ∫ r in Set.Ioi (0 : ℝ), r ^ d * deriv f r ^ 2 := by
      refine setIntegral_nonneg measurableSet_Ioi ?_
      intro r hr
      have hr0 : (0 : ℝ) < r := hr
      exact mul_nonneg (pow_nonneg hr0.le d) (sq_nonneg _)
    have hc0 : 0 < c := by
      have hh : (0 : ℝ) ≤ hShift d := by rw [hShift]; positivity
      exact lt_of_le_of_lt hh hc
    refine ⟨f, hf_smooth, hf_supp, hf_eqon, ?_, hf_lt⟩
    exact pos_of_mul_pos_right (lt_of_le_of_lt hD hf_lt) hc0.le

end HarmonicMap
