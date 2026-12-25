module

public import P2.Work_L2b
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# II.C.1: the sphere ↔ Laplace–variable swap

`main.tex` lines 3475–3531.  The reusable Tonelli step that turns a negative sphere moment
`∫_S W(ξ)/s^β` into a one–dimensional integral in the Laplace variable `t`, using
`1/s^β = c ∫₀^∞ t^α (1 + t s)^{-p} dt` and the sphere moment `∫_S W (1+t s)^{-p} = Mval t`.
-/

open MeasureTheory Real Filter Topology Set Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

/-- The Tonelli swap for a nonnegative sphere × `(0,∞)` integrand of the shape
`W(ξ) · t^α · (1 + t s(ξ))^{-p}` (`main.tex` line 3531). -/
theorem bridge_swap (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7)
    (W : sphere (0 : 𝔼 6) 1 → ℝ) (hWc : Continuous W) (hWnn : ∀ ξ, 0 ≤ W ξ)
    {q α : ℝ} (Mval : ℝ → ℝ)
    (hMval : ∀ t, 0 < t →
      (∫ ξ, W ξ * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q ∂(sphereMeasure (𝔼 6))) = Mval t)
    (hMint : IntegrableOn (fun t => t ^ α * Mval t) (Ioi 0)) :
    (∫ ξ, W ξ * (∫ t in Ioi (0:ℝ), t ^ α * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q)
        ∂(sphereMeasure (𝔼 6)))
      = ∫ t in Ioi (0:ℝ), t ^ α * Mval t := by
  set σ := sphereMeasure (𝔼 6) with hσ
  set ν : Measure ℝ := volume.restrict (Ioi 0) with hν
  set f : sphere (0 : 𝔼 6) 1 → ℝ → ℝ :=
    fun ξ t => W ξ * (t ^ α * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q) with hf
  have hscont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm x 1 (ξ : 𝔼 6)) :=
    (contDiff_powerForm x 1).continuous.comp continuous_subtype_val
  have hpos : ∀ (t : ℝ), 0 ≤ t → ∀ ξ : sphere (0 : 𝔼 6) 1,
      (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6) := by
    intro t ht ξ
    have hs := (powerForm_sphere_bound hx hsum ξ).1
    nlinarith [mul_nonneg ht hs]
  -- measurability of the uncurried integrand
  have hmeasset : MeasurableSet ((Set.univ : Set (sphere (0 : 𝔼 6) 1)) ×ˢ Set.Ioi (0:ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  have hcontOn : ContinuousOn (Function.uncurry f)
      ((Set.univ : Set (sphere (0 : 𝔼 6) 1)) ×ˢ Set.Ioi (0:ℝ)) := by
    have hW : ContinuousOn (fun z : sphere (0 : 𝔼 6) 1 × ℝ => W z.1)
        ((Set.univ : Set (sphere (0 : 𝔼 6) 1)) ×ˢ Set.Ioi (0:ℝ)) :=
      (hWc.comp continuous_fst).continuousOn
    have htα : ContinuousOn (fun z : sphere (0 : 𝔼 6) 1 × ℝ => z.2 ^ α)
        ((Set.univ : Set (sphere (0 : 𝔼 6) 1)) ×ˢ Set.Ioi (0:ℝ)) :=
      ContinuousOn.rpow_const continuous_snd.continuousOn
        (fun z hz => Or.inl (ne_of_gt (by exact hz.2)))
    have hbase : ContinuousOn (fun z : sphere (0 : 𝔼 6) 1 × ℝ =>
        (1 + z.2 * powerForm x 1 (z.1 : 𝔼 6)) ^ q)
        ((Set.univ : Set (sphere (0 : 𝔼 6) 1)) ×ˢ Set.Ioi (0:ℝ)) :=
      ContinuousOn.rpow_const
        ((continuous_const.add (continuous_snd.mul (hscont.comp continuous_fst))).continuousOn)
        (fun z hz => Or.inl (ne_of_gt (hpos z.2 (le_of_lt hz.2) z.1)))
    exact hW.mul (htα.mul hbase)
  have hmeas : AEStronglyMeasurable (Function.uncurry f) (σ.prod ν) := by
    rw [show σ.prod ν = (σ.prod volume).restrict
        ((Set.univ : Set (sphere (0 : 𝔼 6) 1)) ×ˢ Set.Ioi (0:ℝ)) from by
      rw [hν, ← Measure.prod_restrict, Measure.restrict_univ]]
    exact hcontOn.aestronglyMeasurable hmeasset
  -- joint integrability via `integrable_prod_iff'`
  have hint_prod : Integrable (Function.uncurry f) (σ.prod ν) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht0 : (0:ℝ) < t := ht
      have hintt : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          W ξ * (t ^ α * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q)) σ := by
        refine integrable_sphere_of_continuous 6 _ ?_
        refine hWc.mul (continuous_const.mul (Continuous.rpow_const
          (continuous_const.add (continuous_const.mul hscont)) ?_))
        intro ξ; exact Or.inl (hpos t ht0.le ξ).ne'
      exact hintt
    · have hcongr : (fun t => ∫ ξ, ‖f ξ t‖ ∂σ) =ᵐ[ν] (fun t => t ^ α * Mval t) := by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        have ht0 : (0:ℝ) < t := ht
        have htα0 : (0:ℝ) ≤ t ^ α := (Real.rpow_nonneg ht0.le α)
        have h1 : (fun ξ => ‖f ξ t‖)
            = fun ξ : sphere (0 : 𝔼 6) 1 =>
              t ^ α * (W ξ * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q) := by
          funext ξ
          rw [hf, Real.norm_eq_abs, abs_of_nonneg]
          · ring
          · exact mul_nonneg (hWnn ξ) (mul_nonneg htα0 (Real.rpow_nonneg (hpos t ht0.le ξ).le _))
        rw [h1, integral_const_mul, hMval t ht0]
      exact (hMint.congr hcongr.symm)
  -- the swap
  have hswap := integral_integral_swap hint_prod
  -- left side: pull `W ξ` out of the `t`–integral
  have hL : (∫ ξ, (∫ t, f ξ t ∂ν) ∂σ)
      = ∫ ξ, W ξ * (∫ t in Ioi (0:ℝ), t ^ α * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q) ∂σ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    change (∫ t, W ξ * (t ^ α * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q) ∂ν)
      = W ξ * ∫ t in Ioi (0:ℝ), t ^ α * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q
    rw [integral_const_mul]
  -- right side: pull `t^α` out of the `ξ`–integral and apply `hMval`
  have hR : (∫ t, (∫ ξ, f ξ t ∂σ) ∂ν) = ∫ t in Ioi (0:ℝ), t ^ α * Mval t := by
    rw [hν]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0:ℝ) < t := ht
    have h1 : (fun ξ => f ξ t)
        = fun ξ : sphere (0 : 𝔼 6) 1 =>
          t ^ α * (W ξ * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q) := by
      funext ξ; rw [hf]; ring
    rw [h1, integral_const_mul, hMval t ht0]
  rw [hL, hR] at hswap
  exact hswap

end HarmonicMap
