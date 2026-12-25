module

public import P2.Work_e6b

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} (u : (𝔼 6) → 𝔼 k)

/-- The current one-form's `p`-coordinate squared, summed over directions, is integrable. -/
private theorem integrable_currentForm_sq (hu : IsSmoothLink 6 k u)
    (p : Fin (k + 1) × Fin (k + 1)) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ∑ i, (bivector (homExt u ξ) (conformalField u (EuclideanSpace.single i 1) ξ)
          - bivector (firstHarmonic u ξ)
            (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)
          - (5 / 2 : ℝ) • bivector (homExt u ξ - firstHarmonic u ξ)
            (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)) p ^ 2)
      (sphereMeasure (𝔼 6)) :=
  integrable_sphere_of_continuous 6 _ (continuous_finsetSum _ fun i _ =>
    (((contDiffOn_currentForm hu i p).continuousOn.comp_continuous continuous_subtype_val
      fun ξ => ne_zero_of_mem_unit_sphere ξ).pow 2))

/-- **E6.** The current Bessel inequality (the key bound (E.CT)). -/
theorem current_bessel (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hs : 0 < firstHarmonicMass u) (N : ℕ) :
    25 / 4 * firstHarmonicMass u * ∑ i ∈ Finset.range N,
        (∑ p, ‖currentZ u p i‖ ^ 2) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 6))
      ≤ currentDefect u := by
  classical
  -- `currentDefect` is the sum over coordinates of the squared current one-form
  have hCD : currentDefect u
      = ∑ p : Fin (k + 1) × Fin (k + 1), ∫ ξ,
          ∑ i, (bivector (homExt u ξ) (conformalField u (EuclideanSpace.single i 1) ξ)
              - bivector (firstHarmonic u ξ)
                (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)
              - (5 / 2 : ℝ) • bivector (homExt u ξ - firstHarmonic u ξ)
                (conformalField (fun η => firstHarmonic u η)
                  (EuclideanSpace.single i 1) ξ)) p ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [currentDefect,
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (bivector (u (ξ : 𝔼 6)) (conformalField u (EuclideanSpace.single i 1) ξ)
              - bivector (firstHarmonic u ξ)
                (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)
              - (5 / 2 : ℝ) • bivector (u ξ - firstHarmonic u ξ)
                (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ))
            = (bivector (homExt u ξ) (conformalField u (EuclideanSpace.single i 1) ξ)
              - bivector (firstHarmonic u ξ)
                (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)
              - (5 / 2 : ℝ) • bivector (homExt u ξ - firstHarmonic u ξ)
                (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ))
            from by simp only [homExt_apply_sphere u ξ.2], EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun p _ => by rw [Real.norm_eq_abs, sq_abs]),
      integral_finsetSum _ fun p _ => integrable_currentForm_sq u hu p]
  rw [hCD]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun p _ => current_bessel_term u hu hharm hs p N)
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun p _ => by ring

end HarmonicMap
