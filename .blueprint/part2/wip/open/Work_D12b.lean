module

public import P2.Work_D12a

open MeasureTheory Metric Filter
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

include e in
/-- `firstHarmonicMass (w - a V) = (1/7) ∑_i ‖G e_i - a V e_i‖²`. -/
theorem firstHarmonicMass_sub_smul (hu : IsSmoothLink 6 k u) (a : ℝ) :
    firstHarmonicMass (fun ζ => weightedOdd u ζ - a • normalizedHarmonic u ζ)
      = (1 / 7) * ∑ i, ‖firstHarmonic (weightedOdd u) (e i)
          - a • normalizedHarmonic u (e i)‖ ^ 2 := by
  have hwc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => weightedOdd u (ξ : 𝔼 6)) :=
    continuous_weightedOdd hu
  have hVc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u (ξ : 𝔼 6)) :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have hMc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
      weightedOdd u (ξ : 𝔼 6) - a • normalizedHarmonic u (ξ : 𝔼 6)) := hwc.sub (hVc.const_smul a)
  have hmom : ∀ i, (∫ ξ, ⟪(ξ : 𝔼 6), e i⟫
        • (weightedOdd u (ξ : 𝔼 6) - a • normalizedHarmonic u (ξ : 𝔼 6)) ∂(sphereMeasure (𝔼 6)))
      = (7 : ℝ)⁻¹ • (firstHarmonic (weightedOdd u) (e i) - a • normalizedHarmonic u (e i)) :=
    fun i => by
      have h7 : (Module.finrank ℝ (𝔼 6) : ℝ) = 7 := by rw [finrank_euclideanSpace_fin]; norm_num
      have h := firstHarmonic_apply (fun ζ => weightedOdd u ζ - a • normalizedHarmonic u ζ) hMc (e i)
      rw [firstHarmonicMM_apply (e := e) hu a (e i), h7] at h
      rw [h, smul_smul, inv_mul_cancel₀ (by norm_num : (7 : ℝ) ≠ 0), one_smul]
  rw [firstHarmonicMass_eq_sum hMc e]
  have hterm : ∀ i, ‖∫ ξ, ⟪(ξ : 𝔼 6), e i⟫
        • (weightedOdd u (ξ : 𝔼 6) - a • normalizedHarmonic u (ξ : 𝔼 6))
        ∂(sphereMeasure (𝔼 6))‖ ^ 2
      = (7 : ℝ)⁻¹ ^ 2 * ‖firstHarmonic (weightedOdd u) (e i)
          - a • normalizedHarmonic u (e i)‖ ^ 2 := fun i => by
    rw [hmom i, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7⁻¹)]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum,
    show ((6 : ℕ) : ℝ) + 1 = 7 from by norm_num]
  ring

include e in
/-- `∫ ‖w - a V‖² = ℱ + (1/7) ∑_i ‖G e_i - a V e_i‖²` (A0 decomposition for `w - a V`). -/
theorem normSq_sub_smul_decomp (hu : IsSmoothLink 6 k u) (a : ℝ) :
    ∫ ξ, ‖weightedOdd u (ξ : 𝔼 6) - a • normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2
        ∂(sphereMeasure (𝔼 6))
      = cubicTail u + (1 / 7) * ∑ i, ‖firstHarmonic (weightedOdd u) (e i)
          - a • normalizedHarmonic u (e i)‖ ^ 2 := by
  have hwc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => weightedOdd u (ξ : 𝔼 6)) :=
    continuous_weightedOdd hu
  have hVc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u (ξ : 𝔼 6)) :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have hMc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
      weightedOdd u (ξ : 𝔼 6) - a • normalizedHarmonic u (ξ : 𝔼 6)) := hwc.sub (hVc.const_smul a)
  have hres : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (weightedOdd u (ξ : 𝔼 6) - a • normalizedHarmonic u (ξ : 𝔼 6))
        - firstHarmonic (fun ζ => weightedOdd u ζ - a • normalizedHarmonic u ζ) (ξ : 𝔼 6)
      = weightedOdd u (ξ : 𝔼 6) - firstHarmonic (weightedOdd u) (ξ : 𝔼 6) := fun ξ => by
    rw [firstHarmonicMM_apply (e := e) hu a (ξ : 𝔼 6)]; abel
  have hres_int : (∫ ξ, ‖(weightedOdd u (ξ : 𝔼 6) - a • normalizedHarmonic u (ξ : 𝔼 6))
        - firstHarmonic (fun ζ => weightedOdd u ζ - a • normalizedHarmonic u ζ) (ξ : 𝔼 6)‖ ^ 2
        ∂(sphereMeasure (𝔼 6))) = cubicTail u := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ξ => by rw [hres ξ]),
      integral_normSq_sub_firstHarmonic hwc]
    rfl
  have key := integral_normSq_sub_firstHarmonic
    (w := fun ζ => weightedOdd u ζ - a • normalizedHarmonic u ζ) hMc
  rw [hres_int, firstHarmonicMass_sub_smul (e := e) hu a] at key
  linarith [key]

end HarmonicMap
