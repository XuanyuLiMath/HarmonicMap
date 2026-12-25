module

public import P2.Work_D10e
public import P2.AngularLength

open MeasureTheory Metric Filter
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- `∫ c_i (L ξ)_α = (L e_i)_α / 7` for a continuous linear map `L`. -/
theorem integral_ci_clm (L : 𝔼 6 →L[ℝ] 𝔼 k) (i : Fin 7) (α : Fin (k + 1)) :
    ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (L (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) = (L (e i)) α / 7 := by
  have hci : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪e i, (ξ : 𝔼 6)⟫ : ℝ)) :=
    continuous_const.inner continuous_subtype_val
  have hcj : ∀ j, Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪e j, (ξ : 𝔼 6)⟫ : ℝ)) :=
    fun j => continuous_const.inner continuous_subtype_val
  have hterm : ∀ j, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (L (e j)) α * (⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫)) (sphereMeasure (𝔼 6)) := fun j =>
    (integrable_sphere_of_continuous 6 _ (hci.mul (hcj j))).const_mul _
  rw [show (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪e i, (ξ : 𝔼 6)⟫ * (L (ξ : 𝔼 6)) α)
      = fun ξ : sphere (0 : 𝔼 6) 1 => ∑ j, (L (e j)) α * (⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫) from
    funext fun ξ => by
      rw [clm_expand, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
  rw [integral_finsetSum _ fun j _ => hterm j]
  simp_rw [integral_const_mul, moment_cc, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

include e in
/-- `firstHarmonic` of (the function underlying) a continuous linear map is itself. -/
theorem firstHarmonic_clm (L : 𝔼 6 →L[ℝ] 𝔼 k) (y : 𝔼 6) :
    firstHarmonic (fun ξ => L ξ) y = L y := by
  have hcont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => L (ξ : 𝔼 6)) :=
    L.continuous.comp continuous_subtype_val
  have hbasis : ∀ i, firstHarmonic (fun ξ => L ξ) (e i) = L (e i) := fun i => by
    refine PiLp.ext fun α => ?_
    rw [firstHarmonic_comp hcont i α,
      show (∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * (L (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (L (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) from
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
        show ⟪(ξ : 𝔼 6), e i⟫ * (L (ξ : 𝔼 6)) α = ⟪e i, (ξ : 𝔼 6)⟫ * (L (ξ : 𝔼 6)) α
        rw [real_inner_comm]), integral_ci_clm L i α]
    ring
  conv_lhs => rw [← e.sum_repr y]
  conv_rhs => rw [← e.sum_repr y]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, hbasis i]

include e in
/-- Linearity of `firstHarmonic` for `w - a V` with `V = normalizedHarmonic u`. -/
theorem firstHarmonicMM_apply (hu : IsSmoothLink 6 k u) (a : ℝ) (y : 𝔼 6) :
    firstHarmonic (fun ξ => weightedOdd u ξ - a • normalizedHarmonic u ξ) y
      = firstHarmonic (weightedOdd u) y - a • normalizedHarmonic u y := by
  have hw : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => weightedOdd u (ξ : 𝔼 6)) :=
    continuous_weightedOdd hu
  have hV : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u (ξ : 𝔼 6)) :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have hM : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
      weightedOdd u (ξ : 𝔼 6) - a • normalizedHarmonic u (ξ : 𝔼 6)) := hw.sub (hV.const_smul a)
  have hcy : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), y⟫ : ℝ)) :=
    continuous_subtype_val.inner continuous_const
  have hint_w : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪(ξ : 𝔼 6), y⟫ • weightedOdd u (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hcy.smul hw)
  have hint_V : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪(ξ : 𝔼 6), y⟫ • normalizedHarmonic u (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hcy.smul hV)
  have hlin : (∫ ξ, ⟪(ξ : 𝔼 6), y⟫
        • (weightedOdd u (ξ : 𝔼 6) - a • normalizedHarmonic u (ξ : 𝔼 6)) ∂(sphereMeasure (𝔼 6)))
      = (∫ ξ, ⟪(ξ : 𝔼 6), y⟫ • weightedOdd u (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)))
        - a • ∫ ξ, ⟪(ξ : 𝔼 6), y⟫ • normalizedHarmonic u (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := by
    have he : (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), y⟫
          • (weightedOdd u (ξ : 𝔼 6) - a • normalizedHarmonic u (ξ : 𝔼 6)))
        = fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), y⟫ • weightedOdd u (ξ : 𝔼 6)
            - a • (⟪(ξ : 𝔼 6), y⟫ • normalizedHarmonic u (ξ : 𝔼 6)) :=
      funext fun ξ => by module
    have hintB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        a • (⟪(ξ : 𝔼 6), y⟫ • normalizedHarmonic u (ξ : 𝔼 6))) (sphereMeasure (𝔼 6)) :=
      Integrable.smul a hint_V
    rw [he, integral_sub hint_w hintB, integral_smul]
  have hVy : normalizedHarmonic u y
      = (Module.finrank ℝ (𝔼 6) : ℝ)
        • ∫ ξ, ⟪(ξ : 𝔼 6), y⟫ • normalizedHarmonic u (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := by
    rw [← firstHarmonic_clm (e := e) (normalizedHarmonic u) y, firstHarmonic_apply _ hV y]
  rw [firstHarmonic_apply _ hM y, hlin, firstHarmonic_apply _ hw y, hVy, smul_sub, smul_smul,
    smul_smul, mul_comm (Module.finrank ℝ (𝔼 6) : ℝ) a]

end HarmonicMap
