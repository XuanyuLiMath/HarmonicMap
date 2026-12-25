module

public import P2.Work_fhc
public import P2.Work_par
public import P2.Work_D10a
public import P2.AxisIntegrals

open MeasureTheory Metric Filter
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- Continuity of `φ(e.repr ξ)` on the sphere. -/
theorem continuous_firstLength_repr :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => firstLength x (e.repr (ξ : 𝔼 6))) := by
  unfold firstLength
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ => continuous_const.mul ?_)
  exact (((EuclideanSpace.proj j : 𝔼 6 →L[ℝ] ℝ).continuous.comp
    (e.repr.continuous.comp continuous_subtype_val)).pow 2)

/-- `|V ξ| ≠ 0` for almost every `ξ` (three positive axes). -/
theorem ae_normV_ne_zero (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hxnn : ∀ i, 0 ≤ x i) (hx0 : 0 < x 0) :
    ∀ᵐ ξ : sphere (0 : 𝔼 6) 1 ∂(sphereMeasure (𝔼 6)),
      ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ≠ 0 := by
  obtain ⟨-, -, -, hVnorm, -⟩ := frame_facts hF hs
  set g : 𝔼 6 → ℝ := fun η => if firstLength x η = 0 then (1 : ℝ) else 0 with hgdef
  have hset : MeasurableSet {ξ : sphere (0 : 𝔼 6) 1 | firstLength x (e.repr (ξ : 𝔼 6)) = 0} :=
    measurableSet_eq_fun continuous_firstLength_repr.measurable measurable_const
  have hmeas : Measurable (fun ξ : sphere (0 : 𝔼 6) 1 => g (e.repr (ξ : 𝔼 6))) :=
    Measurable.ite hset measurable_const measurable_const
  have hint : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => g (e.repr (ξ : 𝔼 6)))
      (sphereMeasure (𝔼 6)) := by
    refine Integrable.mono' (integrable_const 1) hmeas.aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs]; simp only [hgdef]; split_ifs <;> norm_num
  have hnn : 0 ≤ fun ξ : sphere (0 : 𝔼 6) 1 => g (e.repr (ξ : 𝔼 6)) := by
    intro ξ; simp only [hgdef]; split_ifs <;> norm_num
  have hg0 : (fun ξ : sphere (0 : 𝔼 6) 1 => g (ξ : 𝔼 6))
      =ᵐ[sphereMeasure (𝔼 6)] (fun _ => (0 : ℝ)) := by
    filter_upwards [ae_firstLength_ne_zero hxnn hx0] with η hη
    simp only [hgdef, hη, ↓reduceIte]
  have hval : ∫ ξ, g (e.repr (ξ : 𝔼 6)) ∂(sphereMeasure (𝔼 6)) = 0 := by
    rw [sphere_integral_comp_isometry e.repr g, integral_congr_ae hg0]
    exact integral_zero _ _
  have hzero : (fun ξ : sphere (0 : 𝔼 6) 1 => g (e.repr (ξ : 𝔼 6))) =ᵐ[sphereMeasure (𝔼 6)] 0 :=
    (integral_eq_zero_iff_of_nonneg hnn hint).mp hval
  filter_upwards [hzero] with ξ hξ
  rw [hVnorm (ξ : 𝔼 6)]
  intro hc
  simp only [hgdef, Pi.zero_apply, hc, ↓reduceIte] at hξ
  exact one_ne_zero hξ

end HarmonicMap
