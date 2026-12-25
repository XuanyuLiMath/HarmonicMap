module

public import P2.Work_D10c

open MeasureTheory Metric Filter
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- Frame expansion of a continuous linear map, component-wise. -/
theorem clm_expand (L : 𝔼 6 →L[ℝ] 𝔼 k) (ξ : 𝔼 6) (α : Fin (k + 1)) :
    (L ξ) α = ∑ j, ⟪e j, ξ⟫ * (L (e j)) α := by
  have hrep : L ξ = ∑ j, ⟪e j, ξ⟫ • L (e j) := by
    conv_lhs => rw [← e.sum_repr ξ]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, e.repr_apply_apply]
  rw [hrep, show (∑ j, ⟪e j, ξ⟫ • L (e j)) α
      = (EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ) (∑ j, ⟪e j, ξ⟫ • L (e j)) from rfl, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [map_smul, EuclideanSpace.coe_proj, smul_eq_mul]

/-- Continuity of the `α`-component of `G ξ = firstHarmonic (φ z) ξ`. -/
theorem continuous_G_comp (_hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α) :=
  (EuclideanSpace.proj α).continuous.comp
    ((firstHarmonic (weightedOdd u)).continuous.comp continuous_subtype_val)

/-- `∫ c_i w_α = G e_i α / 7` (I₃). -/
theorem integral_ci_w (hu : IsSmoothLink 6 k u) (i : Fin 7) (α : Fin (k + 1)) :
    ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (weightedOdd u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6))
      = (firstHarmonic (weightedOdd u) (e i)) α / 7 := by
  have h := firstHarmonic_comp (e := e) (continuous_weightedOdd hu) i α
  rw [show (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (weightedOdd u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * (weightedOdd u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) from
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      show ⟪e i, (ξ : 𝔼 6)⟫ * (weightedOdd u (ξ : 𝔼 6)) α
        = ⟪(ξ : 𝔼 6), e i⟫ * (weightedOdd u (ξ : 𝔼 6)) α
      rw [real_inner_comm])]
  linarith [h]

/-- `∫ c_i (G ξ)_α = G e_i α / 7` (I₄). -/
theorem integral_ci_G (_hu : IsSmoothLink 6 k u) (i : Fin 7) (α : Fin (k + 1)) :
    ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6))
      = (firstHarmonic (weightedOdd u) (e i)) α / 7 := by
  have hci : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪e i, (ξ : 𝔼 6)⟫ : ℝ)) :=
    continuous_const.inner continuous_subtype_val
  have hcj : ∀ j, Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪e j, (ξ : 𝔼 6)⟫ : ℝ)) :=
    fun j => continuous_const.inner continuous_subtype_val
  have hterm : ∀ j, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (firstHarmonic (weightedOdd u) (e j)) α * (⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫))
      (sphereMeasure (𝔼 6)) := fun j =>
    (integrable_sphere_of_continuous 6 _ (hci.mul (hcj j))).const_mul _
  rw [show (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪e i, (ξ : 𝔼 6)⟫ * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)
      = fun ξ : sphere (0 : 𝔼 6) 1 => ∑ j, (firstHarmonic (weightedOdd u) (e j)) α
          * (⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫) from
    funext fun ξ => by
      rw [clm_expand, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
  rw [integral_finsetSum _ fun j _ => hterm j]
  simp_rw [integral_const_mul, moment_cc, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- `∫ c_i φ⁻¹ w_α = A e_i α / 7` (I₁). -/
theorem integral_ci_inv_w (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hd : spread x ≤ 1.35) (i : Fin 7) (α : Fin (k + 1)) :
    ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * (weightedOdd u (ξ : 𝔼 6)) α
      ∂(sphereMeasure (𝔼 6)) = (firstHarmonic u (e i)) α / 7 := by
  obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
  obtain ⟨hp0, -, -⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
  rw [show (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
        * (weightedOdd u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) from
    integral_congr_ae ?_]
  · rw [firstHarmonic_u_odd_comp hu i α]; ring
  · filter_upwards [ae_normV_ne_zero hF hs hxnn hp0] with ξ hξ
    show ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * (weightedOdd u (ξ : 𝔼 6)) α
      = ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α
    rw [weightedOdd_comp, show ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
          * (‖normalizedHarmonic u (ξ : 𝔼 6)‖ * (oddPart u (ξ : 𝔼 6)) α)
        = ⟪e i, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖)
          * (oddPart u (ξ : 𝔼 6)) α from by ring, inv_mul_cancel₀ hξ, mul_one]

/-- `∫ c_i φ⁻¹ (G ξ)_α = Γ_i · G e_i α / 7` (I₂). -/
theorem integral_ci_inv_G (_hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hd : spread x ≤ 1.35) (i : Fin 7) (α : Fin (k + 1)) :
    ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
        * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6))
      = lengthGamma x i * (firstHarmonic (weightedOdd u) (e i)) α / 7 := by
  obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
  obtain ⟨hp0, hp1, hp2⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
  rw [show (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
        * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)
      = fun ξ : sphere (0 : 𝔼 6) 1 => ∑ j, (firstHarmonic (weightedOdd u) (e j)) α
          * (⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ / ‖normalizedHarmonic u (ξ : 𝔼 6)‖) from
    funext fun ξ => by
      rw [clm_expand, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv]; ring]
  rw [integral_finsetSum _ fun j _ =>
    (frame_integrable_cc_div hF hs hxnn hp0 hp1 hp2 i j).const_mul _]
  simp_rw [integral_const_mul, moment_cc_div hF hs, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- Integrability of `c_i w_α`. -/
theorem integrable_ci_w (hu : IsSmoothLink 6 k u) (i : Fin 7) (α : Fin (k + 1)) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪e i, (ξ : 𝔼 6)⟫ * (weightedOdd u (ξ : 𝔼 6)) α)
      (sphereMeasure (𝔼 6)) :=
  integrable_sphere_of_continuous 6 _ ((continuous_const.inner continuous_subtype_val).mul
    ((EuclideanSpace.proj α).continuous.comp (continuous_weightedOdd hu)))

/-- Integrability of `c_i (G ξ)_α`. -/
theorem integrable_ci_G (hu : IsSmoothLink 6 k u) (i : Fin 7) (α : Fin (k + 1)) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α) (sphereMeasure (𝔼 6)) :=
  integrable_sphere_of_continuous 6 _
    ((continuous_const.inner continuous_subtype_val).mul (continuous_G_comp hu α))

/-- Integrability of `c_i φ⁻¹ w_α`. -/
theorem integrable_ci_inv_w (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hd : spread x ≤ 1.35) (i : Fin 7) (α : Fin (k + 1)) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪e i, (ξ : 𝔼 6)⟫
      * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * (weightedOdd u (ξ : 𝔼 6)) α) (sphereMeasure (𝔼 6)) := by
  obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
  obtain ⟨hp0, -, -⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
  have hci : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪e i, (ξ : 𝔼 6)⟫ : ℝ)) :=
    continuous_const.inner continuous_subtype_val
  have hbase : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hci.mul (continuous_oddPart_comp hu α))
  refine hbase.congr ?_
  filter_upwards [ae_normV_ne_zero hF hs hxnn hp0] with ξ hξ
  show ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α
    = ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * (weightedOdd u (ξ : 𝔼 6)) α
  rw [weightedOdd_comp, show ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
        * (‖normalizedHarmonic u (ξ : 𝔼 6)‖ * (oddPart u (ξ : 𝔼 6)) α)
      = ⟪e i, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖)
        * (oddPart u (ξ : 𝔼 6)) α from by ring, inv_mul_cancel₀ hξ, mul_one]

/-- Integrability of `c_i φ⁻¹ (G ξ)_α`. -/
theorem integrable_ci_inv_G (_hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hd : spread x ≤ 1.35) (i : Fin 7) (α : Fin (k + 1)) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
      * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α) (sphereMeasure (𝔼 6)) := by
  obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
  obtain ⟨hp0, hp1, hp2⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
  refine (integrable_finsetSum Finset.univ fun j _ =>
    (frame_integrable_cc_div hF hs hxnn hp0 hp1 hp2 i j).const_mul
      ((firstHarmonic (weightedOdd u) (e j)) α)).congr ?_
  filter_upwards with ξ
  show (∑ j, (firstHarmonic (weightedOdd u) (e j)) α
      * (⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ / ‖normalizedHarmonic u (ξ : 𝔼 6)‖))
    = ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
      * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α
  rw [clm_expand, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv]; ring

end HarmonicMap
