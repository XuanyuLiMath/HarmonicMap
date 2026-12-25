module

public import HarmonicMap.SixSphere.AxisCrossMoment

/-!
# The first harmonic of the weighted odd part

`main.tex` lines 3359–3400. The first harmonic `G` of `w = φ z_o` satisfies
`G e_i = Γ_i⁻¹ A e_i - 7 ∫ h_i (w - G)`, and `∫ |w - a V|²` splits into the tail `∫ |w - G|²` and
`(1/7) ∑ |G e_i - a V e_i|²`.

Notation in the comments: `V = normalizedHarmonic u`, `φ = |V|`, `c_i = ⟨e_i, ξ⟩`, `Γ_i = 7 ∫
c_i²/φ`, `h_i = c_i (φ⁻¹ / Γ_i - 1)`, `w = φ z_o` (`weightedOdd u`), and `G` is the first harmonic
of `w`.
-/

open MeasureTheory Metric Filter
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- Continuity of `weightedOdd u = ‖V‖ • z` on the sphere. -/
theorem continuous_weightedOdd (hu : IsSmoothLink 6 k u) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => weightedOdd u (ξ : 𝔼 6)) := by
  simp only [weightedOdd]
  exact (((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm).smul
    (continuous_oddPart_sphere hu)

/-- Frame expansion of a continuous linear map, component-wise. -/
theorem clm_coord_expand (L : 𝔼 6 →L[ℝ] 𝔼 k) (ξ : 𝔼 6) (α : Fin (k + 1)) :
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
theorem continuous_firstHarmonic_coord (α : Fin (k + 1)) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α) :=
  (EuclideanSpace.proj α).continuous.comp
    ((firstHarmonic (weightedOdd u)).continuous.comp continuous_subtype_val)

/-- `∫ c_i w_α = G e_i α / 7`. -/
theorem integral_coord_weightedOdd (hu : IsSmoothLink 6 k u) (i : Fin 7) (α : Fin (k + 1)) :
    ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (weightedOdd u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6))
      = (firstHarmonic (weightedOdd u) (e i)) α / 7 := by
  have h := firstHarmonic_coord (e := e) (continuous_weightedOdd hu) i α
  rw [show (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (weightedOdd u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * (weightedOdd u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) from
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      change ⟪e i, (ξ : 𝔼 6)⟫ * (weightedOdd u (ξ : 𝔼 6)) α
        = ⟪(ξ : 𝔼 6), e i⟫ * (weightedOdd u (ξ : 𝔼 6)) α
      rw [real_inner_comm])]
  linarith [h]

/-- `∫ c_i (G ξ)_α = G e_i α / 7`. -/
theorem integral_coord_firstHarmonic (i : Fin 7) (α : Fin (k + 1)) :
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
  rw [show (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ⟪e i, (ξ : 𝔼 6)⟫ * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)
      = fun ξ : sphere (0 : 𝔼 6) 1 => ∑ j, (firstHarmonic (weightedOdd u) (e j)) α
          * (⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫) from
    funext fun ξ => by
      rw [clm_coord_expand, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
  rw [integral_finsetSum _ fun j _ => hterm j]
  simp_rw [integral_const_mul, integral_coord_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- `∫ c_i φ⁻¹ w_α = A e_i α / 7`. -/
theorem integral_coord_div_weightedOdd (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hd : spread x ≤ 1.35) (i : Fin 7) (α : Fin (k + 1)) :
    ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * (weightedOdd u (ξ : 𝔼 6)) α
      ∂(sphereMeasure (𝔼 6)) = (firstHarmonic u (e i)) α / 7 := by
  obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
  obtain ⟨hp0, -, -⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
  rw [show (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
        * (weightedOdd u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) from
    integral_congr_ae ?_]
  · rw [firstHarmonic_coord_oddPart hu i α]; ring
  · filter_upwards [ae_normV_ne_zero hF hs hxnn hp0] with ξ hξ
    change ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * (weightedOdd u (ξ : 𝔼 6)) α
      = ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α
    rw [weightedOdd_coord, show ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
          * (‖normalizedHarmonic u (ξ : 𝔼 6)‖ * (oddPart u (ξ : 𝔼 6)) α)
        = ⟪e i, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖)
          * (oddPart u (ξ : 𝔼 6)) α from by ring, inv_mul_cancel₀ hξ, mul_one]

/-- `∫ c_i φ⁻¹ (G ξ)_α = Γ_i · G e_i α / 7`. -/
theorem integral_coord_div_firstHarmonic (hF : IsSingularFrame u e x)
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
      rw [clm_coord_expand, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv]; ring]
  rw [integral_finsetSum _ fun j _ =>
    (frame_integrable_cc_div hF hs hxnn hp0 hp1 hp2 i j).const_mul _]
  simp_rw [integral_const_mul, integral_coord_mul_div hF hs, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- Integrability of `c_i w_α`. -/
theorem integrable_coord_weightedOdd (hu : IsSmoothLink 6 k u) (i : Fin 7) (α : Fin (k + 1)) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪e i, (ξ : 𝔼 6)⟫ * (weightedOdd u (ξ : 𝔼 6)) α)
      (sphereMeasure (𝔼 6)) :=
  integrable_sphere_of_continuous 6 _ ((continuous_const.inner continuous_subtype_val).mul
    ((EuclideanSpace.proj α).continuous.comp (continuous_weightedOdd hu)))

/-- Integrability of `c_i (G ξ)_α`. -/
theorem integrable_coord_firstHarmonic (i : Fin 7) (α : Fin (k + 1)) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α) (sphereMeasure (𝔼 6)) :=
  integrable_sphere_of_continuous 6 _
    ((continuous_const.inner continuous_subtype_val).mul (continuous_firstHarmonic_coord α))

/-- Integrability of `c_i φ⁻¹ w_α`. -/
theorem integrable_coord_div_weightedOdd (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hd : spread x ≤ 1.35) (i : Fin 7) (α : Fin (k + 1)) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪e i, (ξ : 𝔼 6)⟫
      * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * (weightedOdd u (ξ : 𝔼 6)) α)
      (sphereMeasure (𝔼 6)) := by
  obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
  obtain ⟨hp0, -, -⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
  have hci : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪e i, (ξ : 𝔼 6)⟫ : ℝ)) :=
    continuous_const.inner continuous_subtype_val
  have hbase : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hci.mul (continuous_oddPart_coord hu α))
  refine hbase.congr ?_
  filter_upwards [ae_normV_ne_zero hF hs hxnn hp0] with ξ hξ
  change ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α
    = ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * (weightedOdd u (ξ : 𝔼 6)) α
  rw [weightedOdd_coord, show ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
        * (‖normalizedHarmonic u (ξ : 𝔼 6)‖ * (oddPart u (ξ : 𝔼 6)) α)
      = ⟪e i, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖)
        * (oddPart u (ξ : 𝔼 6)) α from by ring, inv_mul_cancel₀ hξ, mul_one]

/-- Integrability of `c_i φ⁻¹ (G ξ)_α`. -/
theorem integrable_coord_div_firstHarmonic (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hd : spread x ≤ 1.35) (i : Fin 7) (α : Fin (k + 1)) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
      * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α) (sphereMeasure (𝔼 6)) := by
  obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
  obtain ⟨hp0, hp1, hp2⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
  refine (integrable_finsetSum Finset.univ fun j _ =>
    (frame_integrable_cc_div hF hs hxnn hp0 hp1 hp2 i j).const_mul
      ((firstHarmonic (weightedOdd u) (e j)) α)).congr ?_
  filter_upwards with ξ
  change (∑ j, (firstHarmonic (weightedOdd u) (e j)) α
      * (⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ / ‖normalizedHarmonic u (ξ : 𝔼 6)‖))
    = ⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
      * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α
  rw [clm_coord_expand, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv]; ring

/-- `G e_i α = Γ_i⁻¹ A e_i α - 7 ∫ h_i (w - G ξ)_α`. -/
theorem firstHarmonic_weightedOdd_identity (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hd : spread x ≤ 1.35) (i : Fin 7) (α : Fin (k + 1)) :
    (firstHarmonic (weightedOdd u) (e i)) α
      = (lengthGamma x i)⁻¹ * (firstHarmonic u (e i)) α
        - 7 * ∫ ξ, (⟪e i, (ξ : 𝔼 6)⟫
            * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1))
          * ((weightedOdd u (ξ : 𝔼 6)) α - (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)
          ∂(sphereMeasure (𝔼 6)) := by
  have hΓ0 : lengthGamma x i ≠ 0 := by
    obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
    obtain ⟨hp0, hp1, hp2⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
    exact ne_of_gt (lengthGamma_pos_and_tangent hxnn hp0 hp1 hp2 hsum7 i).1
  have hP3 := integrable_coord_weightedOdd (e := e) hu i α
  have hP4 := integrable_coord_firstHarmonic (u := u) (e := e) i α
  have hΓP1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (lengthGamma x i)⁻¹
      * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * (weightedOdd u (ξ : 𝔼 6)) α))
      (sphereMeasure (𝔼 6)) := (integrable_coord_div_weightedOdd hu hF hs hd i α).const_mul _
  have hΓP2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (lengthGamma x i)⁻¹
      * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
        * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)) (sphereMeasure (𝔼 6)) :=
    (integrable_coord_div_firstHarmonic hF hs hd i α).const_mul _
  have hAB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (lengthGamma x i)⁻¹
        * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * (weightedOdd u (ξ : 𝔼 6)) α)
      - (lengthGamma x i)⁻¹ * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
        * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)) (sphereMeasure (𝔼 6)) := hΓP1.sub hΓP2
  have hABC : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (lengthGamma x i)⁻¹
          * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * (weightedOdd u (ξ : 𝔼 6)) α)
        - (lengthGamma x i)⁻¹ * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
          * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)
        - ⟪e i, (ξ : 𝔼 6)⟫ * (weightedOdd u (ξ : 𝔼 6)) α) (sphereMeasure (𝔼 6)) := hAB.sub hP3
  have hkey : ∫ ξ, (⟪e i, (ξ : 𝔼 6)⟫
          * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1))
        * ((weightedOdd u (ξ : 𝔼 6)) α - (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)
        ∂(sphereMeasure (𝔼 6))
      = (lengthGamma x i)⁻¹ * (firstHarmonic u (e i)) α / 7
        - (firstHarmonic (weightedOdd u) (e i)) α / 7 := by
    rw [show (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪e i, (ξ : 𝔼 6)⟫
            * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1))
          * ((weightedOdd u (ξ : 𝔼 6)) α - (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α))
        = fun ξ : sphere (0 : 𝔼 6) 1 => (lengthGamma x i)⁻¹
              * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
                * (weightedOdd u (ξ : 𝔼 6)) α)
            - (lengthGamma x i)⁻¹ * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
              * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)
            - ⟪e i, (ξ : 𝔼 6)⟫ * (weightedOdd u (ξ : 𝔼 6)) α
            + ⟪e i, (ξ : 𝔼 6)⟫ * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α from
      funext fun ξ => by ring]
    rw [integral_add hABC hP4, integral_sub hAB hP3, integral_sub hΓP1 hΓP2,
      integral_const_mul, integral_const_mul, integral_coord_div_weightedOdd hu hF hs hd i α,
      integral_coord_div_firstHarmonic hF hs hd i α, integral_coord_weightedOdd (e := e) hu i α,
      integral_coord_firstHarmonic (u := u) (e := e) i α]
    field_simp
    ring
  rw [hkey]
  field_simp
  ring

/-- `∫ c_i (L ξ)_α = (L e_i)_α / 7` for a continuous linear map `L`. -/
theorem integral_coord_clm (L : 𝔼 6 →L[ℝ] 𝔼 k) (i : Fin 7) (α : Fin (k + 1)) :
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
      rw [clm_coord_expand, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
  rw [integral_finsetSum _ fun j _ => hterm j]
  simp_rw [integral_const_mul, integral_coord_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- `firstHarmonic` of (the function underlying) a continuous linear map is itself. -/
theorem firstHarmonic_clm (L : 𝔼 6 →L[ℝ] 𝔼 k) (y : 𝔼 6) :
    firstHarmonic (fun ξ => L ξ) y = L y := by
  obtain ⟨e, -⟩ : ∃ e : OrthonormalBasis (Fin 7) ℝ (𝔼 6), True :=
    ⟨EuclideanSpace.basisFun (Fin 7) ℝ, trivial⟩
  have hcont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => L (ξ : 𝔼 6)) :=
    L.continuous.comp continuous_subtype_val
  have hbasis : ∀ i, firstHarmonic (fun ξ => L ξ) (e i) = L (e i) := fun i => by
    refine PiLp.ext fun α => ?_
    rw [firstHarmonic_coord hcont i α,
      show (∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * (L (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (L (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) from
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
        change ⟪(ξ : 𝔼 6), e i⟫ * (L (ξ : 𝔼 6)) α = ⟪e i, (ξ : 𝔼 6)⟫ * (L (ξ : 𝔼 6)) α
        rw [real_inner_comm]), integral_coord_clm L i α]
    ring
  conv_lhs => rw [← e.sum_repr y]
  conv_rhs => rw [← e.sum_repr y]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, hbasis i]

/-- Linearity of `firstHarmonic` for `w - a V` with `V = normalizedHarmonic u`. -/
theorem firstHarmonic_weightedOdd_sub (hu : IsSmoothLink 6 k u) (a : ℝ) (y : 𝔼 6) :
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
    rw [← firstHarmonic_clm (normalizedHarmonic u) y, firstHarmonic_apply _ hV y]
  rw [firstHarmonic_apply _ hM y, hlin, firstHarmonic_apply _ hw y, hVy, smul_sub, smul_smul,
    smul_smul, mul_comm (Module.finrank ℝ (𝔼 6) : ℝ) a]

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
      have h := firstHarmonic_apply (fun ζ => weightedOdd u ζ - a • normalizedHarmonic u ζ)
        hMc (e i)
      rw [firstHarmonic_weightedOdd_sub hu a (e i), h7] at h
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
/-- `∫ ‖w - a V‖² = ℱ + (1/7) ∑_i ‖G e_i - a V e_i‖²`. -/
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
    rw [firstHarmonic_weightedOdd_sub hu a (ξ : 𝔼 6)]; abel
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
