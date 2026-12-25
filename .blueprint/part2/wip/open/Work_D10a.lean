module

public import P2.Work_frameint
public import HarmonicMap.Sphere.Moments

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- `⟨e_i, e_i⟩ = 1`. -/
theorem inner_self_basis (i : Fin 7) : (⟪e i, e i⟫ : ℝ) = 1 := by
  rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]

/-- `∫ ⟨e_i, ξ⟩² = 1/7`. -/
theorem sphere_inner_self_sq (i : Fin 7) :
    ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 / 7 := by
  have h := sphere_inner_moment 6 (e i) (e i)
  rw [inner_self_basis] at h
  rw [show (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e i⟫ ∂(sphereMeasure (𝔼 6)) from
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      show ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 = ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e i⟫
      rw [real_inner_comm (e i) (ξ : 𝔼 6)]; ring), h]
  norm_num

/-- Measurability of `⟨e_i, ξ⟩ (|V ξ|⁻¹/Γ_i - 1)` on the sphere. -/
theorem measurable_hfun (i : Fin 7) :
    Measurable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1)) := by
  have hc : Measurable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪e i, (ξ : 𝔼 6)⟫ : ℝ)) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have hφ : Measurable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u (ξ : 𝔼 6)‖) :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm.measurable
  exact hc.mul ((hφ.inv.div_const _).sub measurable_const)

/-- Integrability of `h_i²` on the sphere. -/
theorem integrable_hfun_sq (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hd : spread x ≤ 1.35) (i : Fin 7) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪e i, (ξ : 𝔼 6)⟫
        * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1)) ^ 2)
      (sphereMeasure (𝔼 6)) := by
  obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
  obtain ⟨hp0, hp1, hp2⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
  have iA := frame_integrable_c2_div_sq hF hs hxnn hp0 hp1 hp2 i
  have iB := frame_integrable_c2_div hF hs hxnn hp0 hp1 hp2 i
  have iC : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪e i, (ξ : 𝔼 6)⟫ ^ 2)
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((continuous_const.inner continuous_subtype_val).pow 2)
  set V := normalizedHarmonic u with hVdef
  set Γ := lengthGamma x i with hΓdef
  refine (((iA.const_mul (1 / Γ ^ 2)).sub (iB.const_mul (2 / Γ))).add iC).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  show (1 / Γ ^ 2) * (⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2)
      - (2 / Γ) * (⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖) + ⟪e i, (ξ : 𝔼 6)⟫ ^ 2
    = (⟪e i, (ξ : 𝔼 6)⟫ * (‖V (ξ : 𝔼 6)‖⁻¹ / Γ - 1)) ^ 2
  ring

/-- **D10, fact 3.** `7 ∫ h_i² = χ_i / Γ_i² - 1`. -/
theorem h_sq_integral (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hd : spread x ≤ 1.35) (i : Fin 7) :
    7 * ∫ ξ, (⟪e i, (ξ : 𝔼 6)⟫
        * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1)) ^ 2
      ∂(sphereMeasure (𝔼 6)) = lengthChi x i / lengthGamma x i ^ 2 - 1 := by
  obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
  obtain ⟨hp0, hp1, hp2⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
  obtain ⟨-, hΓform, hχform, -, -⟩ := length_moments hF hs
  have hΓ0 : lengthGamma x i ≠ 0 := ne_of_gt (lengthGamma_pos_and_tangent hxnn hp0 hp1 hp2 hsum7 i).1
  have iA := frame_integrable_c2_div_sq hF hs hxnn hp0 hp1 hp2 i
  have iB := frame_integrable_c2_div hF hs hxnn hp0 hp1 hp2 i
  have iC : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪e i, (ξ : 𝔼 6)⟫ ^ 2)
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((continuous_const.inner continuous_subtype_val).pow 2)
  set V := normalizedHarmonic u with hVdef
  set Γ := lengthGamma x i with hΓdef
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (⟪e i, (ξ : 𝔼 6)⟫ * (‖V (ξ : 𝔼 6)‖⁻¹ / Γ - 1)) ^ 2
        = (1 / Γ ^ 2) * (⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2)
          - (2 / Γ) * (⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖) + ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 :=
    fun ξ => by ring
  have e1 : (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = lengthChi x i / 7 := by linarith [hχform i]
  have e2 : (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖ ∂(sphereMeasure (𝔼 6))) = Γ / 7 := by
    linarith [hΓform i]
  have iAc : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      1 / Γ ^ 2 * (⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2)) (sphereMeasure (𝔼 6)) :=
    iA.const_mul _
  have iBc : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      2 / Γ * (⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖)) (sphereMeasure (𝔼 6)) :=
    iB.const_mul _
  have hAB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      1 / Γ ^ 2 * (⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2)
        - 2 / Γ * (⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖)) (sphereMeasure (𝔼 6)) :=
    iAc.sub iBc
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hAB iC,
    integral_sub iAc iBc, integral_const_mul, integral_const_mul, e1, e2, sphere_inner_self_sq i]
  field_simp
  ring

/-- **D10, fact 4.** `h_i ∈ L²`. -/
theorem memLp_hfun (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hd : spread x ≤ 1.35) (i : Fin 7) :
    MemLp (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1)) 2
      (sphereMeasure (𝔼 6)) :=
  (memLp_two_iff_integrable_sq (measurable_hfun i).aestronglyMeasurable).mpr
    (integrable_hfun_sq hF hs hd i)

/-- **D10, fact 2.** `∫ h_i h_j = 0` for `i ≠ j`. -/
theorem h_ortho (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (i j : Fin 7)
    (hij : i ≠ j) :
    ∫ ξ, (⟪e i, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1))
        * (⟪e j, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x j - 1))
      ∂(sphereMeasure (𝔼 6)) = 0 := by
  obtain ⟨-, -, -, -, hmixed⟩ := length_moments hF hs
  have hz := hmixed i j hij
    (fun t => (t⁻¹ / lengthGamma x i - 1) * (t⁻¹ / lengthGamma x j - 1))
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)) hz
  show (⟪e i, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1))
      * (⟪e j, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x j - 1))
    = ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫
      * ((‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1)
        * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x j - 1))
  ring

end HarmonicMap
