module

public import HarmonicMap.Sphere.AxisInequalities
public import HarmonicMap.SixSphere.AngularFrame
public import HarmonicMap.SixSphere.EvenOddPart
public import HarmonicMap.SixSphere.AngularLength
public import HarmonicMap.Sphere.Moments

/-!
# Moments of the coordinates against the inverse length

`main.tex` lines 3359–3400. In a singular frame the functions `h_i` are orthogonal, are in `L²`, and
`7 ∫ h_i² = χ_i / Γ_i² - 1`.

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

/-- `⟨e_i, ξ⟩² / |V ξ|²` is integrable. -/
theorem frame_integrable_c2_div_sq (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hxnn : ∀ i, 0 ≤ x i) (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2) (i : Fin 7) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2) (sphereMeasure (𝔼 6)) := by
  obtain ⟨-, -, -, hVnorm, -⟩ := frame_facts hF hs
  refine ((integrable_comp_isometry_iff e.repr
    (fun η : 𝔼 6 => η i ^ 2 / firstLength x η ^ 2)).mpr
    (integrable_coordSq_div_firstLengthSq hxnn hx0 hx1 hx2 i)).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  change (e.repr (ξ : 𝔼 6)) i ^ 2 / firstLength x (e.repr (ξ : 𝔼 6)) ^ 2
    = ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2
  rw [e.repr_apply_apply, ← hVnorm (ξ : 𝔼 6)]

/-- `⟨e_i, ξ⟩² / |V ξ|` is integrable. -/
theorem frame_integrable_c2_div (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hxnn : ∀ i, 0 ≤ x i) (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2) (i : Fin 7) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖normalizedHarmonic u (ξ : 𝔼 6)‖) (sphereMeasure (𝔼 6)) := by
  obtain ⟨-, -, -, hVnorm, -⟩ := frame_facts hF hs
  refine ((integrable_comp_isometry_iff e.repr
    (fun η : 𝔼 6 => η i ^ 2 / firstLength x η)).mpr
    (integrable_coordSq_div_firstLength hxnn hx0 hx1 hx2 i)).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  change (e.repr (ξ : 𝔼 6)) i ^ 2 / firstLength x (e.repr (ξ : 𝔼 6))
    = ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖normalizedHarmonic u (ξ : 𝔼 6)‖
  rw [e.repr_apply_apply, ← hVnorm (ξ : 𝔼 6)]

/-- `⟨e_i, ξ⟩ ⟨e_j, ξ⟩ / |V ξ|` is integrable. -/
theorem frame_integrable_cc_div (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hxnn : ∀ i, 0 ≤ x i) (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2) (i j : Fin 7) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ / ‖normalizedHarmonic u (ξ : 𝔼 6)‖)
      (sphereMeasure (𝔼 6)) := by
  obtain ⟨-, -, -, hVnorm, -⟩ := frame_facts hF hs
  refine ((integrable_comp_isometry_iff e.repr
    (fun η : 𝔼 6 => η i * η j / firstLength x η)).mpr
    (axis_mul_div_integrable hxnn hx0 hx1 hx2 i j)).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  change (e.repr (ξ : 𝔼 6)) i * (e.repr (ξ : 𝔼 6)) j / firstLength x (e.repr (ξ : 𝔼 6))
    = ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ / ‖normalizedHarmonic u (ξ : 𝔼 6)‖
  rw [e.repr_apply_apply, e.repr_apply_apply, ← hVnorm (ξ : 𝔼 6)]

/-- `∫ ⟨e_i, ξ⟩² = 1/7`. -/
theorem sphere_inner_self_sq (i : Fin 7) :
    ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 / 7 := by
  have h := sphere_inner_moment 6 (e i) (e i)
  rw [e.inner_eq_one] at h
  rw [show (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e i⟫ ∂(sphereMeasure (𝔼 6)) from
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      change ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 = ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e i⟫
      rw [real_inner_comm (e i) (ξ : 𝔼 6)]; ring), h]
  norm_num

/-- Measurability of `⟨e_i, ξ⟩ (|V ξ|⁻¹/Γ_i - 1)` on the sphere. -/
theorem measurable_gammaResidual (i : Fin 7) :
    Measurable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1)) := by
  have hc : Measurable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪e i, (ξ : 𝔼 6)⟫ : ℝ)) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have hφ : Measurable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u (ξ : 𝔼 6)‖) :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm.measurable
  exact hc.mul ((hφ.inv.div_const _).sub measurable_const)

/-- Integrability of `h_i²` on the sphere. -/
theorem integrable_gammaResidual_sq (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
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
  change (1 / Γ ^ 2) * (⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2)
      - (2 / Γ) * (⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖) + ⟪e i, (ξ : 𝔼 6)⟫ ^ 2
    = (⟪e i, (ξ : 𝔼 6)⟫ * (‖V (ξ : 𝔼 6)‖⁻¹ / Γ - 1)) ^ 2
  ring

/-- `7 ∫ h_i² = χ_i / Γ_i² - 1`. -/
theorem integral_gammaResidual_sq (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hd : spread x ≤ 1.35) (i : Fin 7) :
    7 * ∫ ξ, (⟪e i, (ξ : 𝔼 6)⟫
        * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1)) ^ 2
      ∂(sphereMeasure (𝔼 6)) = lengthChi x i / lengthGamma x i ^ 2 - 1 := by
  obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
  obtain ⟨hp0, hp1, hp2⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
  obtain ⟨-, hΓform, hχform, -, -⟩ := length_moments hF hs
  have hΓ0 : lengthGamma x i ≠ 0 :=
    ne_of_gt (lengthGamma_pos_and_tangent hxnn hp0 hp1 hp2 hsum7 i).1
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

/-- `h_i ∈ L²`. -/
theorem memLp_gammaResidual (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hd : spread x ≤ 1.35) (i : Fin 7) :
    MemLp (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1)) 2
      (sphereMeasure (𝔼 6)) :=
  (memLp_two_iff_integrable_sq (measurable_gammaResidual i).aestronglyMeasurable).mpr
    (integrable_gammaResidual_sq hF hs hd i)

/-- `∫ h_i h_j = 0` for `i ≠ j`. -/
theorem integral_gammaResidual_mul (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (i j : Fin 7)
    (hij : i ≠ j) :
    ∫ ξ, (⟪e i, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1))
        * (⟪e j, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x j - 1))
      ∂(sphereMeasure (𝔼 6)) = 0 := by
  obtain ⟨-, -, -, -, hmixed⟩ := length_moments hF hs
  have hz := hmixed i j hij
    (fun t => (t⁻¹ / lengthGamma x i - 1) * (t⁻¹ / lengthGamma x j - 1))
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)) hz
  change (⟪e i, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1))
      * (⟪e j, (ξ : 𝔼 6)⟫ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x j - 1))
    = ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫
      * ((‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1)
        * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x j - 1))
  ring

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

/-- Component form of the first-harmonic moment: `(A w (e_i))_α = 7 ∫ ⟨ξ, e_i⟩ (w ξ)_α`. -/
theorem firstHarmonic_coord {w : 𝔼 6 → 𝔼 k}
    (hw : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => w (ξ : 𝔼 6)) (i : Fin 7) (α : Fin (k + 1)) :
    (firstHarmonic w (e i)) α
      = 7 * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * (w (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) := by
  have h7 : (Module.finrank ℝ (𝔼 6) : ℝ) = 7 := by rw [finrank_euclideanSpace_fin]; norm_num
  have hcf : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), e i⟫ : ℝ)) :=
    continuous_subtype_val.inner continuous_const
  have hint : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), e i⟫ • w (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hcf.smul hw)
  have hcomm : (EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ)
        (∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ • w (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * (w (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) := by
    rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj α) hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    change (EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ) (⟪(ξ : 𝔼 6), e i⟫ • w (ξ : 𝔼 6))
      = ⟪(ξ : 𝔼 6), e i⟫ * (w (ξ : 𝔼 6)) α
    simp only [map_smul, EuclideanSpace.coe_proj, smul_eq_mul]
  rw [firstHarmonic_apply w hw (e i), h7]
  change (EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ)
      ((7 : ℝ) • ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ • w (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)))
    = 7 * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * (w (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6))
  rw [map_smul, hcomm, smul_eq_mul]

/-- Component of the sum `u = p + z`. -/
theorem link_coord (ξ : 𝔼 6) (α : Fin (k + 1)) :
    (u ξ) α = (evenPart u ξ) α + (oddPart u ξ) α := by
  rw [← evenPart_add_oddPart (u := u) ξ]
  exact map_add (EuclideanSpace.proj α) (evenPart u ξ) (oddPart u ξ)

/-- Component of `weightedOdd u = ‖V‖ • z`. -/
theorem weightedOdd_coord (ξ : 𝔼 6) (α : Fin (k + 1)) :
    (weightedOdd u ξ) α = ‖normalizedHarmonic u ξ‖ * (oddPart u ξ) α := rfl

/-- Continuity of the `α`-component of `p`. -/
theorem continuous_evenPart_coord (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (evenPart u (ξ : 𝔼 6)) α) :=
  (EuclideanSpace.proj α).continuous.comp (continuous_evenPart_sphere hu)

/-- Continuity of the `α`-component of `z`. -/
theorem continuous_oddPart_coord (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (oddPart u (ξ : 𝔼 6)) α) :=
  (EuclideanSpace.proj α).continuous.comp (continuous_oddPart_sphere hu)

/-- `∫ ⟨e_i, ξ⟩ p_α = 0` by parity. -/
theorem integral_coord_evenPart (i : Fin 7) (α : Fin (k + 1)) :
    ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (evenPart u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) = 0 := by
  refine sphere_integral_eq_zero_of_odd' (f := fun ξ => ⟪e i, ξ⟫ * (evenPart u ξ) α) fun y => ?_
  change ⟪e i, -y⟫ * (evenPart u (-y)) α = -(⟪e i, y⟫ * (evenPart u y) α)
  rw [inner_neg_right, evenPart_neg]; ring

/-- `∫ ⟨e_i, ξ⟩ ⟨e_j, ξ⟩ = δ_ij / 7`. -/
theorem integral_coord_mul (i j : Fin 7) :
    ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6))
      = if i = j then 1 / 7 else 0 := by
  rw [show (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ∂(sphereMeasure (𝔼 6)) from
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      change ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ = ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫
      rw [real_inner_comm (e i) (ξ : 𝔼 6), real_inner_comm (e j) (ξ : 𝔼 6)]),
    sphere_inner_moment 6 (e i) (e j)]
  split_ifs with hij
  · subst hij; rw [e.inner_eq_one]; norm_num
  · rw [e.orthonormal.2 hij]; norm_num

/-- `∫ ⟨e_i, ξ⟩ ⟨e_j, ξ⟩ / |V ξ| = δ_ij Γ_i / 7`. -/
theorem integral_coord_mul_div (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (i j : Fin 7) :
    ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ / ‖normalizedHarmonic u (ξ : 𝔼 6)‖
      ∂(sphereMeasure (𝔼 6)) = if i = j then lengthGamma x i / 7 else 0 := by
  obtain ⟨-, hΓform, -, -, hmixed⟩ := length_moments hF hs
  split_ifs with hij
  · subst hij
    rw [show (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e i, (ξ : 𝔼 6)⟫ / ‖normalizedHarmonic u (ξ : 𝔼 6)‖
          ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ∂(sphereMeasure (𝔼 6)) from
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
        change ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e i, (ξ : 𝔼 6)⟫ / ‖normalizedHarmonic u (ξ : 𝔼 6)‖
          = ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖normalizedHarmonic u (ξ : 𝔼 6)‖
        rw [← pow_two])]
    linarith [hΓform i]
  · have hz := hmixed i j hij (fun t => t⁻¹)
    rw [← hz]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    change ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ / ‖normalizedHarmonic u (ξ : 𝔼 6)‖
      = ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
    rw [div_eq_mul_inv]

/-- `A e_i = 7 ∫ ⟨e_i, ξ⟩ z` component-wise: the first harmonic sees only the odd part. -/
theorem firstHarmonic_coord_oddPart (hu : IsSmoothLink 6 k u) (i : Fin 7) (α : Fin (k + 1)) :
    (firstHarmonic u (e i)) α
      = 7 * ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) := by
  rw [firstHarmonic_coord (continuous_sphere_restrict hu.contDiffOn.continuousOn) i α]
  congr 1
  have step1 : (∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * (u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      change ⟪(ξ : 𝔼 6), e i⟫ * (u (ξ : 𝔼 6)) α = ⟪e i, (ξ : 𝔼 6)⟫ * (u (ξ : 𝔼 6)) α
      rw [real_inner_comm (ξ : 𝔼 6) (e i)])
  rw [step1]
  have hcf : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪e i, (ξ : 𝔼 6)⟫ : ℝ)) :=
    continuous_const.inner continuous_subtype_val
  have hint_p : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ * (evenPart u (ξ : 𝔼 6)) α) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hcf.mul (continuous_evenPart_coord hu α))
  have hint_z : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hcf.mul (continuous_oddPart_coord hu α))
  rw [show (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, (⟪e i, (ξ : 𝔼 6)⟫ * (evenPart u (ξ : 𝔼 6)) α
          + ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α) ∂(sphereMeasure (𝔼 6)) from
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      change ⟪e i, (ξ : 𝔼 6)⟫ * (u (ξ : 𝔼 6)) α
        = ⟪e i, (ξ : 𝔼 6)⟫ * (evenPart u (ξ : 𝔼 6)) α + ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α
      rw [link_coord]; ring), integral_add hint_p hint_z, integral_coord_evenPart i α, zero_add]

end HarmonicMap
