module

public import P2.Isometry
public import HarmonicMap.Defs.SixSphereExterior
public import HarmonicMap.Sphere.RoundHarmonics
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Sphere.Measure

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} (u : (𝔼 6) → 𝔼 k)

/-- `u = p + z` for the even and odd parts. -/
theorem even_add_odd (ξ : 𝔼 6) : evenPart u ξ + oddPart u ξ = u ξ := by
  simp only [evenPart, oddPart]; module

/-- `p(-ξ) = p(ξ)`. -/
theorem evenPart_neg (ξ : 𝔼 6) : evenPart u (-ξ) = evenPart u ξ := by
  simp only [evenPart, neg_neg, add_comm]

/-- `z(-ξ) = -z(ξ)`. -/
theorem oddPart_neg (ξ : 𝔼 6) : oddPart u (-ξ) = -oddPart u ξ := by
  simp only [oddPart, neg_neg]; module

variable {u}

/-- The restriction of `u` after the antipodal map is continuous on the sphere. -/
theorem continuous_comp_neg (hu : IsSmoothLink 6 k u) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => u (-(ξ : 𝔼 6))) := by
  have heq : (fun ξ : sphere (0 : 𝔼 6) 1 => u (-(ξ : 𝔼 6)))
      = fun ξ : sphere (0 : 𝔼 6) 1 => homExt u (-(ξ : 𝔼 6)) := by
    funext ξ
    have h1 : ‖-(ξ : 𝔼 6)‖ = 1 := by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp ξ.2
    simp only [homExt, h1, inv_one, one_smul]
  rw [heq]
  refine hu.contDiffOn.continuousOn.comp_continuous (continuous_neg.comp continuous_subtype_val)
    fun ξ => ?_
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero]
  intro h
  have := mem_sphere_zero_iff_norm.mp ξ.2
  rw [h, norm_zero] at this; norm_num at this

/-- Continuity of `u` on the sphere. -/
theorem continuous_link (hu : IsSmoothLink 6 k u) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6)) :=
  continuous_sphere_restrict hu.contDiffOn.continuousOn

/-- Continuity of the even part on the sphere. -/
theorem continuous_evenPart (hu : IsSmoothLink 6 k u) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u (ξ : 𝔼 6)) := by
  simp only [evenPart]
  exact ((continuous_link hu).add (continuous_comp_neg hu)).const_smul (1 / 2 : ℝ)

/-- Continuity of the odd part on the sphere. -/
theorem continuous_oddPart (hu : IsSmoothLink 6 k u) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u (ξ : 𝔼 6)) := by
  simp only [oddPart]
  exact ((continuous_link hu).sub (continuous_comp_neg hu)).const_smul (1 / 2 : ℝ)

/-- Continuity of `weightedOdd u = ‖V‖ • z` on the sphere. -/
theorem continuous_weightedOdd (hu : IsSmoothLink 6 k u) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => weightedOdd u (ξ : 𝔼 6)) := by
  simp only [weightedOdd]
  exact (((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm).smul
    (continuous_oddPart hu)

/-- `⟨p ξ, z ξ⟩ = 0` on the sphere. -/
theorem inner_evenPart_oddPart (hu : IsSmoothLink 6 k u) {ξ : 𝔼 6} (hξ : ξ ∈ sphere 0 1) :
    ⟪evenPart u ξ, oddPart u ξ⟫ = 0 := by
  have h1 : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  have hneg : -ξ ∈ sphere (0 : 𝔼 6) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp hξ
  have h2 : ‖u (-ξ)‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere (-ξ) hneg)
  simp only [evenPart, oddPart, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
    inner_add_left, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (u (-ξ)) (u ξ), h1, h2]; ring

/-- `‖p ξ‖² + ‖z ξ‖² = 1` on the sphere. -/
theorem normSq_evenPart_add_oddPart (hu : IsSmoothLink 6 k u) {ξ : 𝔼 6} (hξ : ξ ∈ sphere 0 1) :
    ‖evenPart u ξ‖ ^ 2 + ‖oddPart u ξ‖ ^ 2 = 1 := by
  have h1 : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  have hneg : -ξ ∈ sphere (0 : 𝔼 6) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp hξ
  have h2 : ‖u (-ξ)‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere (-ξ) hneg)
  simp only [evenPart, oddPart, norm_smul, mul_pow, Real.norm_eq_abs, norm_add_sq_real,
    norm_sub_sq_real]
  rw [h1, h2]; ring

/-- `‖p ξ‖ ≤ 1` on the sphere. -/
theorem norm_evenPart_le_one (hu : IsSmoothLink 6 k u) {ξ : 𝔼 6} (hξ : ξ ∈ sphere 0 1) :
    ‖evenPart u ξ‖ ≤ 1 := by
  have h := normSq_evenPart_add_oddPart hu hξ
  nlinarith [sq_nonneg ‖oddPart u ξ‖, norm_nonneg (evenPart u ξ), sq_nonneg (‖evenPart u ξ‖ - 1)]

/-- `A e_i = 7 ∫ ⟨ξ, e_i⟩ z` (the first harmonic sees only the odd part). -/
theorem firstHarmonic_eq_moment_odd (hu : IsSmoothLink 6 k u)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) (i : Fin 7) :
    firstHarmonic u (e i)
      = (7 : ℝ) • ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ • oddPart u (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := by
  have hcont := continuous_link hu
  have h7 : (Module.finrank ℝ (𝔼 6) : ℝ) = 7 := by rw [finrank_euclideanSpace_fin]; norm_num
  rw [firstHarmonic_apply u hcont (e i), h7]
  congr 1
  have hc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), e i⟫ : ℝ)) :=
    continuous_subtype_val.inner continuous_const
  have ieven : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪(ξ : 𝔼 6), e i⟫ • evenPart u (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hc.smul (continuous_evenPart hu))
  have iodd : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪(ξ : 𝔼 6), e i⟫ • oddPart u (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hc.smul (continuous_oddPart hu))
  have hzero : ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ • evenPart u (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) = 0 := by
    refine sphere_integral_eq_zero_of_odd' (f := fun ξ => ⟪(ξ : 𝔼 6), e i⟫ • evenPart u ξ)
      fun y => ?_
    rw [evenPart_neg, inner_neg_left, neg_smul]
  calc ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ • u (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, (⟪(ξ : 𝔼 6), e i⟫ • evenPart u (ξ : 𝔼 6)
          + ⟪(ξ : 𝔼 6), e i⟫ • oddPart u (ξ : 𝔼 6)) ∂(sphereMeasure (𝔼 6)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        show ⟪(ξ : 𝔼 6), e i⟫ • u (ξ : 𝔼 6)
          = ⟪(ξ : 𝔼 6), e i⟫ • evenPart u (ξ : 𝔼 6) + ⟪(ξ : 𝔼 6), e i⟫ • oddPart u (ξ : 𝔼 6)
        rw [← smul_add, even_add_odd]
    _ = (∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ • evenPart u (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)))
          + ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ • oddPart u (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) :=
        integral_add ieven iodd
    _ = ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ • oddPart u (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := by rw [hzero, zero_add]

/-- `A = √s V` for the normalized first harmonic. -/
theorem firstHarmonic_eq_smul_normalized (hs : 0 < firstHarmonicMass u) (y : 𝔼 6) :
    firstHarmonic u y = √(firstHarmonicMass u) • normalizedHarmonic u y := by
  rw [normalizedHarmonic]
  simp only [smul_apply, smul_smul]
  rw [mul_inv_cancel₀ (by positivity : √(firstHarmonicMass u) ≠ 0), one_smul]

end HarmonicMap
