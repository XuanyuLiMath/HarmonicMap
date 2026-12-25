module

public import HarmonicMap.SixSphere.ExteriorWedge

/-!
# The mass of `(p - ū) ∧ V` above degree one

`main.tex` lines 3245–3295: the spectral gap for the components of `u ∧ v`, summed over all
components, is at most the defect `𝒥`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- `∑ ‖Π₁(((p - ū) ∧ v)_q)‖² = s ‖Π₁(u_2 ∧ V)‖²`. -/
theorem sum_proj_one_bivector (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u) :
    ∑ q, harmonicComponentSq 6 1
        (fun ξ => bivector (evenPart u ξ - sphereAverage u) (firstHarmonic u ξ) q)
      = firstHarmonicMass u * loweredWedgeMass u := by
  have hq : √(firstHarmonicMass u) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hA : firstHarmonic u = √(firstHarmonicMass u) • normalizedHarmonic u := by
    rw [normalizedHarmonic, smul_smul, mul_inv_cancel₀ hq, one_smul]
  rw [loweredWedgeMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [harmonicComponentSq_eq_normSq, (harmonicProj_one_even_sub_mean hu (firstHarmonic u)).2 q,
    harmonicProj_bivector 1 (firstHarmonic u) (harmonicPart_ae 2) q,
    harmonicProj_bivector 1 (normalizedHarmonic u) (harmonicPart_ae 2) q, hA, wedgeStep_smul_clm,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs.le]

/-- `∑ ∫ ((p - ū) ∧ v)_q² = s ∫ (φ² |p - ū|² - (V · (p - ū))²)`. -/
private theorem sum_integral_bivector (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u) :
    ∑ q, ∫ ξ, bivector (evenPart u ξ - sphereAverage u) (firstHarmonic u (ξ : 𝔼 6)) q ^ 2
        ∂(sphereMeasure (𝔼 6))
      = firstHarmonicMass u * ((∫ ξ, ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2
          * ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ - sphereAverage u⟫ ^ 2
          ∂(sphereMeasure (𝔼 6))) := by
  have hq : √(firstHarmonicMass u) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hA : ∀ ξ, firstHarmonic u ξ = √(firstHarmonicMass u) • normalizedHarmonic u ξ := fun ξ => by
    rw [normalizedHarmonic, smul_apply, smul_smul, mul_inv_cancel₀ hq, one_smul]
  have cp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u ξ - sphereAverage u :=
    (continuous_evenPart_sphere hu).sub continuous_const
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u ξ :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have cA : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u ξ :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have cq : ∀ q : Fin (k + 1) × Fin (k + 1), Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      bivector (evenPart u ξ - sphereAverage u) (firstHarmonic u (ξ : 𝔼 6)) q := fun q => by
    have h1 : ∀ α, Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
        (evenPart u ξ - sphereAverage u) α := fun α =>
      (EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp cp
    have h2 : ∀ α, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u (ξ : 𝔼 6) α := fun α =>
      (EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp cA
    exact (((h1 q.1).mul (h2 q.2)).sub ((h1 q.2).mul (h2 q.1))).div_const (√2)
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2
      * ‖evenPart u ξ - sphereAverage u‖ ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((cV.norm.pow 2).mul (cp.norm.pow 2))
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ - sphereAverage u⟫ : ℝ) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ ((cV.inner cp).pow 2)
  have i3 : ∀ q : Fin (k + 1) × Fin (k + 1), Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      bivector (evenPart u ξ - sphereAverage u) (firstHarmonic u (ξ : 𝔼 6)) q ^ 2)
      (sphereMeasure (𝔼 6)) := fun q => integrable_sphere_of_continuous 6 _ ((cq q).pow 2)
  rw [← integral_finsetSum _ fun q _ => i3 q, ← integral_sub i1 i2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [← EuclideanSpace.real_norm_sq_eq, normSq_bivector, hA, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt hs.le, real_inner_smul_right, mul_pow, Real.sq_sqrt hs.le,
    real_inner_comm]
  ring

/-- The energy of `u ∧ v` minus six times its mass is at most `𝒥`. -/
theorem sum_energy_bivector_le (hu : IsSmoothLink 6 k u) :
    ∑ q, ((∫ ξ, gradNormSq (homExt fun η => bivector (u η) (firstHarmonic u η) q) ξ
          ∂(sphereMeasure (𝔼 6)))
        - 6 * ∫ ξ, bivector (u ξ) (firstHarmonic u (ξ : 𝔼 6)) q ^ 2 ∂(sphereMeasure (𝔼 6)))
      ≤ wedgeDefect u := by
  have hsm := contDiffOn_homExt_bivector hu (firstHarmonic u)
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cA : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u ξ :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have cq : ∀ q, Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      bivector (u ξ) (firstHarmonic u (ξ : 𝔼 6)) q := fun q =>
    continuous_sphere_restrict (hsm q).continuousOn
  have cg : ∀ q, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradNormSq (homExt fun η => bivector (u η) (firstHarmonic u η) q) ξ)
      (sphereMeasure (𝔼 6)) := fun q =>
    integrable_sphere_of_continuousOn 6 _ (continuousOn_gradNormSq (hsm q))
  have cU : ∀ i : Fin 7, Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      conformalField u (EuclideanSpace.single i 1) ξ := fun i =>
    continuous_sphere_restrict (contDiffOn_homExt_conformalField hu.contDiffOn _).continuousOn
  have i1 : ∀ q, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradNormSq (homExt fun η => bivector (u η) (firstHarmonic u η) q) ξ
        - 6 * bivector (u ξ) (firstHarmonic u (ξ : 𝔼 6)) q ^ 2) (sphereMeasure (𝔼 6)) := fun q =>
    (cg q).sub ((integrable_sphere_of_continuous 6 _ ((cq q).pow 2)).const_mul 6)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
    (continuous_finsetSum _ fun i _ => ((cU i).inner cA).pow 2)
  have h1 : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (∑ i, ‖bivector (conformalField u (EuclideanSpace.single i 1) ξ) (firstHarmonic u ξ)
          + bivector (u ξ)
            (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)‖ ^ 2)
        - 6 * ‖bivector (u ξ) (firstHarmonic u (ξ : 𝔼 6))‖ ^ 2
        + ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) (ξ : 𝔼 6),
          firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2
      = (∑ q, (gradNormSq (homExt fun η => bivector (u η) (firstHarmonic u η) q) ξ
          - 6 * bivector (u ξ) (firstHarmonic u (ξ : 𝔼 6)) q ^ 2))
        + ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) (ξ : 𝔼 6),
          firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2 := fun ξ => by
    rw [← sum_gradNormSq_bivector hu (firstHarmonic u) ξ.2, Finset.sum_sub_distrib,
      ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
  rw [wedgeDefect, integral_congr_ae (Filter.Eventually.of_forall h1),
    integral_add (integrable_finsetSum _ fun q _ => i1 q) i2,
    integral_finsetSum _ fun q _ => i1 q]
  have h2 : ∀ q, ∫ ξ, (gradNormSq (homExt fun η => bivector (u η) (firstHarmonic u η) q) ξ
        - 6 * bivector (u ξ) (firstHarmonic u (ξ : 𝔼 6)) q ^ 2) ∂(sphereMeasure (𝔼 6))
      = (∫ ξ, gradNormSq (homExt fun η => bivector (u η) (firstHarmonic u η) q) ξ
          ∂(sphereMeasure (𝔼 6)))
        - 6 * ∫ ξ, bivector (u ξ) (firstHarmonic u (ξ : 𝔼 6)) q ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    fun q => by
      have i4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          6 * bivector (u ξ) (firstHarmonic u (ξ : 𝔼 6)) q ^ 2) (sphereMeasure (𝔼 6)) :=
        (integrable_sphere_of_continuous 6 _ ((cq q).pow 2)).const_mul 6
      rw [integral_sub (cg q) i4, integral_const_mul]
  simp only [h2]
  exact le_add_of_nonneg_right (integral_nonneg fun ξ => Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- The gap for one component of `(p - ū) ∧ v`. -/
private theorem component_gap (hu : IsSmoothLink 6 k u) (q : Fin (k + 1) × Fin (k + 1)) :
    18 * ((∫ ξ, bivector (evenPart u ξ - sphereAverage u) (firstHarmonic u (ξ : 𝔼 6)) q ^ 2
          ∂(sphereMeasure (𝔼 6)))
        - harmonicComponentSq 6 1
          (fun ξ => bivector (evenPart u ξ - sphereAverage u) (firstHarmonic u ξ) q))
      ≤ (∫ ξ, gradNormSq (homExt fun η => bivector (u η) (firstHarmonic u η) q) ξ
          ∂(sphereMeasure (𝔼 6)))
        - 6 * ∫ ξ, bivector (u ξ) (firstHarmonic u (ξ : 𝔼 6)) q ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  obtain ⟨a, ha⟩ := exists_linear_bivector u (firstHarmonic u) q
  have h := odd_part_gap (contDiffOn_homExt_bivector hu (firstHarmonic u) q) a
    (integral_bivector_firstHarmonic hu q)
  simp only [← ha] at h
  exact h

/-- **The exterior mass of the even part above degree one** (`main.tex` lines 3245–3295). -/
theorem exterior_tail_le (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u) :
    (∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 * ‖evenPart u ξ - sphereAverage u‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
      - loweredWedgeMass u - loweredMass u 2
      - (evenContractionMass u - firstHarmonicMass (evenContraction u))
      ≤ wedgeDefect u / (18 * firstHarmonicMass u) := by
  have h1 := (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => component_gap hu q).trans
    (sum_energy_bivector_le hu)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_integral_bivector hu hs,
    sum_proj_one_bivector hu hs, integral_sq_contraction_mean hu] at h1
  rw [le_div_iff₀ (by positivity)]
  linarith

end HarmonicMap
