module

public import HarmonicMap.Defs.RoundHarmonics
public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Sphere.RoundHarmonics
public import HarmonicMap.Sphere.SpectralGap

/-!
# The energy defect (`eq:defect`)

`main.tex` lines 341–354, general `d` and general (finite-dimensional) target. For a smooth `u`
on `S^d` with mean `ū` and first harmonic `v`,
`E - d (∫‖u‖² - ‖ū‖²) ≥ (d + 2) ∫ ‖u - ū - v‖²` (the paper's `E - dc ≥ (d + 2)(c - s)`), and the
equality case: `E ≤ d (∫‖u‖² - ‖ū‖²)` forces `u = ū + v` on the sphere.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Laplacian

@[expose] public section

namespace HarmonicMap

/-- Orthogonal energy split `E = d ∫ ‖v‖² + ∫ |∇w|²` for `u = ū + v + w`. -/
theorem energy_split_firstHarmonic (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (u : EuclideanSpace ℝ (Fin (d + 1)) → F) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (d : ℝ) * (∫ ξ, ‖firstHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) +
        ∫ ξ, gradNormSq (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- Smoothness of `homExt v` (`v = firstHarmonic u`) and `homExt w` (`w = residual`) off `0`.
  have hsmv : ContDiffOn ℝ ∞ (homExt (⇑(firstHarmonic u)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    contDiffOn_homExt_of_contDiffOn (firstHarmonic u).contDiff.contDiffOn
  have hsmw : ContDiffOn ℝ ∞
      (homExt (fun η => u η - sphereAverage u - firstHarmonic u η))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    change ContDiffOn ℝ ∞
      (fun x => homExt u x - sphereAverage u - homExt (⇑(firstHarmonic u)) x)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))
    exact (hu.sub contDiffOn_const).sub hsmv
  -- Pointwise differentiability off the origin.
  have hdv : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      DifferentiableAt ℝ (homExt (⇑(firstHarmonic u))) (↑ξ) := by
    intro ξ
    have hx : (↑ξ : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := ne_zero_of_mem_unit_sphere ξ
    exact (hsmv.differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (by simpa using hx))
  have hdw : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      DifferentiableAt ℝ (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) (↑ξ) := by
    intro ξ
    have hx : (↑ξ : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := ne_zero_of_mem_unit_sphere ξ
    exact (hsmw.differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (by simpa using hx))
  -- Decomposition `homExt u = ū + (homExt v + homExt w)` drops the constant from the energy.
  have hconst : gradNormSq (homExt u)
      = gradNormSq (homExt (⇑(firstHarmonic u))
          + homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) := by
    have hdecomp : homExt u
        = fun x => sphereAverage u
            + (homExt (⇑(firstHarmonic u))
                + homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) x := by
      funext x
      simp only [homExt, Pi.add_apply]
      abel
    rw [hdecomp, gradNormSq_const_add (sphereAverage u)
      (homExt (⇑(firstHarmonic u)) + homExt (fun η => u η - sphereAverage u - firstHarmonic u η))]
  -- Pointwise polarization on the sphere.
  have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      gradNormSq (homExt u) (↑ξ)
        = gradNormSq (homExt (⇑(firstHarmonic u))) (↑ξ)
          + 2 * gradInner (homExt (⇑(firstHarmonic u)))
              (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) (↑ξ)
          + gradNormSq (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) (↑ξ) := by
    intro ξ
    rw [hconst]
    exact gradNormSq_add (homExt (⇑(firstHarmonic u)))
      (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) (↑ξ) (hdv ξ) (hdw ξ)
  -- Integrability of the three densities (continuous off the origin).
  have hIntA : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        gradNormSq (homExt (⇑(firstHarmonic u))) (↑ξ))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have hc : ContinuousOn (gradNormSq (homExt (⇑(firstHarmonic u))))
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
      have he : gradNormSq (homExt (⇑(firstHarmonic u)))
          = gradInner (homExt (⇑(firstHarmonic u))) (homExt (⇑(firstHarmonic u))) := by
        funext x; exact (gradInner_self _ _).symm
      rw [he]
      exact continuousOn_gradInner hsmv hsmv isOpen_compl_singleton
    exact integrable_sphere_of_continuousOn d _ hc
  have hIntB : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        gradInner (homExt (⇑(firstHarmonic u)))
          (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) (↑ξ))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuousOn d _ (continuousOn_gradInner hsmv hsmw isOpen_compl_singleton)
  have hIntC : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        gradNormSq (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) (↑ξ))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have hc : ContinuousOn
        (gradNormSq (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)))
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
      have he : gradNormSq (homExt (fun η => u η - sphereAverage u - firstHarmonic u η))
          = gradInner (homExt (fun η => u η - sphereAverage u - firstHarmonic u η))
              (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) := by
        funext x; exact (gradInner_self _ _).symm
      rw [he]
      exact continuousOn_gradInner hsmw hsmw isOpen_compl_singleton
    exact integrable_sphere_of_continuousOn d _ hc
  -- `∫ |∇ homExt v|² = d ∫ ‖v‖²` via extrinsic Green and the eigenvalue `λ₁ = d`.
  have hIA : (∫ ξ, gradNormSq (homExt (⇑(firstHarmonic u))) (↑ξ)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = (d : ℝ) * ∫ ξ, ‖firstHarmonic u (↑ξ)‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have e1 : (∫ ξ, gradNormSq (homExt (⇑(firstHarmonic u))) (↑ξ)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        = ∫ ξ, gradInner (homExt (⇑(firstHarmonic u))) (homExt (⇑(firstHarmonic u))) (↑ξ)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integral_congr_ae (Filter.Eventually.of_forall (fun ξ => (gradInner_self _ _).symm))
    rw [e1, sphere_green_identity d (⇑(firstHarmonic u)) (⇑(firstHarmonic u)) hsmv hsmv]
    have key : (∫ ξ, ⟪Δ (homExt (⇑(firstHarmonic u))) (↑ξ), (firstHarmonic u) (↑ξ)⟫
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        = -(d : ℝ) * ∫ ξ, ‖firstHarmonic u (↑ξ)‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
      simp only []
      have hlap : Δ (homExt (⇑(firstHarmonic u))) (↑ξ : EuclideanSpace ℝ (Fin (d + 1)))
          = (-((Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) : ℝ) - 1)) •
              (firstHarmonic u) (↑ξ) :=
        laplacian_homExt_linear (firstHarmonic u) (↑ξ) ξ.2
      rw [hlap, real_inner_smul_left, real_inner_self_eq_norm_sq, finrank_euclideanSpace_fin]
      push_cast; ring
    rw [key]; ring
  -- Cross term `2 ∫ ⟨∇ homExt v, ∇ homExt w⟩ = 0` (Green, `λ₁ = d`, residual moments).
  have hIB : (∫ ξ, gradInner (homExt (⇑(firstHarmonic u)))
        (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) (↑ξ)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = 0 := by
    rw [sphere_green_identity d (⇑(firstHarmonic u))
        (fun η => u η - sphereAverage u - firstHarmonic u η) hsmv hsmw]
    have key : (∫ ξ, ⟪Δ (homExt (⇑(firstHarmonic u))) (↑ξ),
          (fun η => u η - sphereAverage u - firstHarmonic u η) (↑ξ)⟫
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        = -(d : ℝ) * ∫ ξ, ⟪firstHarmonic u (↑ξ),
            u (↑ξ) - sphereAverage u - firstHarmonic u (↑ξ)⟫
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
      simp only []
      have hlap : Δ (homExt (⇑(firstHarmonic u))) (↑ξ : EuclideanSpace ℝ (Fin (d + 1)))
          = (-((Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) : ℝ) - 1)) •
              (firstHarmonic u) (↑ξ) :=
        laplacian_homExt_linear (firstHarmonic u) (↑ξ) ξ.2
      rw [hlap, real_inner_smul_left, finrank_euclideanSpace_fin]
      push_cast; ring
    rw [key, firstHarmonic_inner_residual_zero d u hu]; ring
  -- Assemble by linearity of the integral.
  have hsplitA : (∫ ξ, (gradNormSq (homExt (⇑(firstHarmonic u))) (↑ξ)
        + 2 * gradInner (homExt (⇑(firstHarmonic u)))
            (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) (↑ξ)
        + gradNormSq (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) (↑ξ))
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = (∫ ξ, (gradNormSq (homExt (⇑(firstHarmonic u))) (↑ξ)
            + 2 * gradInner (homExt (⇑(firstHarmonic u)))
                (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) (↑ξ))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ∫ ξ, gradNormSq (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) (↑ξ)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_add (hIntA.add (hIntB.const_mul 2)) hIntC
  have hsplitB : (∫ ξ, (gradNormSq (homExt (⇑(firstHarmonic u))) (↑ξ)
        + 2 * gradInner (homExt (⇑(firstHarmonic u)))
            (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) (↑ξ))
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = (∫ ξ, gradNormSq (homExt (⇑(firstHarmonic u))) (↑ξ)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ∫ ξ, 2 * gradInner (homExt (⇑(firstHarmonic u)))
            (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) (↑ξ)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_add hIntA (hIntB.const_mul 2)
  have hsplitC : (∫ ξ, 2 * gradInner (homExt (⇑(firstHarmonic u)))
        (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) (↑ξ)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = 2 * ∫ ξ, gradInner (homExt (⇑(firstHarmonic u)))
          (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) (↑ξ)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_const_mul 2 _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), hsplitA, hsplitB, hsplitC, hIA, hIB]
  ring

/-- `eq:defect`: `(d + 2) ∫ ‖u - ū - v‖² ≤ E - d (∫ ‖u‖² - ‖ū‖²)`. -/
theorem energy_defect_ge (d : ℕ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (u : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    ((d : ℝ) + 2) * ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ≤
      ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) -
        d * (∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) -
          ‖sphereAverage u‖ ^ 2) := by
  -- Pythagoras on the sphere: `∫‖u‖² − ‖ū‖² = ∫‖v‖² + ∫‖w‖²` (`c = s + W`).
  have hpyth := sphere_pythagoras d u hu
  -- Orthogonal energy split: `E = d ∫‖v‖² + ∫|∇w|²` (`E = d·s + Eᵥᵥ`).
  have hsplit := energy_split_firstHarmonic d u hu
  -- The degree-1 moments of the residual `w = u − ū − v` vanish (`h0`, `h1`).
  have hmoments := firstHarmonic_residual_moments d u hu
  -- `homExt w = homExt u − ū − homExt v` is `C^∞` off the origin (as in `eq_affine_of_energy_le`).
  have hsmooth : ContDiffOn ℝ ∞
      (homExt (fun η => u η - sphereAverage u - firstHarmonic u η))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have h1 : ContDiffOn ℝ ∞ (homExt (⇑(firstHarmonic u)))
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
      contDiffOn_homExt_of_contDiffOn (firstHarmonic u).contDiff.contDiffOn
    change ContDiffOn ℝ ∞
      (fun x => homExt u x - sphereAverage u - homExt (⇑(firstHarmonic u)) x)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))
    exact (hu.sub contDiffOn_const).sub h1
  -- Spectral gap `λ₂ = 2(d + 1)` on the residual: `2(d + 1) ∫‖w‖² ≤ ∫|∇w|²`.
  have hgap : 2 * ((d : ℝ) + 1) *
        ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ≤
      ∫ ξ, gradNormSq (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    spectral_gap d (fun η => u η - sphereAverage u - firstHarmonic u η)
      hsmooth hmoments.1 hmoments.2
  -- `E − d(c) = (d·s + Eᵥᵥ) − d(s + W) = Eᵥᵥ − d·W ≥ (d + 2)·W` by the gap.
  rw [hpyth, hsplit]
  nlinarith [hgap]

/-- Equality case of `eq:defect`: if `E ≤ d (∫ ‖u‖² - ‖ū‖²)` then `u = ū + v` on `S^d`. -/
theorem eq_affine_of_energy_le (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (u : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (hE : ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ≤
      d * (∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) -
        ‖sphereAverage u‖ ^ 2)) :
    ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      u ξ = sphereAverage u + firstHarmonic u ξ := by
  -- Residual `w = u - ū - v`. `energy_defect_ge` together with the energy bound `hE`
  -- forces `(d + 2) ∫ ‖w‖² ≤ 0`, hence `∫ ‖w‖² = 0`.
  have hdefect := energy_defect_ge d u hu
  have hJ_nonneg : 0 ≤ ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_nonneg fun ξ => by positivity
  have hzero : ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
    have hJ_nonpos : ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ≤ 0 := by
      by_contra hc
      have hpos : (0 : ℝ) < ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := not_le.mp hc
      have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
      nlinarith [hdefect, hE, hpos, hd2]
    exact le_antisymm hJ_nonpos hJ_nonneg
  -- `homExt w = homExt u - ū - homExt v` is `C^∞` off the origin.
  have hsmooth : ContDiffOn ℝ ∞
      (homExt (fun η => u η - sphereAverage u - firstHarmonic u η))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have h1 : ContDiffOn ℝ ∞ (homExt (⇑(firstHarmonic u)))
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
      contDiffOn_homExt_of_contDiffOn (firstHarmonic u).contDiff.contDiffOn
    change ContDiffOn ℝ ∞
      (fun x => homExt u x - sphereAverage u - homExt (⇑(firstHarmonic u)) x)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))
    exact (hu.sub contDiffOn_const).sub h1
  -- The residual vanishes pointwise on the sphere; rearrange.
  have hvanish := vanish_of_integral_normSq_zero d
    (fun η => u η - sphereAverage u - firstHarmonic u η) hsmooth hzero
  intro ξ hξ
  have hwξ : u ξ - sphereAverage u - firstHarmonic u ξ = 0 := hvanish ξ hξ
  rw [sub_sub, sub_eq_zero] at hwξ
  exact hwξ

end HarmonicMap
