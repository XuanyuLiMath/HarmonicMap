module

public import HarmonicMap.SixSphere.MatchedTest
public import HarmonicMap.SixSphere.MeanEnergy
public import HarmonicMap.Link.ColumnForms
public import HarmonicMap.Sphere.FirstMoment

/-!
# Pairings of the test array for a real trace dimension

`main.tex` lines 1408–1431 and 1517–1523. Integrals of a linear function against the derivative of a
link, and the reduced forms that contain the mean `ū` or two linear maps, for every real trace
dimension `r`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {d k : ℕ}

section General

variable {u : (𝔼 d) → 𝔼 k}

/-- `⟨∇u, ∇(Lξ)⟩ = du : L = ∑ ⟨Z_{e_i}, L e_i⟩` on the sphere (the block `htr` of (E.A3)). -/
theorem gradInner_homExt_clm (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (L : (𝔼 d) →L[ℝ] 𝔼 k)
    {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    gradInner (homExt u) (homExt fun ζ => L ζ) ξ
      = ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, L (EuclideanSpace.single i 1)⟫ := by
  rw [gradInner]
  exact sum_inner_conformalField_clm hu L hξ

/-- `∫ ⟨ξ,g⟩ ⟨Z_a ξ, b⟩ = (d+1) ∫ ⟨ξ,a⟩⟨ξ,g⟩⟨u,b⟩ - ⟨a,g⟩⟨ū,b⟩` for a direction `a` and a constant
target vector `b`, where `Z_a = conformalField u a`. -/
theorem integral_inner_mul_conformalField (hu : IsSmoothLink d k u) (g a : 𝔼 d) (b : 𝔼 k) :
    ∫ ξ, ⟪(ξ : 𝔼 d), g⟫ * ⟪conformalField u a ξ, b⟫ ∂(sphereMeasure (𝔼 d))
      = (d + 1) * (∫ ξ, ⟪(ξ : 𝔼 d), a⟫ * (⟪(ξ : 𝔼 d), g⟫ * ⟪u ξ, b⟫) ∂(sphereMeasure (𝔼 d)))
        - ⟪a, g⟫ * ⟪sphereAverage u, b⟫ := by
  have hU := hu.contDiffOn
  have hρc : ContDiffOn ℝ ∞ (homExt fun ζ : 𝔼 d => (⟪ζ, g⟫ : ℝ)) {0}ᶜ := by
    have := contDiffOn_homExt_clm (d := d) (innerSL ℝ g)
    simpa only [innerSL_apply_apply, real_inner_comm] using this
  have hσc : ContDiffOn ℝ ∞ (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) {0}ᶜ :=
    hU.inner ℝ contDiffOn_const
  have hφc : ContDiffOn ℝ ∞ (homExt fun ζ : 𝔼 d => ⟪ζ, g⟫ * ⟪u ζ, b⟫) {0}ᶜ := hρc.mul hσc
  -- the pointwise derivative of `homExt φ` in direction `a`.
  have hpt : ∀ ξ : sphere (0 : 𝔼 d) 1,
      fderiv ℝ (homExt fun ζ : 𝔼 d => (⟪ζ, g⟫ : ℝ) * ⟪u ζ, b⟫) ξ a
        = (⟪a, g⟫ - ⟪(ξ : 𝔼 d), a⟫ * ⟪(ξ : 𝔼 d), g⟫) * ⟪u ξ, b⟫
          + ⟪(ξ : 𝔼 d), g⟫ * ⟪conformalField u a ξ, b⟫ := fun ξ => by
    have hξn : ‖(ξ : 𝔼 d)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have h1 := hasFDerivAt_homExt_sphere hρc ξ.2
    have h2 := hasFDerivAt_homExt_sphere hσc ξ.2
    have hmul := h1.mul h2
    have vρ : (homExt fun ζ : 𝔼 d => (⟪ζ, g⟫ : ℝ)) (ξ : 𝔼 d) = ⟪(ξ : 𝔼 d), g⟫ := by
      simp [homExt, hξn]
    have vσ : (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) (ξ : 𝔼 d) = ⟪u ξ, b⟫ := by simp [homExt, hξn]
    have hρa : fderiv ℝ (homExt fun ζ : 𝔼 d => (⟪ζ, g⟫ : ℝ)) (ξ : 𝔼 d) a
        = ⟪a, g⟫ - ⟪(ξ : 𝔼 d), a⟫ * ⟪(ξ : 𝔼 d), g⟫ := by
      have key := conformalField_clm (innerSL ℝ g) a ξ.2
      simp only [conformalField, innerSL_apply_apply, smul_eq_mul] at key
      rw [show (fun ζ : 𝔼 d => (⟪ζ, g⟫ : ℝ)) = (fun ζ => (⟪g, ζ⟫ : ℝ)) from
          funext fun ζ => real_inner_comm g ζ, key, real_inner_comm a g,
        real_inner_comm (ξ : 𝔼 d) g]
    have hσa : fderiv ℝ (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) (ξ : 𝔼 d) a
        = ⟪conformalField u a ξ, b⟫ := by
      have hfi := fderiv_homExt_inner hU (f := fun _ : 𝔼 d => b) contDiffOn_const ξ.2 a
      have hz : conformalField (fun _ : 𝔼 d => b) a (ξ : 𝔼 d) = 0 := by
        have : homExt (fun _ : 𝔼 d => b) = fun _ => b := rfl
        simp [conformalField, this]
      simp only [hz, inner_zero_right, add_zero] at hfi
      exact hfi
    have hfd : fderiv ℝ (homExt fun ζ : 𝔼 d => (⟪ζ, g⟫ : ℝ) * ⟪u ζ, b⟫) (ξ : 𝔼 d)
        = (homExt fun ζ : 𝔼 d => (⟪ζ, g⟫ : ℝ)) (ξ : 𝔼 d)
            • fderiv ℝ (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) (ξ : 𝔼 d)
          + (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) (ξ : 𝔼 d)
            • fderiv ℝ (homExt fun ζ : 𝔼 d => (⟪ζ, g⟫ : ℝ)) (ξ : 𝔼 d) := hmul.fderiv
    rw [(congrArg (fun T => T a) hfd), add_apply,
      smul_apply, smul_apply, vρ, vσ, hρa, hσa,
      smul_eq_mul, smul_eq_mul]
    ring
  -- continuity / integrability
  have cu : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => u ξ :=
    continuous_sphere_restrict hU.continuousOn
  have cg : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => (⟪(ξ : 𝔼 d), g⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have ca : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => (⟪(ξ : 𝔼 d), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have cb : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => (⟪u ξ, b⟫ : ℝ) := cu.inner continuous_const
  have cZ : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => (⟪conformalField u a ξ, b⟫ : ℝ) :=
    (continuous_sphere_restrict ((contDiffOn_homExt_conformalField hU a).continuousOn)).inner
      continuous_const
  have iZ : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ⟪(ξ : 𝔼 d), g⟫ * ⟪conformalField u a ξ, b⟫)
      (sphereMeasure (𝔼 d)) := integrable_sphere_of_continuous d _ (cg.mul cZ)
  have iI : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      ⟪(ξ : 𝔼 d), a⟫ * (⟪(ξ : 𝔼 d), g⟫ * ⟪u ξ, b⟫)) (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuous d _ (ca.mul (cg.mul cb))
  have ib : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => (⟪u ξ, b⟫ : ℝ)) (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuous d _ cb
  have iρ : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      (⟪a, g⟫ - ⟪(ξ : 𝔼 d), a⟫ * ⟪(ξ : 𝔼 d), g⟫) * ⟪u ξ, b⟫) (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuous d _ ((continuous_const.sub (ca.mul cg)).mul cb)
  have hub : ∫ ξ, (⟪u ξ, b⟫ : ℝ) ∂(sphereMeasure (𝔼 d)) = ⟪sphereAverage u, b⟫ := by
    have h := sphereAverage_inner hU b
    rw [real_inner_comm b (sphereAverage u), ← h, sphereAverage]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => real_inner_comm _ _)
  -- the main integral identity, beta-reduced
  have hmain := sphere_integral_fderiv_homExt_apply hφc a
  have hRHS : (d : ℝ) * ∫ ξ, ⟪(ξ : 𝔼 d), a⟫ * (fun ζ : 𝔼 d => (⟪ζ, g⟫ : ℝ) * ⟪u ζ, b⟫) ξ
        ∂(sphereMeasure (𝔼 d))
      = (d : ℝ) * ∫ ξ, ⟪(ξ : 𝔼 d), a⟫ * (⟪(ξ : 𝔼 d), g⟫ * ⟪u ξ, b⟫) ∂(sphereMeasure (𝔼 d)) := rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add iρ iZ, hRHS] at hmain
  have e1 : ∫ ξ, (⟪a, g⟫ - ⟪(ξ : 𝔼 d), a⟫ * ⟪(ξ : 𝔼 d), g⟫) * ⟪u ξ, b⟫ ∂(sphereMeasure (𝔼 d))
      = ⟪a, g⟫ * ⟪sphereAverage u, b⟫
        - ∫ ξ, ⟪(ξ : 𝔼 d), a⟫ * (⟪(ξ : 𝔼 d), g⟫ * ⟪u ξ, b⟫) ∂(sphereMeasure (𝔼 d)) := by
    have e1' : (fun ξ : sphere (0 : 𝔼 d) 1 =>
          (⟪a, g⟫ - ⟪(ξ : 𝔼 d), a⟫ * ⟪(ξ : 𝔼 d), g⟫) * ⟪u ξ, b⟫)
        = fun ξ : sphere (0 : 𝔼 d) 1 =>
            ⟪a, g⟫ * ⟪u ξ, b⟫ - ⟪(ξ : 𝔼 d), a⟫ * (⟪(ξ : 𝔼 d), g⟫ * ⟪u ξ, b⟫) := by
      funext ξ; ring
    rw [e1', integral_sub (ib.const_mul _) iI, integral_const_mul, hub]
  rw [e1] at hmain
  linarith

end General

variable {u : (𝔼 6) → 𝔼 k}

/-- `∫ ⟨ξ,g⟩ (du : M) = 7 ∫ ⟨ξ,g⟩ ⟨u - ū, M ξ⟩`. -/
theorem integral_inner_mul_sum_conformalField (hu : IsSmoothLink 6 k u) (g : 𝔼 6)
    (M : (𝔼 6) →L[ℝ] 𝔼 k) :
    ∫ ξ, ⟪(ξ : 𝔼 6), g⟫
        * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, M (EuclideanSpace.single i 1)⟫
        ∂(sphereMeasure (𝔼 6))
      = 7 * ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ - sphereAverage u, M ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
  have hU := hu.contDiffOn
  have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), g⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hU.continuousOn
  -- `M ζ = ∑ ζ_i M e_i`, so `∑ ⟨ζ,e_i⟩⟨y,M e_i⟩ = ⟨y, M ζ⟩`
  have hMsum : ∀ (y : 𝔼 k) (ζ : 𝔼 6),
      ∑ i, ⟪(ζ : 𝔼 6), EuclideanSpace.single i 1⟫ * ⟪y, M (EuclideanSpace.single i 1)⟫
        = ⟪y, M ζ⟫ := fun y ζ => by
    have h : M ζ = ∑ i, ζ i • M (EuclideanSpace.single i 1) := by
      conv_lhs => rw [← sum_single_eq ζ]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul M _ _
    rw [h, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp
  -- integrability per `i`
  have cZ : ∀ i, Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪conformalField u (EuclideanSpace.single i 1) ξ, M (EuclideanSpace.single i 1)⟫ : ℝ) :=
    fun i => (continuous_sphere_restrict
      ((contDiffOn_homExt_conformalField hU _).continuousOn)).inner continuous_const
  have ci : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), EuclideanSpace.single i 1⟫
      * (⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, M (EuclideanSpace.single i 1)⟫)) (sphereMeasure (𝔼 6)) := fun i =>
    integrable_sphere_of_continuous 6 _
      ((continuous_subtype_val.inner continuous_const).mul (cg.mul (cu.inner continuous_const)))
  have cZi : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), g⟫
      * ⟪conformalField u (EuclideanSpace.single i 1) ξ, M (EuclideanSpace.single i 1)⟫)
      (sphereMeasure (𝔼 6)) := fun i => integrable_sphere_of_continuous 6 _ (cg.mul (cZ i))
  -- pull the sum out of the integral, then use the previous lemma termwise
  rw [show (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), g⟫
        * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, M (EuclideanSpace.single i 1)⟫)
      = fun ξ : sphere (0 : 𝔼 6) 1 => ∑ i, ⟪(ξ : 𝔼 6), g⟫
        * ⟪conformalField u (EuclideanSpace.single i 1) ξ, M (EuclideanSpace.single i 1)⟫ from
      funext fun ξ => by rw [Finset.mul_sum],
    integral_finsetSum _ fun i _ => cZi i]
  simp_rw [integral_inner_mul_conformalField hu g (EuclideanSpace.single _ 1)
    (M (EuclideanSpace.single _ 1))]
  -- `∑ i (7 I_i - J_i) = 7 ∑ I_i - ∑ J_i`
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- `∑ I_i = ∫ ⟨ξ,g⟩ ⟨u, Mξ⟩`
  have eA : ∑ i, ∫ ξ, ⟪(ξ : 𝔼 6), EuclideanSpace.single i 1⟫
        * (⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, M (EuclideanSpace.single i 1)⟫) ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, M ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
    have eApt : ∀ ξ : sphere (0 : 𝔼 6) 1, (∑ i, ⟪(ξ : 𝔼 6), EuclideanSpace.single i 1⟫
          * (⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, M (EuclideanSpace.single i 1)⟫))
        = ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, M ξ⟫ := fun ξ => by
      rw [← hMsum (u ξ) ξ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← integral_finsetSum _ fun i _ => ci i]
    exact integral_congr_ae (Filter.Eventually.of_forall eApt)
  -- `∑ J_i = ⟨ū, M g⟩ = 7 ∫ ⟨ξ,g⟩ ⟨ū, Mξ⟩`
  have eB : ∑ i, ⟪EuclideanSpace.single i 1, g⟫ * ⟪sphereAverage u, M (EuclideanSpace.single i 1)⟫
      = 7 * ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪sphereAverage u, M ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
    have hs : ∑ i, ⟪EuclideanSpace.single i 1, g⟫ * ⟪sphereAverage u, M (EuclideanSpace.single i 1)⟫
        = ⟪sphereAverage u, M g⟫ := by
      rw [← hMsum (sphereAverage u) g]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm g (EuclideanSpace.single i 1)]
    rw [hs]
    have hmom : ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪sphereAverage u, M ξ⟫ ∂(sphereMeasure (𝔼 6))
        = ⟪sphereAverage u, M g⟫ / 7 := by
      have hconv : ∀ ξ : sphere (0 : 𝔼 6) 1, (⟪(ξ : 𝔼 6), g⟫ : ℝ) * ⟪sphereAverage u, M ξ⟫
          = ⟪(ξ : 𝔼 6), g⟫ * ⟪(ξ : 𝔼 6), M.adjoint (sphereAverage u)⟫ := fun ξ => by
        rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm (sphereAverage u) (M ξ)]
      rw [integral_congr_ae (Filter.Eventually.of_forall hconv),
        sphere_inner_moment 6 g (M.adjoint (sphereAverage u)),
        ContinuousLinearMap.adjoint_inner_right, real_inner_comm (M g) (sphereAverage u)]
      norm_num
    rw [hmom]; ring
  rw [eA, eB]
  -- combine
  have hsub : ∀ ξ : sphere (0 : 𝔼 6) 1, (⟪(ξ : 𝔼 6), g⟫ : ℝ) * ⟪u ξ - sphereAverage u, M ξ⟫
      = ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, M ξ⟫ - ⟪(ξ : 𝔼 6), g⟫ * ⟪sphereAverage u, M ξ⟫ := fun ξ => by
    rw [inner_sub_left]; ring
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), g⟫ : ℝ) * ⟪u ξ, M ξ⟫)
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      (cg.mul (cu.inner (M.continuous.comp continuous_subtype_val)))
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), g⟫ : ℝ) * ⟪sphereAverage u, M ξ⟫)
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      (cg.mul (continuous_const.inner (M.continuous.comp continuous_subtype_val)))
  rw [show (7 : ℝ) * ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ - sphereAverage u, M ξ⟫ ∂(sphereMeasure (𝔼 6))
      = 7 * ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, M ξ⟫ ∂(sphereMeasure (𝔼 6))
        - 7 * ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪sphereAverage u, M ξ⟫ ∂(sphereMeasure (𝔼 6)) from by
      rw [← mul_sub, ← integral_sub i1 i2]
      exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall hsub))]
  push_cast; ring

/-- Smoothness of `⟨·,g⟩`. -/
theorem contDiffOn_homExt_innerLeft (g : 𝔼 6) :
    ContDiffOn ℝ ∞ (homExt fun ζ : 𝔼 6 => (⟪ζ, g⟫ : ℝ)) {0}ᶜ := by
  have := contDiffOn_homExt_clm (d := 6) (innerSL ℝ g)
  simpa only [innerSL_apply_apply, real_inner_comm] using this

/-- General-`r` forms of `Y_ū` (the general-`r` `reducedBilin_average`). -/
theorem reducedBilin_average_r (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (r : ℝ) (M : (𝔼 6) →L[ℝ] 𝔼 k) :
    reducedBilin (d := 6) r (hShift 6) u (fun _ => sphereAverage u) 0 u M
        = 6.25 * r * ‖sphereAverage u‖ ^ 2 ∧
      reducedTrace (d := 6) r (hShift 6) u (fun _ => sphereAverage u) 0
        = 6.25 * (‖sphereAverage u‖ ^ 2
          + (r - 1) * ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) ∧
      ∀ L : (𝔼 6) →L[ℝ] 𝔼 k,
        reducedBilin (d := 6) r (hShift 6) u (fun _ => sphereAverage u) 0 (fun ξ => L ξ) M
          = 6.25 * ((r - 1)
            * ∫ ξ, ⟪u ξ, sphereAverage u⟫ * ⟪u ξ, L ξ⟫ ∂(sphereMeasure (𝔼 6))) := by
  have hs : hShift 6 = 6.25 := by norm_num [hShift]
  have huc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hc : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 6 => sphereAverage u) {0}ᶜ := contDiffOn_const
  have hq : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, sphereAverage u⟫ : ℝ) :=
    huc.inner continuous_const
  have h1 : ∫ ξ, (⟪u ξ, sphereAverage u⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) = ‖sphereAverage u‖ ^ 2 := by
    have h := sphereAverage_inner hu.contDiffOn (sphereAverage u)
    rw [real_inner_self_eq_norm_sq] at h
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => real_inner_comm _ _)
  refine ⟨?_, ?_, fun L => ?_⟩
  · rw [reducedBilin_const hu hharm r _ _ hu.contDiffOn, hs]
    have h2 : ∫ ξ, (⟪sphereAverage u, u ξ⟫
          + (r - 1) * (⟪u ξ, sphereAverage u⟫ * ⟪u ξ, u ξ⟫)) ∂(sphereMeasure (𝔼 6))
        = ∫ ξ, r * ⟪u ξ, sphereAverage u⟫ ∂(sphereMeasure (𝔼 6)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      have hn : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
      simp only [real_inner_self_eq_norm_sq, hn, real_inner_comm (sphereAverage u)]
      rw [real_inner_comm]; ring
    rw [h2, integral_const_mul, h1]; ring
  · rw [← reducedBilin_diag, reducedBilin_const hu hharm r _ _ hc, hs]
    have h2 : ∫ ξ, (⟪sphereAverage u, sphereAverage u⟫
          + (r - 1) * (⟪u ξ, sphereAverage u⟫ * ⟪u ξ, sphereAverage u⟫)) ∂(sphereMeasure (𝔼 6))
        = ‖sphereAverage u‖ ^ 2
          + (r - 1) * ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
      have i2 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
          ((r : ℝ) - 1) * (⟪u ξ, sphereAverage u⟫ * ⟪u ξ, sphereAverage u⟫) :=
        continuous_const.mul (hq.mul hq)
      rw [integral_add (integrable_const _) (integrable_sphere_of_continuous 6 _ i2),
        integral_const_mul]
      simp [pow_two]
    rw [h2]
  · rw [reducedBilin_const hu hharm r _ _ (contDiffOn_homExt_clm (d := 6) L), hs]
    have hLc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => L ξ :=
      L.continuous.comp continuous_subtype_val
    have h2 : ∫ ξ, (⟪sphereAverage u, L ξ⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) = 0 := by
      have h := sphere_inner_mean_zero 6 (L.adjoint (sphereAverage u))
      simp only [ContinuousLinearMap.adjoint_inner_right] at h
      simpa only [real_inner_comm] using h
    have i1 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪sphereAverage u, L ξ⟫ : ℝ) :=
      continuous_const.inner hLc
    have i2 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
        ((r : ℝ) - 1) * (⟪u ξ, sphereAverage u⟫ * ⟪u ξ, L ξ⟫) :=
      continuous_const.mul (hq.mul (huc.inner hLc))
    rw [integral_add (integrable_sphere_of_continuous 6 _ i1)
      (integrable_sphere_of_continuous 6 _ i2), h2, integral_const_mul, zero_add]

/-- The reduced trace of a general array `Y_L + C_M` with linear `L`. -/
theorem reducedTrace_clm_pair (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (r : ℝ) (L M : (𝔼 6) →L[ℝ] 𝔼 k)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) :
    reducedTrace (d := 6) r (hShift 6) u (fun ξ => L ξ) M
      = (1 + 0.75 * r) * (∑ i, ‖L (e i)‖ ^ 2)
        + (r - 1) * ((∫ ξ, ‖L.adjoint (u ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
          - ∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) L ξ ∂(sphereMeasure (𝔼 6)))
        - 5.25 * (r - 1) * ∫ ξ, (‖L ξ‖ ^ 2 - ⟪u ξ, L ξ⟫ ^ 2) ∂(sphereMeasure (𝔼 6))
        + 4.5 * (∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) M ξ ∂(sphereMeasure (𝔼 6)))
        + 2.25 * ∑ i, ∑ j, ⟪M (e i), M (e j)⟫
          * ∫ ξ, ⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
  have hLc := contDiffOn_homExt_clm (d := 6) L
  have keyM := reducedTrace_eq hu hharm hLc r (hShift 6) M
  have key0 := reducedTrace_eq hu hharm hLc r (hShift 6) 0
  have h0 := (arrayForms_six hu hharm r L M e).2
  -- `∫ cp u (L·) 0 = 0`
  have ecp0 : ∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) 0 ξ ∂(sphereMeasure (𝔼 6)) = 0 := by
    simp [currentPairing]
  -- `∫ ∑ |Z_{0 e_α}|² = 0`
  have esq0 : ∫ ξ, (∑ α, ‖conformalField u
        ((0 : (𝔼 6) →L[ℝ] 𝔼 k).adjoint (EuclideanSpace.single α 1)) ξ‖ ^ 2)
        ∂(sphereMeasure (𝔼 6)) = 0 := by
    have hz : ∀ ξ : sphere (0 : 𝔼 6) 1, (∑ α, ‖conformalField u
        ((0 : (𝔼 6) →L[ℝ] 𝔼 k).adjoint (EuclideanSpace.single α 1)) ξ‖ ^ 2) = 0 := fun ξ => by
      simp [conformalField]
    simp only [hz, integral_zero]
  -- the `M`-adjoint sum, pointwise
  have hd : (6 : ℕ) + 1 = 7 := rfl
  have esqM : ∀ ξ : sphere (0 : 𝔼 6) 1, (∑ α, ‖conformalField u
        (M.adjoint (EuclideanSpace.single α 1)) ξ‖ ^ 2)
      = ∑ i, ∑ j, ⟪M (e i), M (e j)⟫
          * ⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫ := fun ξ => by
    have h := sum_inner_conformalField_adjoint u M M (EuclideanSpace.basisFun (Fin (k + 1)) ℝ) e ξ
    simpa only [EuclideanSpace.basisFun_apply, real_inner_self_eq_norm_sq] using h
  -- integrability of the mixed conformal products
  have iMij : ∀ i j, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪M (e i), M (e j)⟫
      * ⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫) (sphereMeasure (𝔼 6)) := fun i j =>
    (integrable_inner_field (contDiffOn_homExt_conformalField hu.contDiffOn _)
      (contDiffOn_homExt_conformalField hu.contDiffOn _)).const_mul _
  have eSqMint : ∫ ξ, (∑ α, ‖conformalField u (M.adjoint (EuclideanSpace.single α 1)) ξ‖ ^ 2)
        ∂(sphereMeasure (𝔼 6))
      = ∑ i, ∑ j, ⟪M (e i), M (e j)⟫
          * ∫ ξ, ⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall esqM)]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iMij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => iMij i j]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  -- the block `∫(|∇L|²+h‖L‖²) + (r-1) SJF = reducedTrace(L,0)`
  have hblockeq : (∫ ξ, (gradNormSq (homExt fun ζ => L ζ) ξ + hShift 6 * ‖L ξ‖ ^ 2)
          ∂(sphereMeasure (𝔼 6)))
        + (r - 1) * scalarJacobiForm (hShift 6) u (fun ξ => ⟪u ξ, L ξ⟫)
      = reducedTrace (d := 6) r (hShift 6) u (fun ξ => L ξ) 0 := by
    rw [key0, ecp0, esq0]; ring
  rw [keyM, hblockeq, h0, eSqMint]
  have hsh : hShift 6 = 25 / 4 := by norm_num [hShift]
  rw [hsh]; push_cast; ring

end HarmonicMap
