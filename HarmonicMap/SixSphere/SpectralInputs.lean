module

public import HarmonicMap.Sphere.QuadraticClasses
public import HarmonicMap.Sphere.QuadraticEnergy
public import HarmonicMap.SixSphere.DegreeCoupling
public import HarmonicMap.Sphere.CurrentOperator
public import HarmonicMap.Sphere.Parseval
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Calculus.Laplacian
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Link.JacobiForm
public import HarmonicMap.Link.Conformal
public import HarmonicMap.Analysis.L2Parseval

/-!
# Analytic inputs for the weighted spectral identities

The measure-theoretic and Laplacian facts behind the stress identities of the third harmonic
(`main.tex` lines 2998–3035): the eigencomponent rule `Π_j(-Δ g) = λ_j Π_j g`, the smoothness and
`L²` membership of the components of `u`, `|∇u|² u` and `-Δ(|∇u|² u)`, the pairing of the
harmonic-map equation with `u`, the length-defect multiplier `T = ∑_i (1 - x_i) ⟨·, e_i⟩²` as an
integral, and the fact `ζ ∈ H₂`, so `∫ ζ (-Δ g) = 14 ∫ ζ g`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- `L²` membership of `(-Δ homExt g)|_{S^d}` for smooth `g`. -/
theorem memLp_neg_laplacian {d : ℕ} {g : (𝔼 d) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => -Δ (homExt g) (ξ : 𝔼 d)) 2 (sphereMeasure (𝔼 d)) := by
  have hΔc : ContinuousOn (fun x => -Δ (homExt g) x) ({0}ᶜ : Set (𝔼 d)) :=
    (continuousOn_laplacian_of_contDiffOn hg isOpen_compl_singleton).neg
  exact memLp_sphere_of_continuousOn_homExt d (fun x => -Δ (homExt g) x)
    (continuousOn_homExt_of_continuousOn hΔc)

/-- `Π_j (-Δ homExt g) = λ_j Π_j g` for smooth `g`. -/
theorem harmonicProj_neg_laplacian {d : ℕ} (j : ℕ) {g : (𝔼 d) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    harmonicProj d j (fun ξ => -Δ (homExt g) (ξ : 𝔼 d))
      = sphericalEigenvalue d j • harmonicProj d j (fun ξ => g ξ) := by
  have hh := memLp_neg_laplacian hg
  have hg2 : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => g ξ) 2 (sphereMeasure (𝔼 d)) :=
    memLp_sphere_of_continuousOn_homExt d g hg.continuousOn
  rw [harmonicProj_of_ae_eq (Φ := hh.toLp _) hh.coeFn_toLp.symm,
    harmonicProj_of_ae_eq (Φ := hg2.toLp _) hg2.coeFn_toLp.symm]
  have he := sphere_dirichlet_eigencomponent d j g hg hh hg2
  have hcoe := congrArg (Submodule.subtypeL (sphericalHarmonic d j)) he
  rw [map_smul] at hcoe
  exact hcoe

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The vector field `|∇u|² u` has a smooth degree-0 extension off the origin. -/
theorem contDiffOn_homExt_energy_smul (hu : IsSmoothLink 6 k u) :
    ContDiffOn ℝ ∞ (homExt fun ζ => gradNormSq (homExt u) ζ • u ζ) ({0}ᶜ : Set (𝔼 6)) := by
  have hen : ContDiffOn ℝ ∞ (homExt (gradNormSq (homExt u))) ({0}ᶜ : Set (𝔼 6)) :=
    contDiffOn_homExt_of_contDiffOn (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton)
  exact hen.smul hu.contDiffOn

/-- The `L²` and smoothness data of the components of `u`, `|∇u|² u` and `-Δ(|∇u|² u)`. -/
theorem memLp_link_components (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    ContDiffOn ℝ ∞ (homExt fun ζ => gradNormSq (homExt u) ζ * u ζ α) ({0}ᶜ : Set (𝔼 6)) ∧
    MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => u ξ α) 2 (sphereMeasure (𝔼 6)) ∧
    MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ * u ξ α) 2
      (sphereMeasure (𝔼 6)) ∧
    MemLp (fun ξ : sphere (0 : 𝔼 6) 1 =>
      -Δ (homExt fun ζ => gradNormSq (homExt u) ζ * u ζ α) (ξ : 𝔼 6)) 2 (sphereMeasure (𝔼 6)) := by
  have hCD : ContDiffOn ℝ ∞ (homExt fun ζ => gradNormSq (homExt u) ζ * u ζ α)
      ({0}ᶜ : Set (𝔼 6)) :=
    contDiffOn_homExt_CLM_comp (EuclideanSpace.proj α) (contDiffOn_homExt_energy_smul hu)
  have hU : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => u ξ α) 2 (sphereMeasure (𝔼 6)) :=
    memLp_sphere_of_continuousOn_homExt 6 (fun ζ => u ζ α)
      (contDiffOn_homExt_CLM_comp (EuclideanSpace.proj α) hu.contDiffOn).continuousOn
  exact ⟨hCD, hU, memLp_sphere_of_continuousOn_homExt 6 _ hCD.continuousOn,
    memLp_neg_laplacian hCD⟩

/-- Pairing the harmonic-map equation with `u`: `∑_α u_α Δ(|∇u|² u_α) = Δ|∇u|² - |∇u|⁴`. -/
theorem sum_mul_laplacian_energy (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    ∑ α, u ξ α * Δ (homExt fun ζ => gradNormSq (homExt u) ζ * u ζ α) ξ
      = Δ (homExt (gradNormSq (homExt u))) ξ - gradNormSq (homExt u) ξ ^ 2 := by
  set en := gradNormSq (homExt u) with hen_def
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := fun h => by simp [h] at hξn
  have hξmem : ξ ∈ ({0}ᶜ : Set (𝔼 6)) := by simpa using hξ0
  have hcdu : ContDiffAt ℝ 2 (homExt u) ξ :=
    (hu.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hξmem)).of_le (by norm_num)
  have hcden : ContDiffAt ℝ 2 (homExt en) ξ :=
    ((contDiffOn_homExt_of_contDiffOn
      (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hξmem)).of_le (by norm_num)
  have hue : homExt u ξ = u ξ := by
    simp only [homExt, hξn, inv_one, one_smul]
  have hene : homExt en ξ = en ξ := by
    simp only [homExt, hξn, inv_one, one_smul]
  have hunorm : ‖u ξ‖ ^ 2 = 1 := by
    have := hu.mapsTo_sphere ξ hξ
    rw [mem_sphere_zero_iff_norm] at this; rw [this]; norm_num
  have hvec : Δ (homExt fun ζ => en ζ • u ζ) ξ
      = en ξ • Δ (homExt u) ξ
        + (2 : ℝ) • fderiv ℝ (homExt u) ξ (gradient (homExt en) ξ)
        + Δ (homExt en) ξ • u ξ := by
    have h := laplacian_fun_smul (φ := homExt en) (G := homExt u) (x := ξ) hcden hcdu
    rw [hene, hue] at h
    exact h
  have hDu : Δ (homExt u) ξ = -(en ξ) • u ξ := by
    have hh := hharm ξ hξ
    rw [hue] at hh
    rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hh
  have hcoord : ∀ α, Δ (homExt fun ζ => en ζ * u ζ α) ξ
      = (EuclideanSpace.proj α) (Δ (homExt fun ζ => en ζ • u ζ) ξ) := by
    intro α
    have hcomp : (homExt fun ζ => en ζ * u ζ α)
        = ⇑(EuclideanSpace.proj α) ∘ (homExt fun ζ => en ζ • u ζ) := rfl
    rw [hcomp, (((contDiffOn_homExt_energy_smul hu).contDiffAt
      (isOpen_compl_singleton.mem_nhds hξmem)).of_le (by norm_num)).laplacian_CLM_comp_left,
      Function.comp_apply]
  have hsum : ∑ α, u ξ α * Δ (homExt fun ζ => en ζ * u ζ α) ξ
      = ⟪u ξ, Δ (homExt fun ζ => en ζ • u ζ) ξ⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hcoord α]
    simp only [EuclideanSpace.coe_proj, RCLike.inner_apply, conj_trivial]
    ring
  have hmid : ⟪u ξ, fderiv ℝ (homExt u) ξ (gradient (homExt en) ξ)⟫ = 0 :=
    inner_conformalField_eq_zero hu (gradient (homExt en) ξ) hξ
  rw [hsum, hvec]
  simp only [inner_add_right, real_inner_smul_right, hDu, real_inner_self_eq_norm_sq, hunorm, hmid]
  ring

variable {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- The length-defect multiplier `T = ∑ᵢ (1 - xᵢ) ⟨·, eᵢ⟩²` as an integral pairing. -/
theorem inner_lengthDefect_toLp (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    {f g : sphere (0 : 𝔼 6) 1 → ℝ} (hf : MemLp f 2 (sphereMeasure (𝔼 6)))
    (hg : MemLp g 2 (sphereMeasure (𝔼 6))) :
    ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i) (hf.toLp f), hg.toLp g⟫
      = ∫ ξ, lengthDefect u ξ * (f ξ * g ξ) ∂(sphereMeasure (𝔼 6)) := by
  have hae1 : ⇑(quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i) (hf.toLp f))
      =ᵐ[sphereMeasure (𝔼 6)]
        fun ξ => (∑ i, (1 - x i) * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) * f ξ := by
    filter_upwards [coeFn_quadraticOp e (fun i => 1 - x i) (hf.toLp f), hf.coeFn_toLp]
      with ξ h1 h2
    rw [h1, h2]
  rw [inner_eq_integral_of_aeeq _ _ hae1 hg.coeFn_toLp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  change (∑ i, (1 - x i) * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) * f ξ * g ξ = lengthDefect u ξ * (f ξ * g ξ)
  rw [lengthDefect_eq hF hs (mem_sphere_zero_iff_norm.mp ξ.2)]
  ring

/-- `ζ ∈ H₂`, so `∫ ζ (-Δ g) = λ₂ ∫ ζ g = 14 ∫ ζ g`. -/
theorem integral_lengthDefect_laplacian (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {g : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, lengthDefect u ξ * -Δ (homExt g) (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))
      = 14 * ∫ ξ, lengthDefect u ξ * g ξ ∂(sphereMeasure (𝔼 6)) := by
  obtain ⟨β, hβmem, hβae, -, -⟩ := exists_quadratic_classes e
  have h7 : ∑ i, x i = 7 := (frame_weights hF hs).2.2
  set b : 𝓛 6 := ∑ j, (1 - x j) • β j j with hb_def
  have hbmem : b ∈ sphericalHarmonic 6 2 :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hβmem j j)
  have hbae : ⇑b =ᵐ[sphereMeasure (𝔼 6)] fun ξ => lengthDefect u ξ := by
    rw [hb_def]
    have hsum0 : ∑ j, (1 - x j) = 0 := by rw [Finset.sum_sub_distrib, h7]; simp
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => (1 - x j) • β j j),
      MeasureTheory.ae_all_iff.mpr fun j => Lp.coeFn_smul (1 - x j) (β j j),
      MeasureTheory.ae_all_iff.mpr fun j => hβae j j] with ξ h1 h2 hβξ
    rw [h1]
    have hterm : ∀ j : Fin 7, (⇑((1 - x j) • β j j) : sphere (0 : 𝔼 6) 1 → ℝ) ξ
        = (1 - x j) * (⟪(ξ : 𝔼 6), e j⟫ ^ 2 - 1 / 7) := fun j => by
      rw [h2 j, Pi.smul_apply, hβξ j, smul_eq_mul, ite_eq_left rfl]; ring
    rw [Finset.sum_congr rfl fun j _ => hterm j,
      lengthDefect_eq hF hs (mem_sphere_zero_iff_norm.mp ξ.2),
      show (∑ j, (1 - x j) * (⟪(ξ : 𝔼 6), e j⟫ ^ 2 - 1 / 7))
        = (∑ j, (1 - x j) * ⟪(ξ : 𝔼 6), e j⟫ ^ 2) - (∑ j, (1 - x j)) * (1 / 7) from by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring, hsum0]
    ring
  have hh := memLp_neg_laplacian hg
  have hg2 : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => g ξ) 2 (sphereMeasure (𝔼 6)) :=
    memLp_sphere_of_continuousOn_homExt 6 g hg.continuousOn
  have hLHS : ∫ ξ, lengthDefect u ξ * -Δ (homExt g) (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))
      = ⟪b, hh.toLp _⟫ :=
    (inner_eq_integral_of_aeeq b (hh.toLp _) hbae hh.coeFn_toLp).symm
  have hRHS : ∫ ξ, lengthDefect u ξ * g ξ ∂(sphereMeasure (𝔼 6)) = ⟪b, hg2.toLp _⟫ :=
    (inner_eq_integral_of_aeeq b (hg2.toLp _) hbae hg2.coeFn_toLp).symm
  have e1 : (sphericalHarmonic 6 2).starProjection (hh.toLp (fun ξ => -Δ (homExt g) (ξ : 𝔼 6)))
      = sphericalEigenvalue 6 2
        • (sphericalHarmonic 6 2).starProjection (hg2.toLp (fun ξ => g ξ)) := by
    rw [← harmonicProj_of_ae_eq hh.coeFn_toLp.symm, ← harmonicProj_of_ae_eq hg2.coeFn_toLp.symm,
      harmonicProj_neg_laplacian 2 hg]
  rw [hLHS, hRHS]
  calc ⟪b, hh.toLp _⟫
      = ⟪b, (sphericalHarmonic 6 2).starProjection (hh.toLp _)⟫ :=
        (inner_starProjection_of_mem hbmem _).symm
    _ = ⟪b, sphericalEigenvalue 6 2
          • (sphericalHarmonic 6 2).starProjection (hg2.toLp _)⟫ := by rw [e1]
    _ = sphericalEigenvalue 6 2 * ⟪b, (sphericalHarmonic 6 2).starProjection (hg2.toLp _)⟫ :=
        real_inner_smul_right _ _ _
    _ = sphericalEigenvalue 6 2 * ⟪b, hg2.toLp _⟫ := by rw [inner_starProjection_of_mem hbmem]
    _ = 14 * ⟪b, hg2.toLp _⟫ := by norm_num [sphericalEigenvalue]

end HarmonicMap
