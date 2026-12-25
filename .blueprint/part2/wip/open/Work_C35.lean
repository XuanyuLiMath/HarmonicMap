module

public import HarmonicMap.Calculus.Laplacian
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Link.JacobiForm
public import HarmonicMap.Link.Conformal
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Sphere.CurrentOperator
public import P2.Work_C2

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The vector field `|∇u|² u` has a smooth degree-0 extension off the origin. -/
theorem contDiffOn_homExt_energy_smul (hu : IsSmoothLink 6 k u) :
    ContDiffOn ℝ ∞ (homExt fun ζ => gradNormSq (homExt u) ζ • u ζ) ({0}ᶜ : Set (𝔼 6)) := by
  have hen : ContDiffOn ℝ ∞ (homExt (gradNormSq (homExt u))) ({0}ᶜ : Set (𝔼 6)) :=
    contDiffOn_homExt_of_contDiffOn (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton)
  exact hen.smul hu.contDiffOn

/-- C5. The `L²` and smoothness data of the components of `u`, `|∇u|² u` and `-Δ(|∇u|² u)`. -/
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

/-- C3. Pairing the harmonic-map equation with `u`: `∑_α u_α Δ(|∇u|² u_α) = Δ|∇u|² - |∇u|⁴`. -/
theorem sum_mul_laplacian_energy (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    ∑ α, u ξ α * Δ (homExt fun ζ => gradNormSq (homExt u) ζ * u ζ α) ξ
      = Δ (homExt (gradNormSq (homExt u))) ξ - gradNormSq (homExt u) ξ ^ 2 := by
  set en := gradNormSq (homExt u) with hen_def
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := fun h => by simp [h] at hξn
  have hξmem : ξ ∈ ({0}ᶜ : Set (𝔼 6)) := by simpa using hξ0
  -- smoothness at `ξ`
  have hcdu : ContDiffAt ℝ 2 (homExt u) ξ :=
    (hu.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hξmem)).of_le (by norm_num)
  have hcden : ContDiffAt ℝ 2 (homExt en) ξ :=
    ((contDiffOn_homExt_of_contDiffOn
      (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hξmem)).of_le (by norm_num)
  -- `homExt u ξ = u ξ` on the sphere
  have hue : homExt u ξ = u ξ := by
    simp only [homExt, hξn, inv_one, one_smul]
  have hene : homExt en ξ = en ξ := by
    simp only [homExt, hξn, inv_one, one_smul]
  have hunorm : ‖u ξ‖ ^ 2 = 1 := by
    have := hu.mapsTo_sphere ξ hξ
    rw [mem_sphere_zero_iff_norm] at this; rw [this]; norm_num
  -- vector Laplacian of `|∇u|² u`
  have hvec : Δ (homExt fun ζ => en ζ • u ζ) ξ
      = en ξ • Δ (homExt u) ξ
        + (2 : ℝ) • fderiv ℝ (homExt u) ξ (gradient (homExt en) ξ)
        + Δ (homExt en) ξ • u ξ := by
    have h := laplacian_fun_smul (φ := homExt en) (G := homExt u) (x := ξ) hcden hcdu
    rw [hene, hue] at h
    exact h
  -- harmonic-map equation at `ξ`
  have hDu : Δ (homExt u) ξ = -(en ξ) • u ξ := by
    have hh := hharm ξ hξ
    rw [hue] at hh
    rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hh
  -- rewrite each coordinate Laplacian via `proj α`
  have hcoord : ∀ α, Δ (homExt fun ζ => en ζ * u ζ α) ξ
      = (EuclideanSpace.proj α) (Δ (homExt fun ζ => en ζ • u ζ) ξ) := by
    intro α
    have hcomp : (homExt fun ζ => en ζ * u ζ α)
        = ⇑(EuclideanSpace.proj α) ∘ (homExt fun ζ => en ζ • u ζ) := rfl
    rw [hcomp, (((contDiffOn_homExt_energy_smul hu).contDiffAt
      (isOpen_compl_singleton.mem_nhds hξmem)).of_le (by norm_num)).laplacian_CLM_comp_left,
      Function.comp_apply]
  -- the sum is the inner product with `u ξ`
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

end HarmonicMap
