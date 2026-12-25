module

public import HarmonicMap.Sphere.DirStep
public import HarmonicMap.Sphere.ParityParts
public import HarmonicMap.Link.DegreeMass
public import HarmonicMap.Defs.SixSphereHarmonics

/-!
# Projections of the even part and of constants

The projection onto the degree `j` of the even part of a function on `S⁶` is that of the function
for even `j` and zero for odd `j`; a constant has only the degree zero.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- Orthogonality of two projections of different degrees. -/
private theorem starProjection_of_mem_ne {i j : ℕ} (h : i ≠ j)
    {φ : Lp ℝ 2 (sphereMeasure (𝔼 6))} (hφ : φ ∈ sphericalHarmonic 6 i) :
    (sphericalHarmonic 6 j).starProjection φ = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  exact fun χ hχ => sphericalHarmonic_orthogonalFamily 6 h.symm ⟨χ, hχ⟩ ⟨φ, hφ⟩

/-- The projections of the even part: those of the function in even degrees, zero in odd ones. -/
theorem harmonicProj_evenPart {g : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (j : ℕ) :
    harmonicProj 6 j (fun ξ => 1 / 2 * (g ξ + g (-ξ)))
      = if Even j then harmonicProj 6 j (fun ξ => g ξ) else 0 := by
  have h1 : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => g ξ) 2 (sphereMeasure (𝔼 6)) :=
    memLp_sphere_of_continuousOn_homExt 6 g hg.continuousOn
  have h2 : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => g (-ξ)) 2 (sphereMeasure (𝔼 6)) := by
    have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => g ξ :=
      continuous_sphere_restrict hg.continuousOn
    have h3 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => g (-ξ) := cg.comp continuous_neg
    have : CompactSpace (sphere (0 : 𝔼 6) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    exact h3.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h3 : (fun ξ : sphere (0 : 𝔼 6) 1 => 1 / 2 * (g ξ + g (-ξ)))
      = fun ξ : sphere (0 : 𝔼 6) 1 => 1 / 2 * g ξ + 1 / 2 * g (-ξ) := by
    funext ξ; ring
  rw [h3, harmonicProj_linear_combo (f := fun ξ : sphere (0 : 𝔼 6) 1 => g ξ)
    (g := fun ξ : sphere (0 : 𝔼 6) 1 => g (-ξ)) (1 / 2) (1 / 2) h1.coeFn_toLp.symm
    h2.coeFn_toLp.symm, harmonicProj_neg hg j, smul_smul, ← add_smul]
  split_ifs with hj
  · rw [hj.neg_one_pow]; norm_num
  · rw [(Nat.not_even_iff_odd.mp hj).neg_one_pow]; norm_num

/-- The projections of a constant function. -/
theorem harmonicProj_const (c : ℝ) {j : ℕ} (hj : j ≠ 0) :
    harmonicProj 6 j (fun _ => c) = 0 := by
  obtain ⟨φ, hφ, hφ1⟩ := exists_mem_of_harmonicPoly
    (P := (1 : MvPolynomial (Fin (6 + 1)) ℝ)) (MvPolynomial.isHomogeneous_one _ _) (by simp)
  have h1 : (fun _ : sphere (0 : 𝔼 6) 1 => c) =ᵐ[sphereMeasure (𝔼 6)] ⇑(c • φ) := by
    filter_upwards [Lp.coeFn_smul c φ, hφ1] with ξ h2 h3
    rw [h2, Pi.smul_apply, h3, map_one, smul_eq_mul, mul_one]
  rw [harmonicProj_of_ae_eq h1]
  exact starProjection_of_mem_ne hj.symm (Submodule.smul_mem _ c hφ)

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The coordinates of a link are smooth. -/
theorem contDiffOn_homExt_coord (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    ContDiffOn ℝ ∞ (homExt fun ξ => u ξ α) {0}ᶜ :=
  (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp_contDiffOn hu.contDiffOn

/-- The projection to degree zero of a coordinate is that of its mean. -/
theorem harmonicProj_zero_coord (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    harmonicProj 6 0 (fun ξ => u ξ α) = harmonicProj 6 0 (fun _ => sphereAverage u α) := by
  obtain ⟨φ, -, h2⟩ := exists_harmonicProj_zero 6
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hi : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => u ξ) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ cu
  have h3 : ∫ ξ, u ξ α ∂(sphereMeasure (𝔼 6)) = sphereAverage u α :=
    (EuclideanSpace.proj (𝕜 := ℝ) α).integral_comp_comm hi
  rw [h2 _ (contDiffOn_homExt_coord hu α), h2 (fun _ => sphereAverage u α) contDiffOn_const, h3]
  simp

/-- `u_0 = ū` almost everywhere. -/
theorem harmonicPart_zero (hu : IsSmoothLink 6 k u) :
    ∀ᵐ ξ ∂(sphereMeasure (𝔼 6)), harmonicPart u 0 ξ = sphereAverage u := by
  obtain ⟨φ, hφ, hφ1⟩ := exists_mem_of_harmonicPoly
    (P := (1 : MvPolynomial (Fin (6 + 1)) ℝ)) (MvPolynomial.isHomogeneous_one _ _) (by simp)
  have h1 : ∀ α, ∀ᵐ ξ ∂(sphereMeasure (𝔼 6)),
      harmonicProj 6 0 (fun ξ => u ξ α) ξ = sphereAverage u α := fun α => by
    have h2 : (fun _ : sphere (0 : 𝔼 6) 1 => sphereAverage u α)
        =ᵐ[sphereMeasure (𝔼 6)] ⇑(sphereAverage u α • φ) := by
      filter_upwards [Lp.coeFn_smul (sphereAverage u α) φ, hφ1] with ξ h2 h3
      rw [h2, Pi.smul_apply, h3, map_one, smul_eq_mul, mul_one]
    rw [harmonicProj_zero_coord hu, harmonicProj_of_ae_eq h2,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem _ _ hφ)]
    exact h2.symm
  filter_upwards [ae_all_iff.mpr h1] with ξ h3
  ext α
  exact h3 α

end HarmonicMap
