module

public import HarmonicMap.Analysis.LadderSplit
public import HarmonicMap.Defs.CurrentOperator
public import HarmonicMap.Sphere.Ladder

/-!
# Multiplication by the coordinates of the sphere

The operators `φ ↦ ⟨ξ, a⟩ φ` on `L²(S^d)` are linear in `a`, they commute, and `∑_b ξ_b² = 1`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d : ℕ}

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- Multiplication by `⟨ξ, a⟩` is linear in `a`. -/
theorem sphereMul_add_smul (a b : 𝔼 d) (s t : ℝ) (φ : 𝓛 d) :
    sphereMul d (s • a + t • b) φ = s • sphereMul d a φ + t • sphereMul d b φ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_sphereMul d (s • a + t • b) φ, coeFn_sphereMul d a φ,
    coeFn_sphereMul d b φ, Lp.coeFn_add (s • sphereMul d a φ) (t • sphereMul d b φ),
    Lp.coeFn_smul s (sphereMul d a φ), Lp.coeFn_smul t (sphereMul d b φ)] with ξ h1 h2 h3 h4 h5 h6
  rw [h1, h4, Pi.add_apply, h5, h6, Pi.smul_apply, Pi.smul_apply, h2, h3, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, smul_eq_mul, smul_eq_mul]
  ring

/-- The multiplications by `⟨ξ, a⟩` are additive in `a`. -/
theorem sphereMul_add (a b : 𝔼 d) (φ : 𝓛 d) :
    sphereMul d (a + b) φ = sphereMul d a φ + sphereMul d b φ := by
  simpa only [one_smul] using sphereMul_add_smul a b 1 1 φ

/-- The multiplications by `⟨ξ, a⟩` are homogeneous in `a`. -/
theorem sphereMul_smul (t : ℝ) (a : 𝔼 d) (φ : 𝓛 d) :
    sphereMul d (t • a) φ = t • sphereMul d a φ := by
  simpa only [zero_smul, add_zero] using sphereMul_add_smul a 0 t 0 φ

/-- Multiplications by coordinates commute. -/
theorem sphereMul_comm (a b : 𝔼 d) (φ : 𝓛 d) :
    sphereMul d a (sphereMul d b φ) = sphereMul d b (sphereMul d a φ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_sphereMul d a (sphereMul d b φ), coeFn_sphereMul d b φ,
    coeFn_sphereMul d b (sphereMul d a φ), coeFn_sphereMul d a φ] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- `∑_b ξ_b (ξ_b φ) = φ`. -/
theorem sum_sphereMul_sphereMul (φ : 𝓛 d) :
    ∑ b, sphereMul d (EuclideanSpace.single b 1) (sphereMul d (EuclideanSpace.single b 1) φ)
      = φ := by
  refine Lp.ext ?_
  have h2 : ∀ᵐ ξ ∂(sphereMeasure (𝔼 d)), ∀ b, sphereMul d (EuclideanSpace.single b 1)
      (sphereMul d (EuclideanSpace.single b 1) φ) ξ = (ξ : 𝔼 d) b ^ 2 * φ ξ :=
    ae_all_iff.mpr fun b => by
      filter_upwards [coeFn_sphereMul d (EuclideanSpace.single b 1)
        (sphereMul d (EuclideanSpace.single b 1) φ),
        coeFn_sphereMul d (EuclideanSpace.single b 1) φ] with ξ h3 h4
      rw [h3, h4, EuclideanSpace.inner_single_right]; simp; ring
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun b => sphereMul d (EuclideanSpace.single b 1)
    (sphereMul d (EuclideanSpace.single b 1) φ), h2] with ξ h3 h4
  have h5 : ∑ b, (ξ : 𝔼 d) b ^ 2 = 1 := by
    have h6 := EuclideanSpace.real_norm_sq_eq (ξ : 𝔼 d)
    rw [mem_sphere_zero_iff_norm.mp ξ.2] at h6
    linarith
  rw [h3, Finset.sum_apply, Finset.sum_congr rfl fun b _ => h4 b, ← Finset.sum_mul, h5, one_mul]

/-- `⟨e_a, e_b⟩ = δ_ab`. -/
theorem inner_single_single (a b : Fin (d + 1)) :
    ⟪(EuclideanSpace.single a 1 : 𝔼 d), EuclideanSpace.single b 1⟫ = if a = b then 1 else 0 := by
  rw [EuclideanSpace.inner_single_right]; simp [eq_comm]

/-- `⟨ξ_a φ, ξ_b ψ⟩` splits into the degrees `l` and `l + 2`. -/
theorem inner_sphereMul_split (l : ℕ) (a b : Fin (d + 1)) {φ ψ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d (l + 1)) (hψ : ψ ∈ sphericalHarmonic d (l + 1)) :
    ⟪sphereMul d (EuclideanSpace.single a 1) φ, sphereMul d (EuclideanSpace.single b 1) ψ⟫
      = ⟪degreeStep d (l + 2) a φ, degreeStep d (l + 2) b ψ⟫
        + ⟪degreeStep d l a φ, degreeStep d l b ψ⟫ := by
  have ho := (sphere_harmonicLadder (d := d) (e := EuclideanSpace.single (0 : Fin (d + 1)) 1)
    (by simp)).orthogonal
  have h := ladder_split_inner (d := d) (H := sphericalHarmonic d) (m := sphereMul d)
    sphereMul_smul (fun a ha => sphere_harmonicLadder ha) ho l
    (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) hφ hψ
  simp only [degreeStep, ContinuousLinearMap.comp_apply]
  exact h

end HarmonicMap
