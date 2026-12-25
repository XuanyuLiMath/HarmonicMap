module

public import P2.QuadraticClasses
public import P2.QuadraticEnergy
public import P2.DegreeCoupling
public import P2.Work_C2
public import HarmonicMap.Analysis.L2Parseval

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- C1. The length-defect multiplier `T = ∑ᵢ (1 - xᵢ) ⟨·, eᵢ⟩²` as an integral pairing. -/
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

/-- C4. `ζ ∈ H₂`, so `∫ ζ (-Δ g) = λ₂ ∫ ζ g = 14 ∫ ζ g`. -/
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
