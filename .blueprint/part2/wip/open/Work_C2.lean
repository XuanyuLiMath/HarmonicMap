module

public import HarmonicMap.Sphere.CurrentOperator
public import HarmonicMap.Sphere.Parseval
public import HarmonicMap.Sphere.Measure

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²` membership of `(-Δ homExt g)|_{S^d}` for smooth `g`. -/
theorem memLp_neg_laplacian {d : ℕ} {g : (𝔼 d) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => -Δ (homExt g) (ξ : 𝔼 d)) 2 (sphereMeasure (𝔼 d)) := by
  have hΔc : ContinuousOn (fun x => -Δ (homExt g) x) ({0}ᶜ : Set (𝔼 d)) :=
    (continuousOn_laplacian_of_contDiffOn hg isOpen_compl_singleton).neg
  exact memLp_sphere_of_continuousOn_homExt d (fun x => -Δ (homExt g) x)
    (continuousOn_homExt_of_continuousOn hΔc)

/-- C2. `Π_j (-Δ homExt g) = λ_j Π_j g` for smooth `g`. -/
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

end HarmonicMap
