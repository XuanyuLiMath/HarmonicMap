module

public import HarmonicMap.SixSphere.DegreeSums
public import HarmonicMap.Link.ArrayCurrent
public import HarmonicMap.SixSphere.SelfPairIntegral

/-!
# Adding the six zonal estimates

III.4D.3 of `main.tex`, (4D.2). Sum the six Parseval identities
before applying Bessel in the target frame. The omitted seventh
coordinate contributes a nonnegative mass in each degree.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- Coordinatewise even tails control the vector integral in the strong target. -/
theorem self_xo_projected {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (a : 𝔼) (ha : ‖a‖ = 1)
    (g : ℝ → 𝔽) (hg : ContinuousOn g (Icc (-1) 1)) (Z : Fin 6 → ℕ → ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∀ k, HasSum (fun i => Z k (2 * i + 4) ^ 2) (∫ z, (g z k) ^ 2 ∂ν)) →
    (∀ k j, Z k j ^ 2 ≤ harmonicComponentSq 6 j (fun ξ => ⟪u ξ, f k.castSucc⟫)) →
    (∫ z, ‖g z‖ ^ 2 ∂ν) ≤ ∑' i : ℕ, degreeMass u (2 * i + 4) := by
  intro ν hZ hle
  have hi (k : Fin 6) : Integrable (fun z => g z k ^ 2) ν := by
    apply self_pair_integrable a ha
    exact (((EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ).continuous.comp_continuousOn hg).pow 2)
  have he : (∫ z, ‖g z‖ ^ 2 ∂ν) = ∑ k, ∫ z, (g z k) ^ 2 ∂ν := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    exact integral_finsetSum _ (fun k _ => hi k)
  have hs := hasSum_sum (s := Finset.univ) fun k _ => hZ k
  have hj : Function.Injective (fun i : ℕ => 2 * i + 4) := by
    intro i j h
    dsimp only at h
    omega
  have hm := (degreeMass_sums hu).1.summable.comp_injective hj
  rw [he]
  refine hasSum_le ?_ hs hm.hasSum
  intro i
  let H := fun k => harmonicComponentSq 6 (2 * i + 4) (fun ξ => ⟪u ξ, f k⟫)
  have h : ∑ k, H k = degreeMass u (2 * i + 4) :=
    sum_harmonicComponentSq_basis _ hu.contDiffOn f
  rw [Fin.sum_univ_castSucc] at h
  change (∑ k, Z k (2 * i + 4) ^ 2) ≤ degreeMass u (2 * i + 4)
  rw [← h]
  exact (Finset.sum_le_sum fun k _ => hle k _).trans
    (le_add_of_nonneg_right (harmonicComponentSq_nonneg 6 _ _))

end HarmonicMap
