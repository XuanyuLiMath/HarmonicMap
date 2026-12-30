module

public import HarmonicMap.Sphere.CurrentOperator
public import HarmonicMap.Sphere.Parseval
import HarmonicMap.Link.SingularValues
import HarmonicMap.Link.ColumnForms

/-!
# Angular energy for (XY2)

III.4C.1, `main.tex` lines 14603–14625. The scalar Dirichlet
identities add up to the full vector identity with the constant
mode discarded. The vector field need not be sphere-valued.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The positive angular degrees sum to the Dirichlet integral on the five-sphere. -/
theorem self_xy_two_energy {u : 𝔽 → 𝔽} (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    HasSum (fun i => sphericalEigenvalue 5 (i + 1) *
      ∑ a, ‖harmonicProj 5 (i + 1) (fun η => u η a)‖ ^ 2)
      (∫ η : 𝕋, gradNormSq (homExt u) η ∂σ) := by
  have hcont (a : Fin 6) : ContDiffOn ℝ ∞ (homExt (fun ξ => u ξ a)) {0}ᶜ :=
    contDiffOn_homExt_CLM_comp (EuclideanSpace.proj a : 𝔽 →L[ℝ] ℝ) hu
  have hcoord : ∀ α, (fun ξ : 𝔽 => u ξ α) = fun ξ => ⟪u ξ, EuclideanSpace.single α 1⟫ := by
    intro α
    funext ξ
    rw [EuclideanSpace.inner_single_right]
    simp
  have hD : ∀ α, HasSum (fun j => sphericalEigenvalue 5 j
      * harmonicComponentSq 5 j (fun ξ => u ξ α))
      (∫ ξ, gradNormSq (homExt (fun ξ => u ξ α)) ξ ∂σ) := fun α =>
    sphere_dirichlet_parseval 5 (fun ξ => u ξ α) (hcont α)
  have henergyInt : ∀ α, Integrable
      (fun ξ : sphere (0 : 𝔽) 1 => gradNormSq (homExt (fun ζ => u ζ α)) (ξ : 𝔽))
      σ := fun α =>
    integrable_sphere_of_continuousOn 5 _ (continuousOn_gradNormSq (hcont α))
  have hpt_energy : ∀ ξ ∈ sphere (0 : 𝔽) 1,
      (∑ α, gradNormSq (homExt (fun ζ => u ζ α)) ξ) = gradNormSq (homExt u) ξ := fun ξ hξ => by
    rw [gradNormSq_homExt_eq_sum_conformalField u ξ]
    have hterm : ∀ α, gradNormSq (homExt (fun ζ => u ζ α)) ξ
        = ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
            EuclideanSpace.single α 1⟫ ^ 2 := fun α => by
      rw [hcoord α]; exact gradNormSq_homExt_inner hu (EuclideanSpace.single α 1) hξ
    simp only [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (EuclideanSpace.basisFun (Fin (5 + 1)) ℝ).sum_sq_inner_right]
    simp only [EuclideanSpace.basisFun_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [real_inner_comm]
  have ht := hasSum_sum (s := Finset.univ) fun a _ => hD a
  rw [← integral_finsetSum _ (fun α _ => henergyInt α)] at ht
  have he := (hasSum_nat_add_iff' 1).mpr ht
  have hz : sphericalEigenvalue 5 0 = 0 := by simp [sphericalEigenvalue]
  have hI : (∫ ξ : 𝕋, ∑ α, gradNormSq (homExt (fun ζ => u ζ α)) ξ ∂σ) =
      ∫ ξ : 𝕋, gradNormSq (homExt u) ξ ∂σ :=
    integral_congr_ae (ae_of_all _ fun ξ => hpt_energy ξ ξ.2)
  simp only [Finset.sum_range_one, ← Finset.mul_sum, hz, zero_mul,
    sub_zero, harmonicComponentSq_eq_normSq, hI] at he
  exact he

end HarmonicMap
