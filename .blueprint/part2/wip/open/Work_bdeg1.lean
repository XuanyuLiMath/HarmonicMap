module

public import P2.DegreeSums
public import P2.AngularLength

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k}

/-- B1: the Parseval sums of the degree masses. -/
theorem degreeMass_sums' (hu : IsSmoothLink 6 k u) :
    HasSum (degreeMass u) 1 ∧
      HasSum (fun j => sphericalEigenvalue 6 j * degreeMass u j) (linkEnergy u) ∧
      degreeMass u 0 = ‖sphereAverage u‖ ^ 2 ∧
      degreeMass u 1 = firstHarmonicMass u ∧
      ∀ j, 0 ≤ degreeMass u j := by
  have hcont : ∀ α, ContDiffOn ℝ ∞ (homExt (fun ξ => u ξ α)) {0}ᶜ := contDiffOn_homExt_coord hu
  have hcu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hcoord : ∀ α, (fun ξ : 𝔼 6 => u ξ α) = fun ξ => ⟪u ξ, EuclideanSpace.single α 1⟫ := by
    intro α; funext ξ; rw [EuclideanSpace.inner_single_right]; simp
  -- B1.1
  have hL2 : ∀ α, HasSum (fun j => harmonicComponentSq 6 j (fun ξ => u ξ α))
      (∫ ξ, ‖u ξ α‖ ^ 2 ∂(sphereMeasure (𝔼 6))) := fun α =>
    sphere_l2_parseval 6 (fun ξ => u ξ α) (hcont α)
  have hcoordInt : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖u (ξ : 𝔼 6) α‖ ^ 2)
      (sphereMeasure (𝔼 6)) := fun α =>
    integrable_sphere_of_continuous 6 _
      (((EuclideanSpace.proj α).continuous.comp hcu).norm.pow 2)
  have hone : (∑ α, ∫ ξ, ‖u ξ α‖ ^ 2 ∂(sphereMeasure (𝔼 6))) = 1 := by
    rw [← integral_finsetSum _ (fun α _ => hcoordInt α)]
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, (∑ α, ‖u (ξ : 𝔼 6) α‖ ^ 2) = 1 := fun ξ => by
      rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_pow]
    simp only [hpt]; simp
  have c1 : HasSum (degreeMass u) 1 := by
    have h := hasSum_sum (s := Finset.univ) (fun α (_ : α ∈ Finset.univ) => hL2 α)
    rwa [hone] at h
  -- B1.2
  have hD : ∀ α, HasSum (fun j => sphericalEigenvalue 6 j
      * harmonicComponentSq 6 j (fun ξ => u ξ α))
      (∫ ξ, gradNormSq (homExt (fun ξ => u ξ α)) ξ ∂(sphereMeasure (𝔼 6))) := fun α =>
    sphere_dirichlet_parseval 6 (fun ξ => u ξ α) (hcont α)
  have henergyInt : ∀ α, Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt (fun ζ => u ζ α)) (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) := fun α =>
    integrable_sphere_of_continuousOn 6 _ (continuousOn_gradNormSq (hcont α))
  have hpt_energy : ∀ ξ ∈ sphere (0 : 𝔼 6) 1,
      (∑ α, gradNormSq (homExt (fun ζ => u ζ α)) ξ) = gradNormSq (homExt u) ξ := fun ξ hξ => by
    rw [gradNormSq_homExt_eq_sum_conformalField u ξ]
    have hterm : ∀ α, gradNormSq (homExt (fun ζ => u ζ α)) ξ
        = ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
            EuclideanSpace.single α 1⟫ ^ 2 := fun α => by
      rw [hcoord α]; exact gradNormSq_homExt_inner hu.contDiffOn (EuclideanSpace.single α 1) hξ
    simp only [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).sum_sq_inner_right]
    simp only [EuclideanSpace.basisFun_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [real_inner_comm]
  have henergy : (∑ α, ∫ ξ, gradNormSq (homExt (fun ζ => u ζ α)) ξ ∂(sphereMeasure (𝔼 6)))
      = linkEnergy u := by
    rw [← integral_finsetSum _ (fun α _ => henergyInt α), linkEnergy]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => hpt_energy ξ ξ.2)
  have c2 : HasSum (fun j => sphericalEigenvalue 6 j * degreeMass u j) (linkEnergy u) := by
    have hfun : (fun j => sphericalEigenvalue 6 j * degreeMass u j)
        = (fun j => ∑ α : Fin (k + 1),
            sphericalEigenvalue 6 j * harmonicComponentSq 6 j (fun ξ => u ξ α)) := by
      funext j; rw [degreeMass, Finset.mul_sum]
    rw [hfun, ← henergy]
    exact hasSum_sum (s := Finset.univ) (fun α (_ : α ∈ Finset.univ) => hD α)
  -- B1.3
  have c3 : degreeMass u 0 = ‖sphereAverage u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, degreeMass]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hcoord α, (harmonicComponentSq_inner hu.contDiffOn (EuclideanSpace.single α 1)).1,
      EuclideanSpace.inner_single_right]
    simp [Real.norm_eq_abs, sq_abs]
  -- B1.4
  have c4 : degreeMass u 1 = firstHarmonicMass u := by
    have hadj := sum_normSq_adjoint_eq_sphere_integral (d := 6) (firstHarmonic u)
      (EuclideanSpace.basisFun (Fin (k + 1)) ℝ)
    simp only [EuclideanSpace.basisFun_apply] at hadj
    norm_num at hadj
    have hfhm : firstHarmonicMass u = ∫ ξ, ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
      rfl
    have key : degreeMass u 1
        = (∑ α, ‖(firstHarmonic u).adjoint (EuclideanSpace.single α 1)‖ ^ 2) / 7 := by
      rw [degreeMass, Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hcoord α, (harmonicComponentSq_inner hu.contDiffOn (EuclideanSpace.single α 1)).2]
      norm_num
    rw [key, hadj, hfhm]; ring
  exact ⟨c1, c2, c3, c4, degreeMass_nonneg u⟩

end HarmonicMap
