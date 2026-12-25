module

public import P2.Work_e3f
public import P2.TensorStep
public import HarmonicMap.Link.Array
public import HarmonicMap.Calculus.Bivector

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- The Dirichlet pairing as a sum over the coordinate directions. -/
theorem gradInner_eq_sum_single {d : ℕ} (f g : (𝔼 d) → ℝ) (ξ : 𝔼 d) :
    gradInner f g ξ = ∑ i, fderiv ℝ f ξ (EuclideanSpace.single i 1)
        * fderiv ℝ g ξ (EuclideanSpace.single i 1) := by
  rw [gradInner,
    sum_inner_apply_orthonormalBasis (stdOrthonormalBasis ℝ (𝔼 d))
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) (fderiv ℝ f ξ) (fderiv ℝ g ξ)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [EuclideanSpace.basisFun_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- The `β`-coordinate of the conformal field of a linear map is the conformal field of its
`β`-coordinate linear form. -/
theorem conformalField_coord {k : ℕ} (A : (𝔼 6) →L[ℝ] 𝔼 k) (i : Fin 7) (β : Fin (k + 1))
    {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    conformalField (fun ζ => A ζ) (EuclideanSpace.single i 1) ξ β
      = fderiv ℝ (homExt fun x => (⟪x, A.adjoint (EuclideanSpace.single β 1)⟫ : ℝ)) ξ
          (EuclideanSpace.single i 1) := by
  have he : (fun x : 𝔼 6 => (⟪x, A.adjoint (EuclideanSpace.single β 1)⟫ : ℝ))
      = fun x => (innerSL ℝ (A.adjoint (EuclideanSpace.single β 1))) x := by
    funext x; rw [innerSL_apply_apply]
    exact real_inner_comm (A.adjoint (EuclideanSpace.single β 1)) x
  rw [he]
  change conformalField (fun ζ => A ζ) (EuclideanSpace.single i 1) ξ β
    = conformalField (fun x => (innerSL ℝ (A.adjoint (EuclideanSpace.single β 1))) x)
        (EuclideanSpace.single i 1) ξ
  rw [conformalField_clm A _ hξ,
    conformalField_clm (innerSL ℝ (A.adjoint (EuclideanSpace.single β 1))) _ hξ]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, innerSL_apply_apply,
    clm_apply_eq_inner_adjoint, EuclideanSpace.inner_single_right,
    real_inner_comm (A.adjoint (EuclideanSpace.single β 1))]

end HarmonicMap
