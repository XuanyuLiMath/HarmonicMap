module

public import P2.Work_fr_F1
public import HarmonicMap.Link.Array

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- Pointwise bilinearity of `currentPairing` in the linear field and matrix. -/
theorem currentPairing_bilin_pt (u : (𝔼 6) → 𝔼 k) (L L' M M' : (𝔼 6) →L[ℝ] 𝔼 k) (a b : ℝ)
    (ξ : 𝔼 6) :
    currentPairing (d := 6) u (fun ζ => (a • L + L') ζ) (b • M + M') ξ
      = a * b * currentPairing (d := 6) u (fun ζ => L ζ) M ξ
        + a * currentPairing (d := 6) u (fun ζ => L ζ) M' ξ
        + b * currentPairing (d := 6) u (fun ζ => L' ζ) M ξ
        + currentPairing (d := 6) u (fun ζ => L' ζ) M' ξ := by
  simp only [currentPairing, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_apply, smul_apply, inner_add_right, real_inner_smul_right]
  ring

/-- **(F5)** `C(L, M) = ∫ ⟨u ∧ du, Lξ ∧ dM⟩` is bilinear. -/
theorem integral_currentPairing_bilin (hu : IsSmoothLink 6 k u)
    (L L' M M' : (𝔼 6) →L[ℝ] 𝔼 k) (a b : ℝ) :
    (∫ ξ, currentPairing (d := 6) u (fun ζ => (a • L + L') ζ) (b • M + M') ξ
        ∂(sphereMeasure (𝔼 6)))
      = a * b * (∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) M ξ ∂(sphereMeasure (𝔼 6)))
        + a * (∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) M' ξ ∂(sphereMeasure (𝔼 6)))
        + b * (∫ ξ, currentPairing (d := 6) u (fun ζ => L' ζ) M ξ ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, currentPairing (d := 6) u (fun ζ => L' ζ) M' ξ ∂(sphereMeasure (𝔼 6)) := by
  have cp : ∀ N N' : (𝔼 6) →L[ℝ] 𝔼 k, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      currentPairing (d := 6) u (fun ζ => N ζ) N' ξ) (sphereMeasure (𝔼 6)) := fun N N' =>
    integrable_currentPairing hu.contDiffOn (contDiffOn_homExt_clm N) N'
  have j1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      a * b * currentPairing (d := 6) u (fun ζ => L ζ) M ξ) (sphereMeasure (𝔼 6)) :=
    (cp L M).const_mul (a * b)
  have j2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      a * currentPairing (d := 6) u (fun ζ => L ζ) M' ξ) (sphereMeasure (𝔼 6)) :=
    (cp L M').const_mul a
  have j3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      b * currentPairing (d := 6) u (fun ζ => L' ζ) M ξ) (sphereMeasure (𝔼 6)) :=
    (cp L' M).const_mul b
  have j12 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      a * b * currentPairing (d := 6) u (fun ζ => L ζ) M ξ
        + a * currentPairing (d := 6) u (fun ζ => L ζ) M' ξ) (sphereMeasure (𝔼 6)) := j1.add j2
  have j123 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      a * b * currentPairing (d := 6) u (fun ζ => L ζ) M ξ
        + a * currentPairing (d := 6) u (fun ζ => L ζ) M' ξ
        + b * currentPairing (d := 6) u (fun ζ => L' ζ) M ξ) (sphereMeasure (𝔼 6)) := j12.add j3
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ξ : sphere (0 : 𝔼 6) 1 =>
      currentPairing_bilin_pt u L L' M M' a b ξ),
    integral_add j123 (cp L' M'), integral_add j12 j3,
    integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul]

/-- **(F5)** `C` is symmetric. -/
theorem integral_currentPairing_symm (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (L M : (𝔼 6) →L[ℝ] 𝔼 k) :
    (∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) M ξ ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, currentPairing (d := 6) u (fun ζ => M ζ) L ξ ∂(sphereMeasure (𝔼 6)) :=
  (integral_currentPairing_comm (d := 6) hu hharm L M).symm

end HarmonicMap
