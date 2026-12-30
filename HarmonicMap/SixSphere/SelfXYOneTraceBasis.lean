module

public import HarmonicMap.Defs.Link
public import HarmonicMap.Defs.GradInner
import HarmonicMap.Link.ColumnForms
import HarmonicMap.LinearAlgebra.OrthonormalTrace

/-!
# Trace of the strong derivative in angular coordinates

III.4C.1 of `main.tex`. Write the ambient gradient pairing in
the singular frame and discard the zero last column.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))

/-- Contract the ambient derivative against the six strong columns of T. -/
theorem self_xy_one_trace_basis {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (B L : 𝔽 →ₗᵢ[ℝ] 𝔼) (P : 𝔼 →L[ℝ] 𝔽)
    (hB : ∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc)
    (ht : T (e (Fin.last 6)) = 0) (hl : ∀ y, T (B y) = L y)
    (hp : ∀ x y, ⟪P x, y⟫ = ⟪x, L y⟫) {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let b := EuclideanSpace.basisFun (Fin 6) ℝ
    gradInner (homExt u) (homExt fun x => T x) ξ =
      ∑ i, ⟪P (fderiv ℝ (homExt u) ξ (B (b i))), b i⟫ := by
  intro b
  have he (i : Fin 6) : B (b i) = e i.castSucc := by
    rw [hB]
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply, ite_smul]
  have hg : gradInner (homExt u) (homExt fun x => T x) ξ =
      ∑ i, ⟪fderiv ℝ (homExt u) ξ (e i), T (e i)⟫ := by
    refine (sum_inner_conformalField_clm hu.contDiffOn T hξ).trans ?_
    simpa only [EuclideanSpace.basisFun_apply, conformalField] using
      sum_inner_apply_orthonormalBasis (EuclideanSpace.basisFun (Fin 7) ℝ)
        e (fderiv ℝ (homExt u) ξ) T
  rw [hg, Fin.sum_univ_castSucc, ht, inner_zero_right, add_zero]
  simp only [hp, ← hl, he]

end HarmonicMap
