module

public import P2.Work_e5a
public import HarmonicMap.Link.ColumnForms

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- The conformal field of `y • c` for a constant target vector `c`. -/
theorem conformalField_smul_const {k : ℕ} {y : (𝔼 6) → ℝ}
    (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) (c : 𝔼 k) (i : Fin 7) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    conformalField (fun x => y x • c) (EuclideanSpace.single i 1) ξ
      = (fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)) • c := by
  have h : HasFDerivAt (homExt fun x => y x • c) ((fderiv ℝ (homExt y) ξ).smulRight c) ξ :=
    (hasFDerivAt_homExt_sphere hy hξ).smul_const c
  rw [conformalField, h.fderiv, ContinuousLinearMap.smulRight_apply]

/-- The conformal field of a constant map vanishes. -/
theorem conformalField_const {k : ℕ} (c : 𝔼 k) (a : 𝔼 6) (ξ : 𝔼 6) :
    conformalField (fun _ => c) a ξ = 0 := by
  rw [conformalField, show (homExt fun _ : 𝔼 6 => c) = fun _ => c from rfl]
  simp

/-- **The core of E5's `u ∧ dv` bracket.** The coordinate sum of a linear map's conformal field
against a test gradient is the Dirichlet pairing with the corresponding coordinate form. -/
theorem sum_conformalField_coord_mul {k : ℕ} (A : (𝔼 6) →L[ℝ] 𝔼 k) (β : Fin (k + 1))
    (y : (𝔼 6) → ℝ) {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    (∑ i, (conformalField (fun ζ => A ζ) (EuclideanSpace.single i 1) ξ β)
        * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1))
      = gradInner (homExt fun x => (⟪x, A.adjoint (EuclideanSpace.single β 1)⟫ : ℝ))
          (homExt y) ξ := by
  rw [gradInner_eq_sum_single]
  exact Finset.sum_congr rfl fun i _ => by rw [conformalField_coord A i β hξ]

end HarmonicMap
