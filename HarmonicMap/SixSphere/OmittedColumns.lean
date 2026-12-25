module

public import HarmonicMap.SixSphere.ColumnFormula
public import HarmonicMap.Link.DegreeMass
public import HarmonicMap.SixSphere.MatchedTest

/-!
# Omitting columns from a trace

If every column in a set of `k - r` orthonormal target directions has at least the energy of its
scalar part, then the reduced trace `H^{[r]}` is nonnegative on a stable link (`main.tex` lines
1220–1227 and 1257–1259). Also an energy bound by degrees for functions on `S⁶`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The energy of a function on `S⁶` by degrees, with the eigenvalues `6, 14, 24, 36` and `36` for
all degrees at least four (`main.tex` lines 1267–1277 and 2436–2437). -/
theorem integral_gradNormSq_ge_degrees {g : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    36 * (∫ ξ, g ξ ^ 2 ∂(sphereMeasure (𝔼 6))) - 36 * harmonicComponentSq 6 0 g
        - 30 * harmonicComponentSq 6 1 g - 22 * harmonicComponentSq 6 2 g
        - 12 * harmonicComponentSq 6 3 g
      ≤ ∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (𝔼 6)) := by
  have h1 := sphere_l2_parseval 6 g hg
  have h2 := sphere_dirichlet_parseval 6 g hg
  simp only [Real.norm_eq_abs, sq_abs] at h1
  have h1' := (hasSum_nat_add_iff' 4).mpr h1
  have h2' := (hasSum_nat_add_iff' 4).mpr h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1' h2'
  have h3 := hasSum_le (fun j => ?_) (h1'.mul_left 36) h2'
  · simp only [sphericalEigenvalue] at h3
    push_cast at h3
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (harmonicComponentSq_nonneg 6 _ g)
    simp only [sphericalEigenvalue]
    push_cast
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith

/-- The partial masses are at most the total. -/
theorem sum_harmonicComponentSq_le {g : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (n : ℕ) :
    ∑ j ∈ Finset.range n, harmonicComponentSq 6 j g ≤ ∫ ξ, g ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have h1 := sphere_l2_parseval 6 g hg
  simp only [Real.norm_eq_abs, sq_abs] at h1
  exact sum_le_hasSum _ (fun j _ => harmonicComponentSq_nonneg 6 j g) h1

/-- The trace of an array is the sum over any orthonormal basis of the target. -/
theorem sum_shiftedJacobiForm_arrayColumn (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ) {f : (𝔼 6) → 𝔼 k}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (L : (𝔼 6) →L[ℝ] 𝔼 k)
    (b b' : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)) :
    ∑ α, shiftedJacobiForm h u (arrayColumn u f L (b α))
      = ∑ α, shiftedJacobiForm h u (arrayColumn u f L (b' α)) := by
  have key : ∀ c : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k),
      ∑ α, shiftedJacobiForm h u (arrayColumn u f L (c α))
        = (∑ α, shiftedJacobiBilin h u (fun ξ => ⟪u ξ, f ξ⟫ • c α - ⟪u ξ, c α⟫ • f ξ)
            (fun ξ => ⟪u ξ, f ξ⟫ • c α - ⟪u ξ, c α⟫ • f ξ))
          + 2 * (∑ α, shiftedJacobiBilin h u (conformalField u (L.adjoint (c α)))
            (fun ξ => ⟪u ξ, f ξ⟫ • c α - ⟪u ξ, c α⟫ • f ξ))
          + ∑ α, shiftedJacobiBilin h u (conformalField u (L.adjoint (c α)))
            (conformalField u (L.adjoint (c α))) := by
    intro c
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h1 := contDiffOn_homExt_rotation (d := 6) hu.contDiffOn hf (c α)
    have h2 := contDiffOn_homExt_conformalField (d := 6) hu.contDiffOn (L.adjoint (c α))
    have h3 := shiftedJacobiForm_add_smul (d := 6) h 1 hu.contDiffOn h2 h1
    simp only [one_smul] at h3
    rw [shiftedJacobiBilin_self, shiftedJacobiBilin_self]
    refine Eq.trans ?_ (h3.trans (by ring))
    rfl
  rw [key b, key b', sum_shiftedJacobiBilin_rotation (d := 6) hu h hf hf b,
    sum_shiftedJacobiBilin_rotation (d := 6) hu h hf hf b',
    sum_shiftedJacobiBilin_conformal_rotation (d := 6) hu hharm h hf L b,
    sum_shiftedJacobiBilin_conformal_rotation (d := 6) hu hharm h hf L b',
    sum_shiftedJacobiBilin_conformal (d := 6) hu hharm h L L b,
    sum_shiftedJacobiBilin_conformal (d := 6) hu hharm h L L b']
  simp only [sum_inner_conformalField_adjoint (d := 6) u L L b
    (EuclideanSpace.basisFun (Fin 7) ℝ), sum_inner_conformalField_adjoint (d := 6) u L L b'
    (EuclideanSpace.basisFun (Fin 7) ℝ)]

/-- **Omitting columns** (`main.tex` lines 1257–1259). In an orthonormal basis `b` of the target let
`J` be a set of `k - r` columns, each of which has form at least the scalar form of `q = u · f`.
Then `H^{[r]} ≥ 0`: the other columns are nonnegative by stability. -/
theorem reducedTrace_nonneg_of_omitted (hu : IsStableLink 6 k u) {f : (𝔼 6) → 𝔼 k}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (L : (𝔼 6) →L[ℝ] 𝔼 k) {r : ℝ}
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)) (J : Finset (Fin (k + 1)))
    (hJ : (J.card : ℝ) = k - r)
    (hcol : ∀ α ∈ J, scalarJacobiForm (hShift 6) u (fun ξ => ⟪u ξ, f ξ⟫)
      ≤ shiftedJacobiForm (hShift 6) u (arrayColumn u f L (b α))) :
    0 ≤ reducedTrace (d := 6) r (hShift 6) u f L := by
  have h1 := sum_shiftedJacobiForm_arrayColumn hu.toIsSmoothLink hu.harmonic (hShift 6) hf L
    (EuclideanSpace.basisFun (Fin (k + 1)) ℝ) b
  simp only [EuclideanSpace.basisFun_apply] at h1
  rw [reducedTrace, h1, ← Finset.sum_add_sum_compl J, ← hJ]
  have h2 : (J.card : ℝ) * scalarJacobiForm (hShift 6) u (fun ξ => ⟪u ξ, f ξ⟫)
      ≤ ∑ α ∈ J, shiftedJacobiForm (hShift 6) u (arrayColumn u f L (b α)) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hcol
  have h3 : 0 ≤ ∑ α ∈ Jᶜ, shiftedJacobiForm (hShift 6) u (arrayColumn u f L (b α)) :=
    Finset.sum_nonneg fun α _ => hu.stable _
      (arrayColumn_isLinkVariation (d := 6) hu.toIsSmoothLink hf L _)
  linarith

end HarmonicMap
