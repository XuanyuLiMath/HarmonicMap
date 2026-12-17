module

public import HarmonicMap.Defs.JacobiBilin
public import HarmonicMap.Link.JacobiForm
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Cauchy–Schwarz for the Jacobi form

For a stable link the form `H` is nonnegative on tangent fields, so
`(∑ H(Vᵢ, Wᵢ))² ≤ (∑ H(Vᵢ)) (∑ H(Wᵢ))` for finite families of tangent fields. `main.tex` `pr:low`
(line 424) uses it for the columns of matrices of fields (`main.tex` lines 291–294: forms are summed
over columns).
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- The diagonal of the polarized form is the shifted Jacobi form. -/
theorem shiftedJacobiBilin_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (h : ℝ) (u V : E → F) :
    shiftedJacobiBilin h u V V = shiftedJacobiForm h u V := by
  simp only [shiftedJacobiBilin, shiftedJacobiForm, gradInner_self, real_inner_self_eq_norm_sq]

/-- `H(W + t V) = H(W) + 2 t H(V, W) + t² H(V)` for smooth fields. -/
theorem shiftedJacobiForm_add_smul {d k : ℕ} (h t : ℝ)
    {u V W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ)
    (hW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ) :
    shiftedJacobiForm h u (fun ξ => W ξ + t • V ξ)
      = shiftedJacobiForm h u W + 2 * t * shiftedJacobiBilin h u V W
        + t ^ 2 * shiftedJacobiForm h u V := by
  sorry

/-- Cauchy–Schwarz for finite families of tangent fields, at any shift `h` for which the form
`shiftedJacobiForm h u` is nonnegative on tangent fields. For a stable link this applies with
`h = hShift d` (`IsStableLink.stable`). -/
theorem sq_sum_shiftedJacobiBilin_le {d k : ℕ} {ι : Type*} [Fintype ι] {h : ℝ}
    {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (hnonneg : ∀ W, IsLinkVariation u W → 0 ≤ shiftedJacobiForm h u W)
    {V W : ι → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hV : ∀ i, IsLinkVariation u (V i)) (hW : ∀ i, IsLinkVariation u (W i)) :
    (∑ i, shiftedJacobiBilin h u (V i) (W i)) ^ 2
      ≤ (∑ i, shiftedJacobiForm h u (V i)) * ∑ i, shiftedJacobiForm h u (W i) := by
  have key : ∀ t : ℝ, 0 ≤ (∑ i, shiftedJacobiForm h u (V i)) * (t * t)
      + (2 * ∑ i, shiftedJacobiBilin h u (V i) (W i)) * t
      + ∑ i, shiftedJacobiForm h u (W i) := fun t => by
    have h1 : 0 ≤ ∑ i, shiftedJacobiForm h u (fun ξ => W i ξ + t • V i ξ) :=
      Finset.sum_nonneg fun i _ => hnonneg _
        ⟨(hW i).1.add ((hV i).1.const_smul t), fun ξ hξ => by
          rw [inner_add_right, real_inner_smul_right, (hW i).2 ξ hξ, (hV i).2 ξ hξ]
          ring⟩
    simp only [fun i => shiftedJacobiForm_add_smul h t hu (hV i).1 (hW i).1,
      Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith

end HarmonicMap
