module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Singular value frames

`main.tex` lines 447–449: source and target orthonormal bases in which a linear map is diagonal
with increasing nonnegative entries. Mathlib has the singular values (`LinearMap.singularValues`)
and the spectral theorem, but not the two bases.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- **Singular value decomposition with ordered entries**: `A e_i = s_i b_i` and `Aᵗ b_i = s_i e_i`
for orthonormal bases `e`, `b` and `0 ≤ s_0 ≤ s_1 ≤ ⋯`. -/
theorem exists_singular_frames {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {n : ℕ} (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n)
    (A : E →L[ℝ] F) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ E) (b : OrthonormalBasis (Fin n) ℝ F) (s : Fin n → ℝ),
      (∀ i, 0 ≤ s i) ∧ Monotone s ∧ (∀ i, A (e i) = s i • b i) ∧
        ∀ i, ContinuousLinearMap.adjoint A (b i) = s i • e i := by
  sorry

end HarmonicMap
