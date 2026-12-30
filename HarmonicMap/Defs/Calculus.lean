module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pointwise calculus for sphere-valued maps

Basic pointwise objects used to state the harmonic-map equation and the second variation
(`main.tex`, Introduction, lines ~115–128, and `pr:link`, `eq:link`).

* `HarmonicMap.gradNormSq f x` is `|∇f(x)|² = ∑ᵢ |∂ᵢ f(x)|²`, the squared Hilbert–Schmidt norm of
  the Fréchet derivative, computed in `stdOrthonormalBasis ℝ E` (the value does not depend on the
  orthonormal basis, see `sum_normSq_apply_orthonormalBasis`).
* `HarmonicMap.homExt u` is the degree-0 homogeneous extension `x ↦ u (x / |x|)` of a function `u`
  on the unit sphere. Following the project convention ("calculus on `S^d` is extrinsic"), a
  function on `S^d` is identified with this extension and its differential/Laplacian are the
  ambient ones of the extension.
* `HarmonicMap.IsHarmonicMapOn U s` is the pointwise equation `ΔU + |∇U|² U = 0` on `s`, with
  Mathlib's Laplacian `Δ = div ∇` (non-positive convention, `main.tex` line 115).
-/

open scoped ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `|∇f(x)|²`: the squared Hilbert–Schmidt norm `∑ᵢ ‖Df(x) eᵢ‖²` of the Fréchet derivative of
`f` at `x`, for the orthonormal basis `eᵢ = stdOrthonormalBasis ℝ E i`. -/
noncomputable def gradNormSq (f : E → F) (x : E) : ℝ :=
  ∑ i, ‖fderiv ℝ f x (stdOrthonormalBasis ℝ E i)‖ ^ 2

/-- The degree-0 homogeneous extension `x ↦ u (|x|⁻¹ x)` of a function `u` given on the unit
sphere. Its value at `0` is the junk value `u 0` and is never used. -/
noncomputable def homExt (u : E → F) : E → F :=
  fun x ↦ u (‖x‖⁻¹ • x)

/-- The harmonic-map equation into the unit sphere, `ΔU + |∇U|² U = 0`, at every point of `s`
(`main.tex` line 116, in its smooth pointwise form). -/
def IsHarmonicMapOn (U : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, Δ U x + gradNormSq U x • U x = 0

end HarmonicMap
