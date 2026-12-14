module

public import HarmonicMap.Defs.Calculus

/-!
# The separated test field

`sepTestField η W x = η ‖x‖ • homExt W x`, i.e. `Ψ(rξ) = η(r) W(ξ)` in polar coordinates
(`main.tex` `pr:link`, lines 260–261). It is the test field of the radial Hardy /
separation-of-variables argument that turns stability of a homogeneous map into `H(W) ≥ 0`.
-/

@[expose] public section

namespace HarmonicMap

/-- The separated test field `x ↦ η(‖x‖) • W(x / ‖x‖)`. -/
noncomputable def sepTestField {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (η : ℝ → ℝ) (W : E → F) : E → F :=
  fun x => η ‖x‖ • homExt W x

end HarmonicMap
