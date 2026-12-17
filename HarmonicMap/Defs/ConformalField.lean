module

public import HarmonicMap.Defs.Calculus

/-!
# The conformal fields of `lem:pairs`

`main.tex` line 363: `Z_i = F ∇ξ_i` with `F = du`, the image under `du` of the conformal field
`∇ξ_i` of the sphere. For a direction `a` of the ambient space, `Z_a = du(∇⟨ξ, a⟩)`. Since the
degree-0 extension has zero radial derivative, `Z_a ξ = D(homExt u)(ξ) a` on the sphere.
-/

@[expose] public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The field `Z_a = D(homExt u)(·) a` along `u` (`main.tex` line 363, `Z_i = F ∇ξ_i`).
Off the origin it is homogeneous of degree `-1`; only its values on the unit sphere matter, and
its degree-0 extension is `homExt (conformalField u a)`. -/
noncomputable def conformalField (u : E → F) (a : E) : E → F :=
  fun x => fderiv ℝ (homExt u) x a

end HarmonicMap
