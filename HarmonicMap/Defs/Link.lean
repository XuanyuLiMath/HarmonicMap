module

public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Defs.Sphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Links `u : S^d → S^k` and the shifted Jacobi form `H`

`main.tex` `pr:link`, equation `eq:link` (lines 232–247), and the definitions after it
(lines 287–294). Link dimension `d = n - 1`, shift `h = (d - 1)² / 4`.

Calculus on `S^d` is extrinsic (`CLAUDE.md`): a function `u` on `S^d ⊂ ℝ^{d+1}` is identified with
its degree-0 extension `homExt u`, and `du`, `|∇u|²`, `Δu` are the ambient derivative,
`gradNormSq`, and Laplacian of `homExt u`, evaluated on the sphere. For a degree-0 function the
polar formula `Δ = ∂ᵣ² + (d/r) ∂ᵣ + r⁻² Δ_{S^d}` shows that this is the intrinsic Laplacian at
`r = 1`. A link is any function on `ℝ^{d+1}`; only its values on the unit sphere matter.

Integrals over `S^d` use the normalized measure `sphereMeasure` (total mass `1`).
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- The shift `h = (d - 1)² / 4` of `eq:link`, the sharp constant in the radial Hardy inequality
`∫₀^∞ r^d η'² ≥ h ∫₀^∞ r^{d-2} η²`. -/
noncomputable def hShift (d : ℕ) : ℝ :=
  ((d : ℝ) - 1) ^ 2 / 4

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The shifted Jacobi form along a link `u`, with shift `h`:
`∫_{S^d} (|dW|² + (h - |∇u|²) |W|²)` for the normalized measure.
`shiftedJacobiForm (hShift d) u W` is `H(W)` of `eq:link`;
`shiftedJacobiForm 0 u W` is the Jacobi form `Q(W) = H(W) - h ‖W‖²` (`main.tex` line 287). -/
noncomputable def shiftedJacobiForm (h : ℝ) (u W : E → F) : ℝ :=
  ∫ ξ, (gradNormSq (homExt W) ξ + (h - gradNormSq (homExt u) ξ) * ‖W ξ‖ ^ 2) ∂(sphereMeasure E)

/-- Test fields of `eq:link`: `W` is a smooth field along `u` perpendicular to `u`
(smoothness of `W` on the sphere is smoothness of its degree-0 extension off the origin). -/
def IsLinkVariation (u W : E → F) : Prop :=
  ContDiffOn ℝ ∞ (homExt W) {0}ᶜ ∧ ∀ ξ ∈ sphere (0 : E) 1, ⟪u ξ, W ξ⟫ = 0

end General

/-- A smooth link `u : S^d → S^k`: its degree-0 extension is smooth off the origin and it maps the
unit sphere of `ℝ^{d+1}` into the unit sphere of `ℝ^{k+1}`. -/
structure IsSmoothLink (d k : ℕ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))) : Prop where
  /-- `homExt u` is `C^∞` on `ℝ^{d+1} \ {0}`, i.e. `u` is smooth on `S^d`. -/
  contDiffOn : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ
  /-- `u (S^d) ⊆ S^k`. -/
  mapsTo_sphere : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
    u ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- A smooth link satisfying `eq:link`: `Δu + |∇u|² u = 0` on `S^d` and `H(W) ≥ 0` for every
smooth field `W` along `u` perpendicular to `u`. -/
structure IsStableLink (d k : ℕ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))) : Prop
    extends IsSmoothLink d k u where
  /-- The harmonic-map equation of the link, `Δu + |∇u|² u = 0` on `S^d` (extrinsic form). -/
  harmonic : IsHarmonicMapOn (homExt u) (sphere 0 1)
  /-- `H(W) ≥ 0` for every admissible `W` (`eq:link`, second line). -/
  stable : ∀ W, IsLinkVariation u W → 0 ≤ shiftedJacobiForm (hShift d) u W

end HarmonicMap
