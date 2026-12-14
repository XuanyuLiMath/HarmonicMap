module

public import HarmonicMap.Defs.Calculus

/-!
# Calculus of degree-0 homogeneous extensions

Facts about `homExt W x = W (‖x‖⁻¹ • x)` used throughout the extrinsic sphere calculus:
agreement with a homogeneous map off the origin, vanishing radial derivative (Euler's identity in
degree 0), and the `r⁻²` scaling of `|∇ homExt W|²`. Stated for general inner product spaces for
reuse in all dimensions.
-/

open scoped ContDiff

@[expose] public section

namespace HarmonicMap

/-- A positively degree-0 homogeneous map agrees with its degree-0 extension off the origin. -/
theorem homExt_eqOn_of_homogeneous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {U : E → F}
    (hU : ∀ c : ℝ, 0 < c → ∀ x, U (c • x) = U x) :
    Set.EqOn (homExt U) U ({0}ᶜ : Set E) := by
  sorry

/-- The radial derivative of a degree-0 extension vanishes: `D(homExt W)(x) x = 0` for `x ≠ 0`. -/
theorem fderiv_homExt_apply_self_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {W : E → F} (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (homExt W) x x = 0 := by
  sorry

/-- `|∇ homExt W|²(r x) = r⁻² |∇ homExt W|²(x)` for `r > 0`, `x ≠ 0`. -/
theorem gradNormSq_homExt_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {W : E → F} (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set E)) {r : ℝ} (hr : 0 < r) {x : E}
    (hx : x ≠ 0) :
    gradNormSq (homExt W) (r • x) = (r ^ 2)⁻¹ * gradNormSq (homExt W) x := by
  sorry

end HarmonicMap
