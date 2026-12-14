module

public import HarmonicMap.Defs.GradInner

/-!
# Calculus of degree-0 homogeneous extensions

Facts about `homExt W x = W (‖x‖⁻¹ • x)` used throughout the extrinsic sphere calculus:
agreement with a homogeneous map off the origin, vanishing radial derivative (Euler's identity in
degree 0), and the `r⁻²` scaling of `|∇ homExt W|²`. Stated for general inner product spaces for
reuse in all dimensions.
-/

open scoped ContDiff Laplacian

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

/-- The degree-0 extension of a map smooth off the origin is smooth off the origin. -/
theorem contDiffOn_homExt_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} (hg : ContDiffOn ℝ ∞ g ({0}ᶜ : Set E)) :
    ContDiffOn ℝ ∞ (homExt g) ({0}ᶜ : Set E) := by
  sorry

/-- `homExt U` is positively homogeneous of degree `0`. -/
theorem homExt_smul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (U : E → F) {r : ℝ} (hr : 0 < r)
    (x : E) : homExt U (r • x) = homExt U x := by
  sorry

/-- `⟨∇ homExt f, ∇ homExt g⟩(r x) = r⁻² ⟨∇ homExt f, ∇ homExt g⟩(x)` for `r > 0`, `x ≠ 0`. -/
theorem gradInner_homExt_homExt_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : E → F} (hf : ContDiffOn ℝ ∞ (homExt f) ({0}ᶜ : Set E))
    (hg : ContDiffOn ℝ ∞ (homExt g) ({0}ᶜ : Set E)) {r : ℝ} (hr : 0 < r) {x : E} (hx : x ≠ 0) :
    gradInner (homExt f) (homExt g) (r • x) = (r ^ 2)⁻¹ * gradInner (homExt f) (homExt g) x := by
  sorry

/-- `Δ (homExt f) (r x) = r⁻² Δ (homExt f) x` for `r > 0`, `x ≠ 0` (degree `-2`). -/
theorem laplacian_homExt_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} (hf : ContDiffOn ℝ ∞ (homExt f) ({0}ᶜ : Set E)) {r : ℝ} (hr : 0 < r) {x : E}
    (hx : x ≠ 0) : Δ (homExt f) (r • x) = (r ^ 2)⁻¹ • Δ (homExt f) x := by
  sorry

/-- The restriction to the unit sphere of a field whose degree-0 extension is continuous off the
origin is continuous (on the sphere subtype). -/
theorem continuous_sphere_restrict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u : E → F} (hu : ContinuousOn (homExt u) ({0}ᶜ : Set E)) :
    Continuous (fun ξ : Metric.sphere (0 : E) 1 => u (ξ : E)) := by
  sorry

/-- For a degree-0 homogeneous `U`, `|∇U|² = |∇ homExt U|²` off the origin. -/
theorem gradNormSq_eqOn_homExt_of_homogeneous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {U : E → F} (hU : ∀ c : ℝ, 0 < c → ∀ x, U (c • x) = U x) :
    Set.EqOn (gradNormSq U) (gradNormSq (homExt U)) ({0}ᶜ : Set E) := by
  sorry

/-- The degree-0 extension of a map continuous off the origin is continuous off the origin. -/
theorem continuousOn_homExt_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} (hφ : ContinuousOn φ ({0}ᶜ : Set E)) :
    ContinuousOn (homExt φ) ({0}ᶜ : Set E) := by
  sorry

/-- Composing with a continuous linear map preserves smoothness of the degree-0 extension. -/
theorem contDiffOn_homExt_CLM_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (K : F →L[ℝ] G) {u : E → F}
    (hu : ContDiffOn ℝ ∞ (homExt u) ({0}ᶜ : Set E)) :
    ContDiffOn ℝ ∞ (homExt (fun ζ => K (u ζ))) ({0}ᶜ : Set E) := by
  sorry

end HarmonicMap
