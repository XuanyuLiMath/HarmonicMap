module

public import HarmonicMap.Defs.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pointwise rules for the Laplacian

The product rule, the Laplacian of the norm, and the commutation of `Δ` with a directional
derivative. They give the equation satisfied by the conformal fields `Z_a` (`main.tex` lines
390–395).
-/

open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Product rule: `Δ(φ G) = φ ΔG + 2 DG(∇φ) + (Δφ) G`. -/
theorem laplacian_fun_smul {φ : E → ℝ} {G : E → F} {x : E} (hφ : ContDiffAt ℝ 2 φ x)
    (hG : ContDiffAt ℝ 2 G x) :
    Δ (fun y => φ y • G y) x
      = φ x • Δ G x + (2 : ℝ) • fderiv ℝ G x (gradient φ x) + Δ φ x • G x := by
  sorry

/-- `Δ|x| = (dim E - 1) / |x|` off the origin. -/
theorem laplacian_norm {x : E} (hx : x ≠ 0) :
    Δ (fun y : E => ‖y‖) x = ((Module.finrank ℝ E : ℝ) - 1) / ‖x‖ := by
  sorry

/-- `Δ` commutes with a directional derivative: `Δ(∂_a f) = ∂_a(Δf)` for `f` of class `C³`. -/
theorem laplacian_fderiv_apply {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) (a : E) :
    Δ (fun y => fderiv ℝ f y a) x = fderiv ℝ (Δ f) x a := by
  sorry

/-- `|∇f|²` is smooth where `f` is. -/
theorem contDiffOn_gradNormSq {f : E → F} {s : Set E} (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) :
    ContDiffOn ℝ ∞ (gradNormSq f) s := by
  sorry

end HarmonicMap
