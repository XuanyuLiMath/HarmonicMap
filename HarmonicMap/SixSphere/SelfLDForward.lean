module

public import HarmonicMap.SixSphere.SelfLBConstant
import Mathlib.Tactic.Ring

/-!
# The forward placement of the matrix derivative

III.6A.5 of `main.tex`, (6A.3). The derivative on the cubic field
acts on the scalar weight and on the symmetric matrix. The latter
term combines with the derivative on the linear field.
-/

open MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "σ" => sphereMeasure 𝔽
local notation "𝓑" => (Fin 6 → Lp ℝ 2 σ)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The two forward pairs expressed in the rows for the field and its derivative. -/
theorem self_ld_forward (O R : 𝕄) {x X : 𝓑}
    (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun η => toEuclideanLin O (η : 𝔽) k)
    (hX : ∀ k, ⇑(X k) =ᵐ[σ] fun η => toEuclideanLin R (η : 𝔽) k)
    (J M d D P : 𝔽) (t c r : ℝ) {y : 𝓑} (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) :
    let C := selfLBCubic (selfAKSym O)
    let E := selfLBCubic (selfAKSym R)
    let K := (6 : ℝ) • d + P
    let L := c • K - (2 * t * r) • D
    let H := (10 : ℝ) • d - P
    selfPairLeft 1 t 0 J M d D P x y X -
      selfPairRight 2 t 0 J M d D P y (c • C) (r • C + c • E) =
      selfLBFull (selfAKSym O) (selfAKSkew O) (-selfAKTrace O) (J + M) M H c L y +
      selfLBFull (selfAKSym R) (selfAKSkew R) (-selfAKTrace R) 0 0 ((2*t) • D) c
        ((-(2*t*c)) • D) y := by
  intro C E K L H
  have ho : selfPairLeft 1 t 0 J M d D P x y 0 -
      selfPairRight 2 t 0 J M d D P y (c • C) (r • C) =
      selfLBFull (selfAKSym O) (selfAKSkew O) (-selfAKTrace O) (J + M) M H c L y :=
    self_lb_constant O hx J M d D P t c r hy
  have hr := self_lb_full R hX 0 0 ((2*t) • D) c ((-(2*t*c)) • D) hy
  simp only [smul_zero, zero_sub, zero_add, self_lb_skew_scale] at hr
  rw [← ho, ← hr]
  simp only [selfPairLeft, selfPairRight, zero_div, zero_smul, sub_zero,
    self_mode_zero_left, self_mode_add_right, self_lb_scale, E]
  ring

end HarmonicMap
