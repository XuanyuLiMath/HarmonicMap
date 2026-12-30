module

public import HarmonicMap.SixSphere.SelfLBField
public import HarmonicMap.SixSphere.SelfLAQuadratic
import Mathlib.Tactic.Ring

/-!
# The linear field of a symmetric trace-free matrix

III.6A.5 of `main.tex`. The first mode is four times the lowering
step applied to the quadratic form, with the angular factor √6.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Both the coordinate derivative and the full contraction of a symmetric input. -/
theorem self_lb_sym (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) :
    selfModeContract (selfLBField S) = Real.sqrt 6 • selfLAQuadratic S ∧
      ∀ k, selfLBField S k = (4 * Real.sqrt 6) • degreeStep 5 1 k (selfLAQuadratic S) := by
  constructor
  · have he : ⇑(selfLAQuadratic S) =ᵐ[σ] fun η => ⟪(η : 𝔽), toEuclideanLin S η⟫ :=
      (self_multiplier_projection S hs ht).1
    apply Lp.ext
    filter_upwards [self_lb_field_normal S, he, Lp.coeFn_smul (Real.sqrt 6) (selfLAQuadratic S)]
      with η h hp h₁
    rw [h, h₁, Pi.smul_apply, smul_eq_mul, hp]
  · intro k
    let w := degreeStep 5 1 k (selfLAQuadratic S)
    have hp : ⇑w =ᵐ[σ] fun η => ⟪EuclideanSpace.single k 1, toEuclideanLin S (η : 𝔽)⟫ / 4 :=
      (self_multiplier_projection S hs ht).2 (EuclideanSpace.single k 1)
    change selfLBField S k = (4 * Real.sqrt 6) • w
    apply Lp.ext
    filter_upwards [self_lb_field S k, hp, Lp.coeFn_smul (4 * Real.sqrt 6) w]
      with η h he h₁
    rw [h, h₁, Pi.smul_apply, smul_eq_mul, he, EuclideanSpace.inner_single_left,
      conj_trivial, one_mul]
    change Real.sqrt 6 * toEuclideanLin S η k = _
    ring

/-- Pair the first directional product with the fourfold lowering step. -/
theorem self_lb_sym_product (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (a : 𝔽) (y : 𝓑) :
    selfModeProduct a (selfLBField S) y =
      (4 * Real.sqrt 6) * selfModeProduct a (fun k => degreeStep 5 1 k (selfLAQuadratic S)) y := by
  simp only [selfModeProduct, (self_lb_sym S hs ht).2, map_smul, real_inner_smul_left,
    Finset.mul_sum]

end HarmonicMap
