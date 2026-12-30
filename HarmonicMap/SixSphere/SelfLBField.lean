module

public import HarmonicMap.Defs.SelfLB
public import HarmonicMap.SixSphere.SelfWHSixLift
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Projections of the normalized linear field

III.6A.5 of `main.tex`. Extract the two contractions directly from
the rows of the matrix. The transpose distinguishes the skew input.
-/

open MeasureTheory Metric Set Matrix Finset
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

/-- Coordinate representatives of the linear harmonic in the matrix normalization. -/
theorem self_lb_field (M : 𝕄) (k : Fin 6) :
    ⇑(selfLBField M k) =ᵐ[σ] fun η => selfAKLinear M η k := by
  let x : 𝔽 := WithLp.toLp 2 (M k)
  have hx : ⇑(selfLALinear x) =ᵐ[σ] fun η => ⟪(η : 𝔽), x⟫ := (self_wh_six_lift _).2.1
  filter_upwards [Lp.coeFn_smul (Real.sqrt 6) (selfLALinear x), hx] with η h he
  have hw : ⟪(η : 𝔽), x⟫ = (toEuclideanLin M η k : ℝ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  change (Real.sqrt 6 • selfLALinear x : 𝓛) η = _
  rw [h, Pi.smul_apply, he, hw]
  rfl

/-- The normal component of a normalized linear field. -/
theorem self_lb_field_normal (M : 𝕄) :
    ⇑(selfModeContract (selfLBField M)) =ᵐ[σ] fun η =>
      Real.sqrt 6 * ⟪(η : 𝔽), toEuclideanLin M η⟫ := by
  let b := selfLBField M
  let B := selfAKLinear M
  have hb (k : Fin 6) : ⇑(b k) =ᵐ[σ] fun η => B η k := self_lb_field M k
  have e : ⇑(selfModeContract b) =ᵐ[σ] fun η => ⟪(η : 𝔽), B η⟫ := by
    let f := fun k => sphereMul 5 (EuclideanSpace.single k 1) (b k)
    have he (k : Fin 6) : ⇑(f k) =ᵐ[σ] fun η => B η k * (η : 𝔽) k := by
      filter_upwards [coeFn_sphereMul 5 (EuclideanSpace.single k 1) (b k),
        hb k] with η hm hk
      simp only [f, hm, hk, EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_comm]
    filter_upwards [Lp.coeFn_fun_finsetSum univ f, ae_all_iff.mpr he] with η hs hη
    change (∑ k, f k) η = _
    rw [hs]
    simp only [hη, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  filter_upwards [e] with η h
  exact h.trans (real_inner_smul_right (η : 𝔽) (toEuclideanLin M η) (Real.sqrt 6))

/-- The axial component of the linear field is represented by the transpose. -/
theorem self_lb_field_axis (M : 𝕄) (d : 𝔽) :
    selfModeAxis d (selfLBField M) = Real.sqrt 6 • selfLALinear (toEuclideanLin Mᵀ d) := by
  let c := selfLBField M
  let C := selfAKLinear M
  have hc (k : Fin 6) : ⇑(c k) =ᵐ[σ] fun η => C η k := self_lb_field M k
  have e : ⇑(selfModeAxis d c) =ᵐ[σ] fun η => ⟪C η, d⟫ := by
    let g := fun k => d k • c k
    have he (k : Fin 6) : ⇑(g k) =ᵐ[σ] fun η => d k * C η k := by
      filter_upwards [Lp.coeFn_smul (d k) (c k), hc k] with η hm hk
      simp only [g, hm, Pi.smul_apply, smul_eq_mul, hk]
    filter_upwards [Lp.coeFn_fun_finsetSum univ g, ae_all_iff.mpr he] with η hs hη
    change (∑ k, g k) η = _
    rw [hs]
    simp only [hη, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  let a := toEuclideanLin Mᵀ d
  apply Lp.ext
  have ha : ⇑(selfLALinear a) =ᵐ[σ] fun η => ⟪(η : 𝔽), a⟫ := (self_wh_six_lift a).2.1
  filter_upwards [e, ha, Lp.coeFn_smul (Real.sqrt 6) (selfLALinear a)] with η h h₁ h₂
  change selfModeAxis d c η = (Real.sqrt 6 • selfLALinear a : 𝓛) η
  rw [h, h₂, Pi.smul_apply, smul_eq_mul, h₁]
  unfold C selfAKLinear a
  rw [real_inner_smul_left, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]

end HarmonicMap
