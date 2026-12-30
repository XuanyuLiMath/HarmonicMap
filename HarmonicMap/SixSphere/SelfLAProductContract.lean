module

public import HarmonicMap.Defs.SelfLAProduct
import HarmonicMap.SixSphere.SelfModeParseval
import HarmonicMap.SixSphere.SelfWHSixLift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Contraction of a projected linear product

III.6A.3 of `main.tex`, (EV8). The degree-two part of each quadratic
coordinate is obtained by subtracting its spherical mean.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem la_product_step (a b : 𝔽) :
    ⇑(dirStep 5 2 a (selfLALinear b)) =ᵐ[σ] fun η =>
      ⟪(η : 𝔽), a⟫ * ⟪(η : 𝔽), b⟫ - ⟪a, b⟫ / 6 := by
  let w := selfLALinear b
  let g := fun η : 𝕋 => (⟪(η : 𝔽), a⟫ * ⟪(η : 𝔽), b⟫ : ℝ)
  have hw : w ∈ sphericalHarmonic 5 1 := (self_wh_six_lift b).1
  have he : ⇑(sphereMul 5 a w) =ᵐ[σ] g := by
    filter_upwards [coeFn_sphereMul 5 a w, (self_wh_six_lift b).2.1] with η h hη
    exact h.trans (congrArg (⟪(η : 𝔽), a⟫ * ·) hη)
  have hg : MemLp g 2 σ := (Lp.memLp _).ae_eq he
  have h₀ : ⇑(dirStep 5 0 a w) =ᵐ[σ] fun _ => ⟪a, b⟫ / 6 := by
    have h := self_mode_mean hg
    rw [harmonicProj_of_ae_eq (j := 0) he.symm] at h
    have hi : (∫ η, g η ∂σ) = ⟪a, b⟫ / 6 := by
      simpa only [show ((5 : ℕ) : ℝ) + 1 = 6 by norm_num] using sphere_inner_moment 5 a b
    rw [hi] at h
    exact h
  have hs : dirStep 5 2 a w = sphereMul 5 a w - dirStep 5 0 a w :=
    eq_sub_iff_add_eq.mpr (sphereMul_eq_dirStep_add (l := 0) a hw).1.symm
  change ⇑(dirStep 5 2 a w) =ᵐ[σ] _
  rw [hs]
  filter_upwards [Lp.coeFn_sub (sphereMul 5 a w) (dirStep 5 0 a w), he, h₀] with η h h₁ h₂
  rw [h, Pi.sub_apply, h₁, h₂]

/-- The constant removed from the product of two linear forms is their moment. -/
theorem self_la_product_coordinate (M : 𝕄) (a : 𝔽) (k : Fin 6) :
    ⇑(selfLAProduct M a k) =ᵐ[σ] fun η => Real.sqrt 6 *
      (⟪(η : 𝔽), a⟫ * toEuclideanLin M η k - toEuclideanLin M a k / 6) := by
  let b : 𝔽 := WithLp.toLp 2 (M k)
  have hb (w : 𝔽) : ⟪w, b⟫ = (toEuclideanLin M w k : ℝ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  filter_upwards [Lp.coeFn_smul (Real.sqrt 6) (dirStep 5 2 a (selfLALinear b)),
    la_product_step a b] with η h he
  rw [hb, hb] at he
  exact h.trans (congrArg (Real.sqrt 6 * ·) he)

/-- The contraction of the degree-two product, for an arbitrary matrix. -/
theorem self_la_product_contract (M : 𝕄) (a : 𝔽) :
    ⇑(selfModeContract (selfLAProduct M a)) =ᵐ[σ] fun η => Real.sqrt 6 *
      (⟪(η : 𝔽), a⟫ * ⟪(η : 𝔽), toEuclideanLin M η⟫ - ⟪(η : 𝔽), toEuclideanLin M a⟫ / 6) := by
  let f := fun k => sphereMul 5 (EuclideanSpace.single k 1) (selfLAProduct M a k)
  have hf (k : Fin 6) : ⇑(f k) =ᵐ[σ] fun η => (η : 𝔽) k * (Real.sqrt 6 *
      (⟪(η : 𝔽), a⟫ * toEuclideanLin M η k - toEuclideanLin M a k / 6)) := by
    filter_upwards [coeFn_sphereMul 5 (EuclideanSpace.single k 1) (selfLAProduct M a k),
      self_la_product_coordinate M a k] with η h he
    simp only [f, h, he, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum univ f, ae_all_iff.mpr hf] with η hs he
  change (∑ k, f k) η = _
  rw [hs, PiLp.inner_apply (η : 𝔽) (toEuclideanLin M η),
    PiLp.inner_apply (η : 𝔽) (toEuclideanLin M a), mul_sum, Finset.sum_div,
    ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [he]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

end HarmonicMap
