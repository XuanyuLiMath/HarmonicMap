module

public import HarmonicMap.Sphere.TensorStep

/-!
# Coordinate products of angular modes

III.2C.3, `main.tex` lines 11339–11378. The linear test of the product
and the coordinate tests of the contraction can both be taken in scalar
`L²` using the representatives of the two vector fields.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

variable {B C : 𝔽 → 𝔽} {b c : Fin 6 → 𝓛}

private theorem mode_product_coordinates (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => B η k)
    (v : Fin 6 → 𝔽) :
    ∀ᵐ η ∂σ, ∀ k, sphereMul 5 (v k) (b k) η = ⟪(η : 𝔽), v k⟫ * B η k := by
  refine ae_all_iff.mpr fun k => ?_
  filter_upwards [coeFn_sphereMul 5 (v k) (b k), hb k] with η hm hk
  rw [hm, hk]

/-- A linear test of the scalar product of the two fields, as in `T₁`. -/
theorem self_mode_product (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => B η k)
    (hc : ∀ k, ⇑(c k) =ᵐ[σ] fun η => C η k) (a : 𝔽) :
    (∫ η : 𝕋, ⟪(η : 𝔽), a⟫ * ⟪B η, C η⟫ ∂σ) =
      ∑ k, ⟪sphereMul 5 a (b k), c k⟫ := by
  have he : (fun η : 𝕋 => ⟪(η : 𝔽), a⟫ * ⟪B η, C η⟫)
      =ᵐ[σ] fun η => ∑ k, sphereMul 5 a (b k) η * c k η := by
    have hc' : ∀ᵐ η ∂σ, ∀ k, c k η = C η k := ae_all_iff.mpr hc
    filter_upwards [mode_product_coordinates hb (fun _ => a), hc'] with η hm hn
    rw [PiLp.inner_apply (B η) (C η), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hm, hn, RCLike.inner_apply, conj_trivial]
    ring
  rw [integral_congr_ae he,
    integral_finsetSum _ fun k _ => integrable_coeFn_mul (sphereMul 5 a (b k)) (c k)]
  exact sum_congr rfl fun k _ =>
    (inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl).symm

/-- One component of the second field paired with the angular contraction of the first. -/
theorem self_mode_product_contract (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => B η k)
    (hc : ∀ k, ⇑(c k) =ᵐ[σ] fun η => C η k) (k : Fin 6) :
    (∫ η : 𝕋, ⟪(η : 𝔽), B η⟫ * C η k ∂σ) =
      ⟪∑ j, sphereMul 5 (EuclideanSpace.single j 1) (b j), c k⟫ := by
  symm
  refine inner_eq_integral_of_aeeq _ _ ?_ (hc k)
  filter_upwards [Lp.coeFn_finsetSum univ fun j =>
    sphereMul 5 (EuclideanSpace.single j 1) (b j),
    mode_product_coordinates hb (fun j => EuclideanSpace.single j 1)] with η hs hm
  rw [hs, Finset.sum_apply, PiLp.inner_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [hm, EuclideanSpace.inner_single_right, RCLike.inner_apply]
  simp only [conj_trivial, one_mul, mul_comm]

end HarmonicMap
