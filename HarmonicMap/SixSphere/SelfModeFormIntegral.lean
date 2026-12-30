module

public import HarmonicMap.Defs.SelfMode
import HarmonicMap.SixSphere.SelfModeProduct

/-!
# Integral form of the angular interaction

III.2C.3, `main.tex` lines 11339–11355. The three scalar pairings
of angular arrays represent the tests of `T₁`, `I₁` and `I₂` against
the three vector coefficients.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

variable {B C : 𝔽 → 𝔽} {b c : Fin 6 → 𝓛}

/-- The contraction of the first field paired with the axial component of the second. -/
theorem self_mode_axis_pair (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => B η k)
    (hc : ∀ k, ⇑(c k) =ᵐ[σ] fun η => C η k) (d : 𝔽) :
    ⟪selfModeContract b, selfModeAxis d c⟫ =
      ∫ η : 𝕋, ⟪(η : 𝔽), B η⟫ * ⟪C η, d⟫ ∂σ := by
  refine inner_eq_integral_of_aeeq _ _ ?_ ?_
  · let f := fun k => sphereMul 5 (EuclideanSpace.single k 1) (b k)
    have he (k : Fin 6) : ⇑(f k) =ᵐ[σ] fun η => B η k * (η : 𝔽) k := by
      filter_upwards [coeFn_sphereMul 5 (EuclideanSpace.single k 1) (b k),
        hb k] with η hm hk
      simp only [f, hm, hk, EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_comm]
    filter_upwards [Lp.coeFn_fun_finsetSum univ f, ae_all_iff.mpr he] with η hs hη
    change (∑ k, f k) η = _
    rw [hs]
    simp only [hη, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  · let g := fun k => d k • c k
    have he (k : Fin 6) : ⇑(g k) =ᵐ[σ] fun η => d k * C η k := by
      filter_upwards [Lp.coeFn_smul (d k) (c k), hc k] with η hm hk
      simp only [g, hm, Pi.smul_apply, smul_eq_mul, hk]
    filter_upwards [Lp.coeFn_fun_finsetSum univ g, ae_all_iff.mpr he] with η hs hη
    change (∑ k, g k) η = _
    rw [hs]
    simp only [hη, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

/-- The interaction on arrays equals the three tested moments defining the adjacent operator. -/
theorem self_mode_form_integral (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => B η k)
    (hc : ∀ k, ⇑(c k) =ᵐ[σ] fun η => C η k) (w d e : 𝔽) :
    selfModeInteraction w d e b c =
      (∫ η : 𝕋, ⟪(η : 𝔽), w⟫ * ⟪B η, C η⟫ ∂σ) +
      (∫ η : 𝕋, ⟪(η : 𝔽), B η⟫ * ⟪C η, d⟫ ∂σ) +
      ∫ η : 𝕋, ⟪(η : 𝔽), C η⟫ * ⟪B η, e⟫ ∂σ := by
  rw [selfModeInteraction, selfModeProduct, self_mode_product hb hc w,
    self_mode_axis_pair hb hc d, self_mode_axis_pair hc hb e]

end HarmonicMap
