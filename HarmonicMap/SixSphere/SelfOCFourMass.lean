module

public import HarmonicMap.SixSphere.SelfOCFiveLinear
public import HarmonicMap.SixSphere.SelfAKPair
import HarmonicMap.Sphere.Moments
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Angular norms of the first harmonic

III.5E.1 of `main.tex`. A linear coordinate on the five-sphere has
second moment equal to one sixth of its squared coefficient norm.
-/

open Finset Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Total angular mass of a linear matrix, before its trace splitting. -/
theorem self_oc_four_mass (M : 𝕄) {V : Fin 6 → 𝓛}
    (hv : ∀ i, ⇑(V i) =ᵐ[σ] fun η => Matrix.toEuclideanLin M (η : 𝔽) i) :
    ‖M‖ ^ 2 / 6 = ∑ i, ‖V i‖ ^ 2 := by
  rw [self_ak_frobenius, sum_div]
  refine sum_congr rfl fun i _ => ?_
  let v : 𝔽 := WithLp.toLp 2 (M i)
  have he : ⇑(V i) =ᵐ[σ] fun η => ⟪(η : 𝔽), v⟫ := by
    filter_upwards [hv i] with η hη
    simp only [hη, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ he he,
    sphere_inner_moment, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq,
    show ((5 : ℕ) : ℝ) + 1 = 6 by norm_num]

/-- Radial shift on the first angular coefficient of (OC4). -/
theorem self_oc_four_shift (M D : 𝕄) {B X : Fin 6 → 𝓛}
    (hB : ∀ i, ⇑(B i) =ᵐ[σ] fun η => Matrix.toEuclideanLin M (η : 𝔽) i)
    (hX : ∀ i, ⇑(X i) =ᵐ[σ] fun η => Matrix.toEuclideanLin D (η : 𝔽) i)
    {t : ℝ} (ht : t ≠ 0) :
    let s := 1 - t ^ 2
    let K := X - (1 / t) • B + t • B
    (∑ k, ‖K k‖ ^ 2) = ‖D - (s / t) • M‖ ^ 2 / 6 := by
  intro s K
  have hk : K = X - (s / t) • B := by
    have he : s / t = 1 / t - t := by unfold s; field_simp
    unfold K
    rw [he, sub_smul]
    abel
  rw [hk]
  symm
  apply self_oc_four_mass
  intro i
  simp only [Pi.sub_apply, Pi.smul_apply]
  filter_upwards [Lp.coeFn_sub (X i) ((s / t) • B i), Lp.coeFn_smul (s / t) (B i),
    hB i, hX i] with η hd hs hm hx
  rw [hd, Pi.sub_apply, hs, Pi.smul_apply, hm, hx, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply]
  rfl

end HarmonicMap
