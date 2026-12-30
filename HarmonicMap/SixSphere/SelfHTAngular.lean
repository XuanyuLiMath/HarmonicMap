module

public import HarmonicMap.SixSphere.SelfHTScaled
import HarmonicMap.SixSphere.SelfMultiplierNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The strong multiplier on the angular field

III.5B.1 of `main.tex`. Sum the six component inequalities. Leave the
three lower pairings in vector form.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Coordinate expansion of a quadratic test against angular vector fields. -/
theorem self_ht_theta_pair (T : 𝕄) {B C : 𝕋 → 𝔽} {b c : Fin 6 → 𝓛}
    (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => B η k) (hc : ∀ k, ⇑(c k) =ᵐ[σ] fun η => C η k) :
    (∫ η : 𝕋, selfAKTheta T η * ⟪B η, C η⟫ ∂σ) =
      ∑ k, ∫ η : 𝕋, selfAKTheta T η * b k η * c k η ∂σ := by
  have hi (k : Fin 6) : Integrable (fun η : 𝕋 => selfAKTheta T η * b k η * c k η) σ := by
    have h := ((self_multiplier_memLp T (b k)).integrable_mul (Lp.memLp (c k))).const_mul
      (Real.sqrt 24)
    simpa only [selfAKTheta, Pi.mul_apply, mul_assoc] using h
  rw [← integral_finsetSum _ fun k _ => hi k]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr hb, ae_all_iff.mpr hc] with η h₁ h₂
  rw [PiLp.inner_apply (B η) (C η), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [h₁, h₂, RCLike.inner_apply, conj_trivial]
  ring

/-- The full angular multiplier in (AX5) at one latitude, before multiplication by r. -/
theorem self_ht_angular (v : 𝕄) (hv : vᵀ = v) (hv₀ : v.trace = 0)
    {p : ℝ} (hk : 54 * ‖v‖ ≤ 7.114 * p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {B : 𝔽 → 𝔽} {b : Fin 6 → 𝓛} (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => B η k) :
    let k := 54 * ‖v‖
    let T := (54 : ℝ) • v
    let Q := fun (U V : 𝕋 → 𝔽) => ∫ η, selfAKTheta T η * ⟪U η, V η⟫ ∂σ
    let X := fun i a => harmonicProj 5 i (fun η : 𝕋 => B η a)
    let Y := fun i => degreePart 5 i B
    let R := fun a => b a - X 0 a - X 1 a - X 2 a - X 3 a
    let M := fun i => ∑ a, ‖X i a‖ ^ 2
    Q (Y 1) (Y 1) + 2 * Q (Y 1) (Y 3) + 2 * Q (Y 0) (Y 2) ≤
      (∫ η : 𝕋, selfAKTheta T η * ‖B η‖ ^ 2 ∂σ) + 11.5 * p * M 2 + 12.75 * p * M 3 +
      100 * M 4 + 160 * M 5 + Real.sqrt 20 * k * ∑ a, ‖R a‖ ^ 2 := by
  intro k T Q X Y R M
  have hX (i a) : ⇑(X i a) =ᵐ[σ] fun η => Y i η a := Filter.EventuallyEq.rfl
  have hj (i j) : Q (Y i) (Y j) =
      ∑ a, ∫ η : 𝕋, selfAKTheta T η * X i a η * X j a η ∂σ :=
    self_ht_theta_pair T (B := Y i) (C := Y j) (hX i) (hX j)
  have hy := self_ht_theta_pair T (B := fun η => B η) (C := fun η => B η) hb hb
  simp only [real_inner_self_eq_norm_sq] at hy
  have h := sum_le_sum (s := univ) fun a _ => self_ht_scaled v hv hv₀ hk hp hp' (b a)
  have he (i a) : (sphericalHarmonic 5 i).starProjection (b a) = X i a :=
    (harmonicProj_of_ae_eq (hb a).symm).symm
  simp only [he, sum_add_distrib, ← mul_sum] at h
  rw [hj, hj, hj, hy]
  exact h

end HarmonicMap
