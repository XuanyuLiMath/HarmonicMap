module

public import HarmonicMap.Sphere.Measure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import HarmonicMap.Sphere.Isometry
import HarmonicMap.Sphere.PowerFormMoments
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Even moments of height on the six-sphere

III.1.24, `main.tex` lines 9895–9909. Integration by parts for a single
coordinate gives the same moments as the density `15 / 16 * (1 - t²)²`.
-/

open MeasureTheory Metric Submodule
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem height_coord_step (n : ℕ) :
    (2 * (n : ℝ) + 7) * (∫ ξ, ((ξ : 𝔼) 0 ^ 2) ^ (n + 1) ∂μ) =
      (2 * (n : ℝ) + 1) * (∫ ξ, ((ξ : 𝔼) 0 ^ 2) ^ n ∂μ) := by
  let p : Fin 7 → ℝ := fun i => if i = 0 then 1 else 0
  have h₁ (ξ : 𝔼) : powerForm p 1 ξ = ξ 0 ^ 2 := by
    simp [powerForm, p, ite_mul]
  have h₂ (ξ : 𝔼) : powerForm p (1 + 1) ξ = ξ 0 ^ 2 := by
    simp [powerForm, p, ite_pow, ite_mul]
  have hi (m : ℕ) : Integrable (fun ξ : 𝕊 => ((ξ : 𝔼) 0 ^ 2) ^ m) μ := by
    simp_rw [← h₁]
    exact integrable_sphere_of_continuous 6 _ ((continuous_powerForm_sphere p 1).pow m)
  have he (z : ℝ) :
      1 * z ^ n - 7 * z * z ^ n + 2 * (z - z * z) * ((n : ℝ) * z ^ (n - 1)) =
        (2 * (n : ℝ) + 1) * z ^ n - (2 * (n : ℝ) + 7) * z ^ (n + 1) := by
    cases n with
    | zero => norm_num
    | succ m =>
      rw [Nat.succ_sub_one, pow_succ z (m + 1), pow_succ z m]
      push_cast
      ring
  have h := (zeroMean_powerForm_pow p 1 n).2
  have ht : ∑ i, p i ^ 1 = 1 := by simp [p]
  simp only [ht, h₁, h₂, he] at h
  rw [integral_sub ((hi n).const_mul _) ((hi (n + 1)).const_mul _),
    integral_const_mul, integral_const_mul] at h
  exact (sub_eq_zero.mp h).symm

private theorem height_coord_moment (n : ℕ) :
    (∫ ξ, ((ξ : 𝔼) 0 ^ 2) ^ n ∂μ) =
      15 / ((2 * (n : ℝ) + 1) * (2 * n + 3) * (2 * n + 5)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    apply mul_left_cancel₀ (by positivity : 2 * (n : ℝ) + 7 ≠ 0)
    rw [height_coord_step, ih]
    push_cast
    rw [show 2 * ((n : ℝ) + 1) + 1 = 2 * n + 3 by ring,
      show 2 * ((n : ℝ) + 1) + 3 = 2 * n + 5 by ring,
      show 2 * ((n : ℝ) + 1) + 5 = 2 * n + 7 by ring]
    field_simp

private theorem height_interval_moment (n : ℕ) :
    15 / 16 * (∫ t in (-1 : ℝ)..1, (t ^ 2) ^ n * (1 - t ^ 2) ^ 2) =
      15 / ((2 * (n : ℝ) + 1) * (2 * n + 3) * (2 * n + 5)) := by
  have hi (m : ℕ) : IntervalIntegrable (fun t : ℝ => (t ^ 2) ^ m) volume (-1) 1 :=
    ((continuous_id.pow 2).pow m).intervalIntegrable _ _
  have he (t : ℝ) : (t ^ 2) ^ n * (1 - t ^ 2) ^ 2 =
      (t ^ 2) ^ n - 2 * (t ^ 2) ^ (n + 1) + (t ^ 2) ^ (n + 2) := by
    rw [pow_succ _ (n + 1), pow_succ _ n]
    ring
  have hj (m : ℕ) : (∫ t in (-1 : ℝ)..1, (t ^ 2) ^ m) = 2 / (2 * (m : ℝ) + 1) := by
    simp_rw [← pow_mul]
    rw [integral_pow, pow_succ (-1 : ℝ), pow_mul]
    norm_num
  simp_rw [he]
  have hs : IntervalIntegrable (fun t : ℝ => (t ^ 2) ^ n - 2 * (t ^ 2) ^ (n + 1))
      volume (-1) 1 := (hi n).sub ((hi (n + 1)).const_mul 2)
  rw [intervalIntegral.integral_add hs (hi (n + 2)),
    intervalIntegral.integral_sub (hi n) ((hi (n + 1)).const_mul 2),
    intervalIntegral.integral_const_mul, hj, hj, hj]
  push_cast
  rw [show 2 * ((n : ℝ) + 1) + 1 = 2 * n + 3 by ring,
    show 2 * ((n : ℝ) + 2) + 1 = 2 * n + 5 by ring]
  field_simp
  ring

/-- Even height moments on the unit six-sphere agree with the weighted interval moments
in any unit direction. -/
theorem self_height_moments (a : 𝔼) (ha : ‖a‖ = 1) (n : ℕ) :
    (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2) ^ n ∂μ) =
      15 / 16 * ∫ t in (-1 : ℝ)..1, (t ^ 2) ^ n * (1 - t ^ 2) ^ 2 := by
  let e : 𝔼 := EuclideanSpace.single 0 1
  let R := (ℝ ∙ (a - e))ᗮ.reflection
  have hR : R a = e := reflection_sub (by simp [ha, e])
  have hc (ξ : 𝔼) : (R ξ) 0 = ⟪ξ, a⟫ := by
    rw [← R.inner_map_map ξ a, hR]
    simp [e, EuclideanSpace.inner_single_right]
  rw [height_interval_moment, ← height_coord_moment,
    ← sphere_integral_comp_isometry (d := 6) R (fun ξ => (ξ 0 ^ 2) ^ n)]
  simp_rw [hc]

end HarmonicMap
