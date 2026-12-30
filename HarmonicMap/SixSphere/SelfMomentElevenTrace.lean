module

public import HarmonicMap.Defs.SelfMomentPair
import HarmonicMap.Sphere.SphereMul
import Mathlib.Tactic.Ring

/-!
# The trace center and a neighboring even test

III.3E.6, `main.tex` lines 13487–13560. By symmetry of the
coordinate products on the normalized cubic profiles, both
pairings can be written using the same matrix and its trace.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- The symmetric matrix of fourth and second degree products. -/
theorem self_moment_eleven_symmetric (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {U : Fin 6 → 𝓛}
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) (i j : Fin 6) :
    sphereMul 6 (e i.castSucc) (U j) = sphereMul 6 (e j.castSucc) (U i) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_sphereMul 6 (e i.castSucc) (U j),
    coeFn_sphereMul 6 (e j.castSucc) (U i), hu i, hu j] with ξ hi hj h₁ h₂
  rw [hi, hj, h₁, h₂]
  ring

private theorem moment_eleven_trace_sum (g a c : ℝ) (t d : Fin 6 → ℝ)
    (X Y : Fin 6 → Fin 6 → ℝ) :
    (∑ i, ((g * ∑ j, t j * (c * X j i - c * Y i j)) +
      (8 * t i + a * d i) * (∑ r, c * Y r i))) =
    c * ∑ r, (g * t r * (∑ i, X r i) +
      ∑ i, ((8 - g) * t i + a * d i) * Y r i) := by
  simp only [sum_add_distrib, mul_add, mul_sub, sum_sub_distrib, mul_sum]
  rw [sum_comm (f := fun i j => g * (t j * (c * X j i))),
    sum_comm (f := fun i r => (8 * t i + a * d i) * (c * Y r i))]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Transpose both the skew and scalar multipliers onto the trace center. -/
theorem self_moment_eleven_trace (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (g a c : ℝ) (t d : Fin 6 → ℝ) (N : Fin 7 → 𝓛) (U : Fin 6 → 𝓛)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) :
    let D := fun i j : Fin 6 => sphereMul 6 (e i.castSucc) (U j)
    let A := ∑ i, D i i
    let q := fun i => (8 - g) * t i + a * d i
    let C : Fin 7 → 𝓛 := Fin.lastCases 0 fun i => c • U i
    selfMomentPair e g a t d N C = c * ∑ r : Fin 6,
      ⟪N r.castSucc, (g * t r) • A + ∑ i, q i • D i r⟫ := by
  intro D A q C
  let X := fun r i : Fin 6 => ⟪N r.castSucc, D i i⟫
  let Y := fun r i : Fin 6 => ⟪N r.castSucc, D i r⟫
  have h (i j : Fin 6) :
      ⟪sphereMul 6 (e i.castSucc) (N i.castSucc), U j⟫ = Y i j := by
    rw [sphereMul_symm, self_moment_eleven_symmetric e hu i j]
  simp only [selfMomentPair, Fin.sum_univ_castSucc (n := 6), C,
    Fin.lastCases_castSucc, Fin.lastCases_last, inner_zero_right, add_zero, real_inner_smul_right,
    inner_add_right, A, inner_sum]
  refine Eq.trans ?_ (moment_eleven_trace_sum g a c t d X Y)
  refine sum_congr rfl fun i _ => ?_
  congr 1
  · exact congrArg (g * ·) (sum_congr rfl fun j _ => by rw [h, sphereMul_symm])
  · exact congrArg ((8 * t i + a * d i) * ·) (sum_congr rfl fun j _ => by rw [sphereMul_symm])

end HarmonicMap
