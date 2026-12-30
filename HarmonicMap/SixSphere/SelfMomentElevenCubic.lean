module

public import HarmonicMap.SixSphere.SelfMomentElevenProjection
public import HarmonicMap.SixSphere.SelfMomentElevenProfiles
public import HarmonicMap.SixSphere.SelfMomentElevenCubicNorm
import Mathlib.Tactic.Positivity

/-!
# The cubic linear coefficient

III.3E.6, `main.tex` lines 13469–13486. The norm of the
projected cubic is bounded in the actual strong target rows
and contracted moment directions.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- Bound F₃ in (M.11) on any cubic test, with β on the even row. -/
theorem self_moment_eleven_cubic (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (b v : Fin 6 → ℝ) (β : ℝ) (Z W : Fin 7 → 𝓛)
    (hZ : ∀ j : Fin 6, ⇑(Z j.castSucc) =ᵐ[μ] fun ξ =>
      21 / 8 * b j * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7))
    (hz : Z (Fin.last 6) = 0)
    (hW : ∀ j, W j ∈ sphericalHarmonic 6 3) (U : Fin 6 → 𝓛)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (ho : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0) :
    let x := fun i => β * b i
    let t := fun i => 0.6 * x i + 8 * v i
    let d := fun i => -0.5 * x i
    12 * (∑ i, x i ^ 2) + 168 * (∑ i, v i ^ 2) = 1 →
      |β * selfMomentPair e (-10) 9 t d Z W| ≤ 0.367 * Real.sqrt (selfOddMass W) := by
  intro x t d hn
  let p := ∑ i, t i * x i
  let q := fun i => 8 * t i + 9 * d i
  let G := fun r i => (if r = i then -10 * p else 0) + 10 * t r * x i + x r * q i
  let c := 7 * Real.sqrt (32 / 2079) / 16 * Real.sqrt 6
  have hc : 0 ≤ c := by unfold c; positivity
  have h₁ : β * selfMomentPair e (-10) 9 t d Z W =
      c * ∑ r : Fin 6, ∑ i, G r i * ⟪U i, W r.castSucc⟫ :=
    self_moment_eleven_projection e b t d β Z W hZ hz hW U hu
  have h₂ : c * Real.sqrt (∑ r, ∑ i, G r i ^ 2) ≤ 0.367 :=
    self_moment_eleven_cubic_norm x v hn
  rw [h₁, abs_mul, abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (self_moment_eleven_profiles G U W ho) hc).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)

end HarmonicMap
