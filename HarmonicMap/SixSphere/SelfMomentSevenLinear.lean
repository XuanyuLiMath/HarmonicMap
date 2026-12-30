module

public import HarmonicMap.SixSphere.SelfMomentSevenRow
public import HarmonicMap.SixSphere.SelfMomentSevenLift
import Mathlib.Tactic.Ring

/-!
# The pairing of the zonal quadratic and the first harmonic

III.3E.4, `main.tex` lines 13309–13339. The cubic in the lift of the
zonal quadratic is orthogonal to every linear profile. The linear
remainder contributes −1/12 times the coordinate mass 1/7.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The degree (2,1) contraction in (M.7) before the parity sum is subtracted. -/
theorem self_moment_seven_linear (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (t d b : Fin 6 → ℝ) (α : Fin 7 → ℝ) (Z V L : Fin 7 → 𝓛) (U : Fin 6 → 𝓛)
    (hZ : ∀ j : Fin 6, ⇑(Z j.castSucc) =ᵐ[μ] fun ξ =>
      21 / 8 * b j * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7))
    (hz : Z (Fin.last 6) = 0)
    (hL : ∀ j, L j ∈ sphericalHarmonic 6 1)
    (hl : ∀ j, ⇑(L j) =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e j⟫)
    (hLL : ∀ i j, ⟪L i, L j⟫ = if i = j then 1 / 7 else 0)
    (hV : ∀ r, V r = α r • L r)
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) :
    let Y := fun i : Fin 6 => -(α i.castSucc) / 84
    selfMomentPair e 8 0 t d Z V =
      8 * (∑ i, Y i) * (∑ i, t i * b i) +
        ∑ i, ((8 - 8) * t i + 0 * d i) * b i * Y i := by
  intro Y
  refine self_moment_seven_row e 8 0 t d b Y Z V ?_ ?_
  · intro i j k
    have ho : ⟪U i, L k.castSucc⟫ = (0 : ℝ) :=
      sphericalHarmonic_orthogonalFamily 6 (by decide : 3 ≠ 1) ⟨_, hU i⟩ ⟨_, hL k.castSucc⟩
    rw [self_moment_seven_lift e i (hZ j) (hl i.castSucc) (hu i), hV, real_inner_smul_right,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, ho, hLL]
    simp only [Fin.castSucc_inj, Y]
    split <;> ring
  · intro i
    rw [hz, map_zero, inner_zero_left]

end HarmonicMap
