module

public import HarmonicMap.SixSphere.SelfMomentSevenRow
public import HarmonicMap.SixSphere.SelfMomentSevenLift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The pairing of the zonal quadratic and the cubic center

III.3E.4, `main.tex` lines 13309–13339. The linear remainder of the
lift is orthogonal to both cubic summands. Its cubic profile pairs
only with the angular-one part of the center in (M.4).
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The degree (2,3) contraction in (M.7) before the parity sum is subtracted. -/
theorem self_moment_seven_cubic (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (t d b B : Fin 6 → ℝ) (o D : ℝ) (Z V L : Fin 7 → 𝓛) (U F : Fin 6 → 𝓛)
    (hZ : ∀ j : Fin 6, ⇑(Z j.castSucc) =ᵐ[μ] fun ξ =>
      21 / 8 * b j * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7))
    (hz : Z (Fin.last 6) = 0)
    (hL : ∀ j, L j ∈ sphericalHarmonic 6 1)
    (hl : ∀ j, ⇑(L j) =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e j⟫)
    (hV : ∀ j : Fin 6, V j.castSucc = ((o + B j) / Real.sqrt 6) • U j + D⁻¹ • F j)
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (hUU : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (hF : ∀ i, F i ∈ sphericalHarmonic 6 3) (hUF : ∀ i j, ⟪U j, F i⟫ = 0) :
    let c := 7 * Real.sqrt (32 / 2079) / 16
    let Y := fun i => c * (o + B i)
    selfMomentPair e (-10) 9 t d Z V =
      -10 * (∑ i, Y i) * (∑ i, t i * b i) +
        ∑ i, ((8 - -10) * t i + 9 * d i) * b i * Y i := by
  intro c Y
  refine self_moment_seven_row e (-10) 9 t d b Y Z V ?_ ?_
  · intro i j k
    have hv : V k.castSucc ∈ sphericalHarmonic 6 3 := by
      rw [hV]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hU k)) (Submodule.smul_mem _ _ (hF k))
    have ho : ⟪L i.castSucc, V k.castSucc⟫ = (0 : ℝ) :=
      sphericalHarmonic_orthogonalFamily 6 (by decide : 1 ≠ 3) ⟨_, hL i.castSucc⟩ ⟨_, hv⟩
    rw [self_moment_seven_lift e i (hZ j) (hl i.castSucc) (hu i), inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, ho, mul_zero, sub_zero, hV k,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, hUF, mul_zero, add_zero, hUU]
    split
    · rw [mul_one, mul_assoc _ (Real.sqrt 6), mul_div_cancel₀ _ (by positivity)]
      unfold Y c
      ring
    · rw [mul_zero, mul_zero]
  · intro i
    rw [hz, map_zero, inner_zero_left]

end HarmonicMap
