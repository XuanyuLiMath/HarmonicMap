module

public import HarmonicMap.Defs.SelfRE
public import HarmonicMap.SixSphere.SelfOddStrongZero

/-!
# Removing angular-one profiles from the strong target field

III.3B.3, `main.tex` lines 12261–12293. Each quadratic multiplier of
an angular-one profile pairs to zero with the angular-five test.
This applies to both the scalar and skew parts of the rotation field.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- Subtracting arbitrary angular-one components preserves the angular-five pairing. -/
theorem self_odd_strong_field (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {U : Fin 6 → 𝓛}
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (D b : Fin 7 → Fin 7 → ℝ) (h : ℝ) (V : Fin 7 → 𝓛) (a : Fin 7 → Fin 6 → ℝ)
    (r : Fin 7) {ψ : 𝓛} (hψ : ψ ∈ sphericalHarmonic 6 5)
    (hz : dirStep 6 4 (e (Fin.last 6)) ψ = 0) :
    let R := fun i => V i - ∑ j, a i j • U j
    ⟪selfREField e D b h V r, ψ⟫ = ⟪selfREField e D b h R r, ψ⟫ := by
  intro R
  have hzero (p q : Fin 7) (j : Fin 6) :
      ⟪sphereMul 6 (e p) (sphereMul 6 (e q) (U j)), ψ⟫ = 0 :=
    self_odd_strong_zero e j (hU j) (hu j) hψ hz p q
  have hR (p q i : Fin 7) :
      ⟪sphereMul 6 (e p) (sphereMul 6 (e q) (R i)), ψ⟫ =
        ⟪sphereMul 6 (e p) (sphereMul 6 (e q) (V i)), ψ⟫ := by
    simp only [R, map_sub, map_sum, map_smul, inner_sub_left, sum_inner,
      real_inner_smul_left, hzero, mul_zero, sum_const_zero, sub_zero]
  simp only [selfREField, selfRESkew, inner_sub_left, sum_inner, real_inner_smul_left, hR]

end HarmonicMap
