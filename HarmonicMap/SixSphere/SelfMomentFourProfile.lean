module

public import HarmonicMap.SixSphere.SelfOddReflection

/-!
# Reflection of the angular-one cubic profiles

III.3E.3, `main.tex` lines 13223–13259. In (M.4) each strong
coordinate is unchanged by the last reflection, and the last
coordinate enters the cubic profile only through its square.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The last reflection fixes every angular-one profile in the strong cubic shift. -/
theorem self_moment_four_profile (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {U : Fin 6 → 𝓛} (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) :
    ∀ i, T (U i) = U i := by
  obtain ⟨R, -, he, ha⟩ := self_odd_reflection e hT h₀ hm
  intro i
  let g := fun ξ : 𝔼 => Real.sqrt (6237 / 16) * ⟪ξ, e i.castSucc⟫ *
    (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 9)
  refine Lp.ext ((ha 3 (U i) (hU i) g (hu i)).trans ?_)
  filter_upwards [hu i] with ξ hξ
  simp only [g, he, ite_eq_right (Fin.castSucc_ne_last i).symm, ite_true, one_mul,
    neg_one_mul, neg_sq, hξ]

end HarmonicMap
