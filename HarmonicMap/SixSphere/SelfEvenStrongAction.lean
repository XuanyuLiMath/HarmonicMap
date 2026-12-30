module

public import HarmonicMap.SixSphere.SelfEvenStrongMean
import HarmonicMap.Sphere.LadderPolar
import HarmonicMap.Sphere.Parseval
import HarmonicMap.Sphere.SphereMul
import Mathlib.Tactic.Ring

/-!
# Action of the skew multiplier on the zonal quadratic

III.3C.4, `main.tex` lines 12707–12763. Move the centered last-coordinate
square past the skew multiplier. The constant part multiplies a pure
quadratic and disappears under projection onto degree four.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem strong_action_row (a : 𝔼) (c : ℝ) {u v : 𝓛}
    (hu : ⇑u =ᵐ[μ] fun ξ => v ξ * (c * (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7))) :
    u = c • (sphereMul 6 a (sphereMul 6 a v) - (1 / 7 : ℝ) • v) := by
  let w := sphereMul 6 a (sphereMul 6 a v)
  refine Lp.ext ?_
  filter_upwards [hu, Lp.coeFn_smul c (w - (1 / 7 : ℝ) • v),
    Lp.coeFn_sub w ((1 / 7 : ℝ) • v), Lp.coeFn_smul (1 / 7 : ℝ) v,
    coeFn_sphereMul 6 a (sphereMul 6 a v), coeFn_sphereMul 6 a v]
    with ξ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃, Pi.sub_apply, h₄, Pi.smul_apply, smul_eq_mul]
  unfold w
  rw [h₅, h₆]
  ring

/-- The skew image of the zonal input has fourth projection given by its radial slope. -/
theorem self_even_strong_action (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (δ : Fin 6 → ℝ)
    (V U : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 0)
    (hU : ∀ r, ⇑(U r) =ᵐ[μ] fun ξ => V r ξ *
      (Real.sqrt 147 / 2 * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7))) :
    let A := selfRESkew e (selfREArray δ) V
    let L := selfRESkew e (selfREArray δ) U
    let M := sphereMul 6 (e (Fin.last 6))
    let P := (sphericalHarmonic 6 4).starProjection
    ∀ r, P (L r) = (Real.sqrt 147 / 2) • P (M (M (A r))) := by
  intro A L M P r
  let c := Real.sqrt 147 / 2
  let D : 𝓛 →L[ℝ] 𝓛 := c • ((M ∘L M) - (1 / 7 : ℝ) • ContinuousLinearMap.id ℝ 𝓛)
  have hd (φ : 𝓛) : D φ = c • (M (M φ) - (1 / 7 : ℝ) • φ) := rfl
  have hc (i : Fin 7) (φ : 𝓛) : sphereMul 6 (e i) (D φ) = D (sphereMul 6 (e i) φ) := by
    simp only [hd, map_smul, map_sub, M, sphereMul_comm (e i) (e (Fin.last 6))]
  have he (i) : U i = D (V i) := strong_action_row (e (Fin.last 6)) c (hU i)
  have hl : L r = D (A r) := by
    simp only [L, A, selfRESkew, he, hc, map_sum, map_smul]
  have hz : P (A r) = 0 := by
    unfold P
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    intro ψ hψ
    exact sphericalHarmonic_orthogonalFamily 6 (by decide : 4 ≠ 2)
      ⟨ψ, hψ⟩ ⟨A r, (self_even_strong_mean e δ hV r).1⟩
  simp only [hl, hd, map_smul, map_sub, hz, smul_zero, sub_zero, c]

end HarmonicMap
