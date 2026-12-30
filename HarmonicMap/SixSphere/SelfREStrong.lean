module

public import HarmonicMap.SixSphere.SelfRECenter
public import HarmonicMap.SixSphere.SelfRERow

/-!
# The two strong angular components of the projected cubic

III.3A.3, `main.tex` lines 12008–12057. The first component is
linear in the strong coordinates with the centered height square.
The second has the centered coefficients of the angular cubic.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- **(RE3)** in a strong target row, including the remaining cubic term. -/
theorem self_re_strong {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {a δ : Fin 6 → ℝ} {s : ℝ} (hδ : ∑ i, δ i = 0)
    (hα : ∀ j : Fin 6, α j.castSucc = Real.sqrt s * a j) (i : Fin 6) :
    let S := ∑ j, a j
    let T := ∑ j, a j * δ j
    let Q := fun j => -18 * a i * δ j - 16 * ((δ i - δ j) * a j - (S * δ i - T) / 6)
    let b := (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - T)
    let V := fun j => harmonicProj 6 1 (fun ξ => ⟪u ξ, f j⟫)
    let P := (sphericalHarmonic 6 3).starProjection
      (selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) 16 V i.castSucc)
    ⇑P =ᵐ[μ] fun ξ =>
      Real.sqrt s * b * ⟪(ξ : 𝔼), e i.castSucc⟫ * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9) +
      Real.sqrt s * ⟪(ξ : 𝔼), e i.castSucc⟫ *
        (∑ j : Fin 6, (Q j - Q i / 4) * ⟪(ξ : 𝔼), e j.castSucc⟫ ^ 2) := by
  intro S T Q b V P
  refine (self_re_row hu hA (selfREWeight δ) (selfREArray δ) i.castSucc).1.trans ?_
  refine Filter.Eventually.of_forall fun ξ => ?_
  have hy : ∑ j, ⟪(ξ : 𝔼), e j⟫ ^ 2 = 1 := by
    rw [e.sum_sq_inner_left, mem_sphere_zero_iff_norm.mp ξ.property, one_pow]
  have h := self_re_center_row a δ hδ hα i (fun j => ⟪(ξ : 𝔼), e j⟫ ^ 2) hy
  dsimp only at h ⊢
  rw [h]
  ring!

end HarmonicMap
