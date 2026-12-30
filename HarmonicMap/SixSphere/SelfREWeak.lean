module

public import HarmonicMap.SixSphere.SelfRERow
public import HarmonicMap.SixSphere.SelfREWeight

/-!
# The weak component of the cubic

III.3A.3, `main.tex` lines 12013–12033. The skew part vanishes in the
last target row. Apply the diagonal projection formulas to the resulting
trace-free multiplier and separate its axial and transverse coefficients.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem re_weight_norm {δ : Fin 6 → ℝ} {v : ℝ}
    (hδ : ∑ i, δ i = 0) (hv : ∑ i, δ i ^ 2 = 7 * v) :
    ∑ i, selfREWeight δ i ^ 2 = 6 / 7 * 11.5 ^ 2 + 7 * 18 ^ 2 * v := by
  rw [Fin.sum_univ_castSucc]
  have h (i : Fin 6) : selfREWeight δ i.castSucc ^ 2 =
      (11.5 / 7) ^ 2 + 2 * (11.5 / 7) * 18 * δ i + 18 ^ 2 * δ i ^ 2 := by
    simp only [selfREWeight, Fin.lastCases_castSucc]
    ring
  simp only [h, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, hδ, hv]
  simp only [selfREWeight, Fin.lastCases_last]
  push_cast
  ring

/-- **(RE3)** for the last target component. The coefficient α may vanish. -/
theorem self_re_weak {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {δ : Fin 6 → ℝ} {v : ℝ} (hδ : ∑ i, δ i = 0) (hv : ∑ i, δ i ^ 2 = 7 * v) :
    let V := fun i => harmonicProj 6 1 (fun ξ => ⟪u ξ, f i⟫)
    let i := Fin.last 6
    let P := (sphericalHarmonic 6 3).starProjection
      (selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) 16 V i)
    let z := fun ξ : 𝔼 => ⟪ξ, e i⟫
    let Z := fun ξ : 𝔼 => ∑ j : Fin 6, δ j * ⟪ξ, e j.castSucc⟫ ^ 2
    (⇑P =ᵐ[μ] fun ξ => α i * (11.5 * z ξ * (z ξ ^ 2 - 1 / 3) - 18 * z ξ * Z ξ)) ∧
    ‖P‖ ^ 2 = α i ^ 2 * (4 * 11.5 ^ 2 / 693 + 72 * v / 11) := by
  intro V i P z Z
  obtain ⟨hw, -, hΞ⟩ := self_re_weight e hδ
  let w := selfREWeight δ
  have hb : ∀ j, selfREArray δ j i = 0 := by
    intro j
    induction j using Fin.lastCases <;>
      simp only [selfREArray, i, Fin.lastCases_last, Fin.lastCases_castSucc]
  have hi : w i = 11.5 * (1 - 1 / 7) := by
    simp only [w, i, selfREWeight, Fin.lastCases_last]
  have hw₀ : ∑ j, w j = 0 := hw
  have hq : ∑ j, w j ^ 2 = 6 / 7 * 11.5 ^ 2 + 7 * 18 ^ 2 * v :=
    re_weight_norm hδ hv
  have h := self_re_row hu hA w (selfREArray δ) i
  dsimp only at h
  simp only [hb, zero_mul, mul_zero, sub_zero, mul_pow, mul_assoc, ← mul_sum,
    hw₀, hi, hq] at h
  constructor
  · refine h.1.trans (Filter.Eventually.of_forall fun ξ => ?_)
    have hx : 11.5 * (z ξ ^ 2 - 1 / 7) - 18 * Z ξ =
        ∑ j, w j * ⟪(ξ : 𝔼), e j⟫ ^ 2 := hΞ ξ
    dsimp only
    rw [← hx]
    unfold z
    ring
  · exact h.2.trans (by ring)

end HarmonicMap
