module

public import HarmonicMap.SixSphere.SelfHRRow
public import HarmonicMap.SixSphere.SelfHBTopFive
import HarmonicMap.Analysis.BandOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The first and fifth angular modes in round degree five

III.3B.3 and III.5B.2 of `main.tex`. The factor 30 on the top mode comes from
the projection onto the kernel of the lowering operator in (RE12).
The remaining odd angular terms use only the factor 18.8.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Compare the two projected columns with the original fifth-degree charge. -/
theorem self_hr_five (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} {p : ℕ → 𝓛} {v : 𝓛} {U : ℝ → 𝓗}
    (hr : ∑ i ∈ Finset.range (5 + 1), p i = v)
    (hs : ∀ i, T (p i) = ((-1 : ℝ) ^ (5 + i)) • p i)
    (hz : ∀ i, 5 < i → p i = 0) (ho : ∀ i k, i ≠ k → ⟪p i, p k⟫ = 0)
    (hp : p 5 ∈ sphericalHarmonic 6 5)
    (hu : selfCylProfile e (p 5) (fun z => (sphericalHarmonic 5 5).starProjection (U z))) :
    let J := sphericalHarmonic 6 5 ⊓ LinearMap.ker (dirStep 6 4 (e (Fin.last 6))).toLinearMap
    let X := (2 : ℝ)⁻¹ • (v + T v)
    let N := ‖J.starProjection X‖ ^ 2
    18.8 * ‖p 1‖ ^ 2 + 30 * (∑ i ∈ Finset.range (5 + 1), ‖p (2 * i + 5)‖ ^ 2) ≤
      18.8 * (‖X‖ ^ 2 - N) + 30 * N := by
  intro J X N
  have hm : p 5 ∈ J := ⟨hp, self_hb_top_five e hp hu
    (fun _ _ => Submodule.starProjection_apply_mem _ _)⟩
  have h (i : ℕ) : i ∈ Finset.range (5 + 1) → i ≠ 0 → ‖p (2 * i + 5)‖ ^ 2 = 0 := by
    intro _ hi
    simp [hz _ (by omega : 5 < 2 * i + 5)]
  have h₅ : (∑ i ∈ Finset.range (5 + 1), ‖p (2 * i + 5)‖ ^ 2) = ‖p 5‖ ^ 2 :=
    Finset.sum_eq_single_of_mem 0 (by decide) h
  have hX : ⟪p 5, X⟫ = ‖p 5‖ ^ 2 := by
    have hv : ⟪p 5, v⟫ = ‖p 5‖ ^ 2 := by
      rw [← hr, inner_sum, Finset.sum_eq_single_of_mem 5 (by decide), real_inner_self_eq_norm_sq]
      exact fun k _ hki => ho 5 k hki.symm
    have hT := T.inner_map_map (p 5) v
    rw [hs 5, show (-1 : ℝ) ^ (5 + 5 : ℕ) = 1 by norm_num, one_smul] at hT
    unfold X
    rw [real_inner_smul_right, inner_add_right, hT, hv]
    linarith
  have hn := sq_nonneg ‖p 5 - J.starProjection X‖
  rw [norm_sub_sq_real, inner_starProjection_of_mem hm, hX] at hn
  have hb := self_hr_row (T := T) (p := p) (j := 5) ⟨2, rfl⟩ hr hs hz ho
  rw [h₅] at hb ⊢
  unfold N
  change ‖p 1‖ ^ 2 + ‖p 5‖ ^ 2 ≤ ‖X‖ ^ 2 at hb
  linarith only [hn, hb]

end HarmonicMap
