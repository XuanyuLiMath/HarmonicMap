module

public import HarmonicMap.SixSphere.SelfXYTwoWeighted
public import HarmonicMap.SixSphere.SelfXYTwoField
public import HarmonicMap.SixSphere.SelfHTTraceInputs
public import HarmonicMap.SixSphere.SelfHTTracePair
import Mathlib.Tactic.Positivity

/-!
# Pairing the current with a high scalar test

III.5B.2 of `main.tex`. Only scalar degrees at least four are seen by the
test. The input in degree three is absent, even in the first such pairing.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The signed current uses at most 5/4 of the angular energy on the high test. -/
theorem self_ht_trace_test {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hb₃ : ∀ k : Fin 6, harmonicProj 5 3 (fun η => B η k) = 0)
    (T : 𝓛) (hT : ∀ n < 4, (sphericalHarmonic 5 n).starProjection T = 0) :
    ∃ C : Fin 6 → 𝓛, (∀ k, ⇑(C k) =ᵐ[σ] fun η => -currentOperator B η k) ∧
      ⟪selfModeContract C, T⟫ ^ 2 ≤ 1.25 *
        (∫ η : 𝕋, gradNormSq (homExt B) η ∂σ) * ‖T‖ ^ 2 := by
  obtain ⟨C, hC, h₀, hc⟩ := self_xy_two_field hB 0
  refine ⟨C, fun k => ?_, ?_⟩
  · simpa only [zero_mul, zero_sub] using hC k
  let b := fun (i : ℕ) (k : Fin 6) => harmonicProj 5 (i + 1) fun η => B η k
  let p := fun i => ∑ k, degreeStep 5 (i + 2) k (b i k)
  let q := fun i => ∑ k, degreeStep 5 i k (b i k)
  let A := fun i => selfXYRaise i * ‖p i‖ ^ 2
  let L := fun i => selfXYLower i * ‖q i‖ ^ 2
  let E := fun i => sphericalEigenvalue 5 (i + 1) * ∑ k, ‖b i k‖ ^ 2
  let F := fun n => (if 2 ≤ n then A (n - 2) else 0) + L n
  have ha' (i) : 0 ≤ A i := by unfold A selfXYRaise; positivity
  have hl (i) : 0 ≤ L i := by unfold L selfXYLower; positivity
  have hb (i k) : b i k ∈ sphericalHarmonic 5 (i + 1) := harmonicProj_mem _ _ _
  have he : HasSum E (∫ η : 𝕋, gradNormSq (homExt B) η ∂σ) := self_xy_two_energy hB
  obtain ⟨hs, ht⟩ := self_xy_two_reindex A L E ha' hl he.summable
    (fun i => self_xy_two_mass i (hb i))
  have hn (i) : 0 ≤ F i := by
    refine add_nonneg ?_ (hl _)
    split
    · exact ha' _
    · exact le_rfl
  have hp : p 2 = 0 := by
    have hb₂ (k : Fin 6) : b 2 k = 0 := hb₃ k
    simp only [p, hb₂, map_zero, Finset.sum_const_zero]
  have hq (i : ℕ) (hi : 4 ≤ i) :
      ‖(sphericalHarmonic 5 i).starProjection (selfModeContract C)‖ ^ 2 ≤ 1.25 * F i := by
    have h := self_xy_two_project hB 0 C h₀ hc i
    dsimp only at h
    rw [h]
    exact self_ht_trace_inputs p q hp i hi
  rw [← he.tsum_eq]
  exact (self_ht_trace_pair _ T hT hs hn hq).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (sq_nonneg _))

end HarmonicMap
