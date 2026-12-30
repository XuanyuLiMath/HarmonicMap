module

public import HarmonicMap.SixSphere.SelfWHOff
public import HarmonicMap.SixSphere.SelfZonalBasic
import HarmonicMap.SixSphere.ExteriorTail
import HarmonicMap.Analysis.BandOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Removing the zonal component before the angular estimate

III.4A.4, `main.tex` lines 13863–13886. The centered projections
still satisfy the two-neighbour identity. Their constant mode vanishes,
as does the second lowering step of the centered quadratic.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem wh_const_zero {P x : 𝓛} (h₀ : sphericalHarmonic 6 0 = Submodule.span ℝ {P})
    (hn : ‖P‖ ^ 2 = 1) (hx : x ∈ sphericalHarmonic 6 0) (he : ⟪P, x⟫ = 0) : x = 0 := by
  rw [h₀] at hx
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hn, mul_one] at he
  rw [he, zero_smul]

private theorem wh_center_mass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Submodule ℝ E} [H.HasOrthogonalProjection] {P : E} (hn : ‖P‖ ^ 2 = 1)
    (hp : P ∈ H) (x : E) :
    let y := H.starProjection x - ⟪P, x⟫ • P
    ⟪P, y⟫ = 0 ∧ ‖y‖ ^ 2 = ‖H.starProjection x‖ ^ 2 - ⟪P, x⟫ ^ 2 := by
  intro y
  unfold y
  constructor
  · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
      inner_starProjection_of_mem hp, mul_one, sub_self]
  · rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm P,
      inner_starProjection_of_mem hp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hn]
    ring

private theorem wh_center_step {a : 𝔼} {P : ℕ → 𝓛}
    (hp : ∀ j, P j ∈ sphericalHarmonic 6 j)
    (hu : ∀ j, dirStep 6 (j + 1) a (P j) = selfZonalC j • P (j + 1))
    (hd : ∀ j, dirStep 6 j a (P (j + 1)) = selfZonalC j • P j)
    (x : 𝓛) (j : ℕ) :
    let T := fun j (y : 𝓛) => (sphericalHarmonic 6 j).starProjection y - ⟪P j, y⟫ • P j
    let z := sphereMul 6 a x
    T (j + 1) z = dirStep 6 (j + 1) a (T j x) + dirStep 6 (j + 1) a (T (j + 2) x) := by
  intro T z
  have hc : ⟪P (j + 1), z⟫ =
      selfZonalC (j + 1) * ⟪P (j + 2), x⟫ + selfZonalC j * ⟪P j, x⟫ := by
    unfold z
    rw [← sphereMul_symm, (sphereMul_eq_dirStep_add (l := j) a (hp (j + 1))).1,
      hu (j + 1), hd j, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  unfold T
  simp only [hc, map_sub, map_smul, hu j, hd (j + 1)]
  have hstep : (sphericalHarmonic 6 (j + 1)).starProjection z =
      dirStep 6 (j + 1) a ((sphericalHarmonic 6 j).starProjection x) +
      dirStep 6 (j + 1) a ((sphericalHarmonic 6 (j + 2)).starProjection x) :=
    dirStep_eq_neighbours j a x
  rw [hstep]
  module

private theorem wh_down_zero {a : 𝔼} {P : ℕ → 𝓛}
    (hn : ∀ j, ‖P j‖ ^ 2 = 1) (h₀ : sphericalHarmonic 6 0 = Submodule.span ℝ {P 0})
    (hp : ∀ j, P j ∈ sphericalHarmonic 6 j)
    (hu : ∀ j, dirStep 6 (j + 1) a (P j) = selfZonalC j • P (j + 1))
    {y : 𝓛} (hy : y ∈ sphericalHarmonic 6 2) (he : ⟪P 2, y⟫ = 0) :
    dirStep 6 0 a (dirStep 6 1 a y) = 0 := by
  apply wh_const_zero h₀ (hn 0) (dirStep_mem _ _ _)
  rw [real_inner_comm, inner_dirStep_left _ _ _ (hp 0),
    (sphereMul_zero_dirStep a a (hp 0) (hp 0)).1, hu 0, real_inner_smul_right,
    inner_dirStep_left _ _ _ (hp 1), ← sphereMul_symm, real_inner_comm,
    ← inner_dirStep_left _ _ _ hy, hu 1, real_inner_smul_left, he, mul_zero, mul_zero]

private theorem wh_two_steps {a : 𝔼} (ha : ‖a‖ = 1)
    (T : ℕ → 𝓛 → 𝓛) (R : ℕ → 𝓛 → ℝ) (x z : 𝓛)
    (hm : ∀ j y, T j y ∈ sphericalHarmonic 6 j)
    (hr : ∀ j y, R j y = ‖T j y‖ ^ 2)
    (h0 : T 0 x = 0) (hz : dirStep 6 0 a (dirStep 6 1 a (T 2 x)) = 0)
    (ht : ∀ j, T (j + 1) z =
      dirStep 6 (j + 1) a (T j x) + dirStep 6 (j + 1) a (T (j + 2) x)) :
    (∀ j y, 0 ≤ R j y) ∧
    20 * R 1 z - 25 * R 3 z ≤ 1.5 * (R 2 x + R 4 x) := by
  have h₁ : T 1 z = dirStep 6 1 a (T 2 x) := by
    have h := ht 0
    simp only [h0, map_zero, zero_add] at h
    exact h
  have h₃ : T 3 z = dirStep 6 3 a (T 2 x) + dirStep 6 3 a (T 4 x) := ht 2
  refine ⟨fun j y => (hr j y).symm ▸ sq_nonneg ‖T j y‖, ?_⟩
  rw [hr, hr, hr, hr, h₁, h₃]
  exact self_wh_off ha (hm 2 x) (hm 4 x) hz

/-- Subtract the squared zonal coefficient in every round degree. -/
theorem self_wh_center {a : 𝔼} (ha : ‖a‖ = 1) (P : ℕ → 𝓛)
    (hn : ∀ j, ‖P j‖ ^ 2 = 1) (h₀ : sphericalHarmonic 6 0 = Submodule.span ℝ {P 0})
    (hp : ∀ j, P j ∈ sphericalHarmonic 6 j)
    (hu : ∀ j, dirStep 6 (j + 1) a (P j) = selfZonalC j • P (j + 1))
    (hd : ∀ j, dirStep 6 j a (P (j + 1)) = selfZonalC j • P j)
    (x : 𝓛) :
    let R := fun j (y : 𝓛) => ‖(sphericalHarmonic 6 j).starProjection y‖ ^ 2 - ⟪P j, y⟫ ^ 2
    let z := sphereMul 6 a x
    (∀ j y, 0 ≤ R j y) ∧
    20 * R 1 z - 25 * R 3 z ≤ 1.5 * (R 2 x + R 4 x) := by
  intro R z
  let T := fun j (y : 𝓛) => (sphericalHarmonic 6 j).starProjection y - ⟪P j, y⟫ • P j
  have hm (j : ℕ) (y : 𝓛) : T j y ∈ sphericalHarmonic 6 j :=
    (sphericalHarmonic 6 j).sub_mem (Submodule.starProjection_apply_mem _ _)
      ((sphericalHarmonic 6 j).smul_mem _ (hp j))
  have he (j : ℕ) (y : 𝓛) : ⟪P j, T j y⟫ = 0 := (wh_center_mass (hn j) (hp j) y).1
  have hr (j : ℕ) (y : 𝓛) : R j y = ‖T j y‖ ^ 2 := (wh_center_mass (hn j) (hp j) y).2.symm
  have h0 := wh_const_zero h₀ (hn 0) (hm 0 x) (he 0 x)
  have hz := wh_down_zero hn h₀ hp hu (hm 2 x) (he 2 x)
  have ht (j : ℕ) : T (j + 1) z =
      dirStep 6 (j + 1) a (T j x) + dirStep 6 (j + 1) a (T (j + 2) x) := by
    exact wh_center_step hp hu hd x j
  exact wh_two_steps ha T R x z hm hr h0 hz ht

end HarmonicMap
