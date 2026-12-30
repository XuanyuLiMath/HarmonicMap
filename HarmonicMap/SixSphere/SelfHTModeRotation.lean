module

public import HarmonicMap.SixSphere.SelfModeRotation
public import HarmonicMap.SixSphere.SelfModeSplit
public import HarmonicMap.Defs.SelfMode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Rotation pairing at a single angular degree

III.5B.2 of `main.tex`. The lower component at degree four contributes
twelve more than the minimum rotation eigenvalue. We keep the full
identity here for reuse at lower degrees.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem ht_mode_factors (i : ℕ) :
    (2 * (i : ℝ) + 8) * selfModeU (i + 1) ^ 2 = i + 2 ∧
    (2 * (i : ℝ) + 4) * selfModeV (i + 1) ^ 2 = i + 4 := by
  unfold selfModeU selfModeV
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  push_cast
  constructor <;> field_simp <;> ring

/-- The two normalized scalar contractions fit inside the vector mode. -/
theorem self_ht_mode_mass (i : ℕ) {b : Fin 6 → 𝓛}
    (hb : ∀ k, b k ∈ sphericalHarmonic 5 (i + 1)) :
    let p := ∑ k, degreeStep 5 (i + 2) k (b k)
    let q := ∑ k, degreeStep 5 i k (b k)
    ‖(selfModeU (i + 1))⁻¹ • p‖ ^ 2 + ‖(selfModeV (i + 1))⁻¹ • q‖ ^ 2 ≤
      ∑ k, ‖b k‖ ^ 2 := by
  intro p q
  have hv : selfModeV (i + 1) = Real.sqrt (((i : ℝ) + 4) / (2 * i + 4)) := by
    unfold selfModeV
    push_cast
    congr 1
    ring
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩ := self_mode_split i hb
  rw [hv, hm]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

private theorem ht_raw_rotation (i : ℕ) {b c : Fin 6 → 𝓛}
    (hb : ∀ k, b k ∈ sphericalHarmonic 5 (i + 1)) :
    let p := ∑ k, degreeStep 5 (i + 2) k (b k)
    let q := ∑ k, degreeStep 5 i k (b k)
    (∀ k, c k = b k + (2 * (i : ℝ) + 4) • degreeStep 5 (i + 1) k q -
      (2 * (i : ℝ) + 8) • degreeStep 5 (i + 1) k p) →
    (∑ k, ⟪c k, b k⟫) = (∑ k, ‖b k‖ ^ 2) +
      (2 * (i : ℝ) + 4) * ‖q‖ ^ 2 - (2 * (i : ℝ) + 8) * ‖p‖ ^ 2 := by
  intro p q hc
  have hpq : ⟪p, q⟫ = 0 := by
    have h₁ : p ∈ sphericalHarmonic 5 (i + 2) :=
      Submodule.sum_mem _ fun a _ => degreeStep_mem (i + 2) a (b a)
    have h₂ : q ∈ sphericalHarmonic 5 i :=
      Submodule.sum_mem _ fun a _ => degreeStep_mem i a (b a)
    exact sphericalHarmonic_orthogonalFamily 5 (show i + 2 ≠ i by omega) ⟨p, h₁⟩ ⟨q, h₂⟩
  have h : (∑ k, sphereMul 5 (EuclideanSpace.single k 1) (b k)) = p + q :=
    self_mode_neighbours i hb
  simp only [hc, inner_sub_left, inner_add_left, sum_sub_distrib, sum_add_distrib,
    real_inner_self_eq_norm_sq]
  rw [self_mode_pair hb, self_mode_pair hb, h, inner_add_right, inner_add_right,
    real_inner_comm p q, hpq, zero_add, add_zero, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

private theorem ht_normal_cost {a r d : ℝ} (hr : 0 < r) (ha : a * r ^ 2 = d) (p : 𝓛) :
    a * ‖p‖ ^ 2 = d * ‖r⁻¹ • p‖ ^ 2 := by
  rw [← ha, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  field_simp

/-- The rotation pairing on a positive angular degree, relative to the tangential rate. -/
theorem self_ht_mode_rotation (i : ℕ) {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) :
    let b := fun k => harmonicProj 5 (i + 1) fun η => B η k
    let c := fun k => harmonicProj 5 (i + 1) fun η => currentOperator B η k
    let A := (selfModeU (i + 1))⁻¹ • ∑ k, degreeStep 5 (i + 2) k (b k)
    let L := (selfModeV (i + 1))⁻¹ • ∑ k, degreeStep 5 i k (b k)
    let M := ∑ k, ‖b k‖ ^ 2
    ‖A‖ ^ 2 + ‖L‖ ^ 2 ≤ M ∧
      (∑ k, ⟪c k, b k⟫) = M + ((i : ℝ) + 4) * ‖L‖ ^ 2 - ((i : ℝ) + 2) * ‖A‖ ^ 2 := by
  intro b c A L M
  let p := ∑ k, degreeStep 5 (i + 2) k (b k)
  let q := ∑ k, degreeStep 5 i k (b k)
  have hb (k) : b k ∈ sphericalHarmonic 5 (i + 1) := harmonicProj_mem _ _ _
  have h := ht_raw_rotation (c := c) i hb (self_mode_rotation i hB)
  change (∑ k, ⟪c k, b k⟫) = M + (2 * (i : ℝ) + 4) * ‖q‖ ^ 2 -
    (2 * (i : ℝ) + 8) * ‖p‖ ^ 2 at h
  refine ⟨self_ht_mode_mass i hb, ?_⟩
  have hu : 0 < selfModeU (i + 1) := by unfold selfModeU; positivity
  have hv : 0 < selfModeV (i + 1) := by unfold selfModeV; positivity
  rw [h, ht_normal_cost hv (ht_mode_factors i).2, ht_normal_cost hu (ht_mode_factors i).1]

end HarmonicMap
