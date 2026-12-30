module

public import HarmonicMap.SixSphere.EvenWeighted

/-!
# Isolating the low degrees of a quadratic weight

III.1.14, `main.tex` lines 7963–7981. A quadratic multiplier sends
degree zero to degrees zero and two, and degree two to degrees zero,
two and four. Bound its entire remaining diagonal by the largest weight.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem centered_band_orthogonal (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (W : Fin 7 → ℝ) {j : ℕ} {v : 𝓛} (hv : v ∈ sphericalHarmonic 6 j) (r : 𝓛)
    (hr : ∀ i : ℕ, i = j ∨ i = j + 2 ∨ j = i + 2 →
       (sphericalHarmonic 6 i).starProjection r = 0) :
    ⟪quadraticOp (fun i => sphereMul 6 (e i)) W v, r⟫ = 0 := by
  let A := quadraticOp (fun i => sphereMul 6 (e i)) W
  have hm := fun i => sphere_harmonicLadder (e.norm_eq_one i)
  have hp := hasSum_inner_starProjection (d := 6) (A v) r
  apply hp.unique
  refine hasSum_zero.congr_fun fun i => ?_
  by_cases hi : i = j ∨ i = j + 2 ∨ j = i + 2
  · rw [hr i hi, inner_zero_right]
  push Not at hi
  rw [show (sphericalHarmonic 6 i).starProjection (A v) = 0 from
    starProjection_quadraticOp_eq_zero hm W hv hi.1 hi.2.1 hi.2.2, inner_zero_left]

private theorem centered_band_max (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {W : Fin 7 → ℝ} (hw : ∀ i, W i ≤ 0.0492) (r : 𝓛) :
    ⟪quadraticOp (fun i => sphereMul 6 (e i)) W r, r⟫ ≤ 0.0492 * ‖r‖ ^ 2 := by
  have hm := fun i => sphere_harmonicLadder (e.norm_eq_one i)
  rw [inner_quadraticOp hm]
  have hs : ∑ i, ⟪sphereMul 6 (e i) r, sphereMul 6 (e i) r⟫ = ‖r‖ ^ 2 := by
    calc
      _ = ∑ i, ⟪r, sphereMul 6 (e i) (sphereMul 6 (e i) r)⟫ :=
        Finset.sum_congr rfl fun i _ => (hm i).symm r _
      _ = _ := by rw [← inner_sum, sum_sphereMul_basis, real_inner_self_eq_norm_sq]
  rw [← hs, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i)
    (by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _)

private theorem centered_remove {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    (H : ℕ → Submodule ℝ 𝓗) [∀ i, (H i).HasOrthogonalProjection]
    (hort : ∀ {i j} {a b : 𝓗}, a ∈ H i → b ∈ H j → i ≠ j → ⟪a, b⟫ = 0) (v : 𝓗) :
    let P := fun i => (H i).starProjection v
    let r := v - P 0 - P 2
    (∀ i : ℕ, i = 0 ∨ i = 2 → (H i).starProjection r = 0) ∧
    (∀ i : ℕ, i = 0 ∨ i = 2 ∨ i = 4 → (H i).starProjection (r - P 4) = 0) ∧
    ‖r‖ ^ 2 = ‖v‖ ^ 2 - ‖P 0‖ ^ 2 - ‖P 2‖ ^ 2 := by
  intro P r
  have hP (i) : P i ∈ H i := Submodule.starProjection_apply_mem _ _
  have hproj (i j : ℕ) (h : i ≠ j) : (H i).starProjection (P j) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    exact fun _ hχ => hort hχ (hP j) h
  have h0 : (H 0).starProjection r = 0 := by
    unfold r
    rw [map_sub, map_sub, hproj 0 2 (by decide), Submodule.starProjection_eq_self_iff.mpr (hP 0)]
    change P 0 - P 0 - 0 = 0
    rw [sub_self, sub_zero]
  have h2 : (H 2).starProjection r = 0 := by
    unfold r
    rw [map_sub, map_sub, hproj 2 0 (by decide), sub_zero,
      Submodule.starProjection_eq_self_iff.mpr (hP 2)]
    exact sub_self (P 2)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ (rfl | rfl)
    · exact h0
    · exact h2
  · intro i hi
    rw [map_sub]
    rcases hi with rfl | rfl | rfl
    · rw [h0, hproj 0 4 (by decide), sub_zero]
    · rw [h2, hproj 2 4 (by decide), sub_zero]
    · unfold r
      rw [map_sub, map_sub, hproj 4 0 (by decide), hproj 4 2 (by decide),
        sub_zero, sub_zero, Submodule.starProjection_eq_self_iff.mpr (hP 4)]
      exact sub_self (P 4)
  · have hi (i) : ⟪v, P i⟫ = ‖P i‖ ^ 2 := by
      rw [real_inner_comm, ← inner_starProjection_of_mem (hP i) v]
      exact real_inner_self_eq_norm_sq (P i)
    unfold r
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left, hi 0, hi 2,
      hort (hP 0) (hP 2) (by decide)]
    ring

private theorem centered_expand {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    (A : 𝓗 →L[ℝ] 𝓗) (hsym : ∀ a b, ⟪A a, b⟫ = ⟪A b, a⟫) (v a b c : 𝓗)
    (h0 : ⟪A a, v - a - b⟫ = 0) (h2 : ⟪A b, v - a - b - c⟫ = 0)
    (hb : ⟪A (v - a - b), v - a - b⟫ ≤ 0.0492 * (‖v‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2)) :
    ⟪A v, v⟫ ≤ ⟪A a, a⟫ + 2 * ⟪A a, b⟫ + ⟪A b, b⟫ + 2 * ⟪A b, c⟫ +
      0.0492 * (‖v‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2) := by
  simp only [map_sub, inner_sub_left, inner_sub_right] at h0 h2 hb
  rw [hsym v a, hsym v b, hsym b a] at hb
  rw [hsym b a] at h2
  linarith only [h0, h2, hb]

/-- Separate the four low pairings and estimate all higher degrees together. -/
theorem self_centered_band (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {W : Fin 7 → ℝ} (hw : ∀ i, W i ≤ 0.0492) (v : 𝓛) :
    let A := quadraticOp (fun i => sphereMul 6 (e i)) W
    let P := fun j => (sphericalHarmonic 6 j).starProjection v
    ⟪A v, v⟫ ≤ ⟪A (P 0), P 0⟫ + 2 * ⟪A (P 0), P 2⟫ +
      ⟪A (P 2), P 2⟫ + 2 * ⟪A (P 2), P 4⟫ +
      0.0492 * (‖v‖ ^ 2 - ‖P 0‖ ^ 2 - ‖P 2‖ ^ 2) := by
  intro A P
  let r := v - P 0 - P 2
  have hm := fun i => sphere_harmonicLadder (e.norm_eq_one i)
  have hP (i) : P i ∈ sphericalHarmonic 6 i := Submodule.starProjection_apply_mem _ _
  obtain ⟨h0, h2, hr⟩ := centered_remove (sphericalHarmonic 6)
    (fun hi hj hij => (hm 0).inner_eq_zero hi hj hij) v
  refine centered_expand A (fun a b => (quadraticOp_symm hm W a b).trans
    (real_inner_comm _ _)) v (P 0) (P 2) (P 4) ?_ ?_ ?_
  · exact centered_band_orthogonal e W (hP 0) r fun i hi => h0 i (by omega)
  · exact centered_band_orthogonal e W (hP 2) (r - P 4) fun i hi => h2 i (by omega)
  · exact (centered_band_max e hw r).trans_eq (congrArg (fun a => 0.0492 * a) hr)

end HarmonicMap
