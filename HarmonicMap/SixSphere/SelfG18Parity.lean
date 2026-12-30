module

public import HarmonicMap.Defs.DirStep
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Splitting the quadratic input in (G18)

III.1.26, `main.tex` lines 10158–10173. The parallelogram law
splits the mass and the weighted lowering sum. The sign in the
seventh lowering step disappears upon taking norms. For a commuting
operator the corresponding pairing splits by preservation of the
inner product.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem g_eighteen_half {φ ψ : 𝓛} (h : ‖ψ‖ = ‖φ‖) :
    ‖φ‖ ^ 2 =
      ‖(2 : ℝ)⁻¹ • (φ + ψ)‖ ^ 2 + ‖(2 : ℝ)⁻¹ • (φ - ψ)‖ ^ 2 := by
  have hp := parallelogram_law_with_norm ℝ φ ψ
  rw [h] at hp
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  linarith only [hp]

/-- Splitting the mass of the seven components by an isometry. -/
theorem self_g_eighteen_parity_mass (T : 𝓛 →ₗᵢ[ℝ] 𝓛) (p : Fin 7 → 𝓛) :
    let E := fun φ => (2 : ℝ)⁻¹ • (φ + T φ)
    let O := fun φ => (2 : ℝ)⁻¹ • (φ - T φ)
    (∑ i, ‖p i‖ ^ 2) = (∑ i, ‖E (p i)‖ ^ 2) + ∑ i, ‖O (p i)‖ ^ 2 := by
  intro E O
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => g_eighteen_half (T.norm_map (p i))

/-- The weighted directional mass splits even when a direction changes sign. -/
theorem self_g_eighteen_parity_weight (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (T : 𝓛 →ₗᵢ[ℝ] 𝓛) (hd : ∀ i φ, T (dirStep 6 1 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 1 (e i) (T φ))
    (p : Fin 7 → 𝓛) (w : Fin 7 → ℝ) :
    let E := fun φ => (2 : ℝ)⁻¹ • (φ + T φ)
    let O := fun φ => (2 : ℝ)⁻¹ • (φ - T φ)
    let W := fun r : Fin 7 → 𝓛 => 9 / 2 * ∑ a, ∑ i, w i * ‖dirStep 6 1 (e i) (r a)‖ ^ 2
    W p = W (fun a => E (p a)) + W (fun a => O (p a)) := by
  intro E O W
  have hw (a i : Fin 7) : ‖dirStep 6 1 (e i) (p a)‖ ^ 2 =
      ‖dirStep 6 1 (e i) (E (p a))‖ ^ 2 + ‖dirStep 6 1 (e i) (O (p a))‖ ^ 2 := by
    simp only [E, O, map_smul, map_add, map_sub]
    apply g_eighteen_half
    have h := T.norm_map (dirStep 6 1 (e i) (p a))
    rw [hd] at h
    split_ifs at h <;> simpa using h
  simp only [W, hw, mul_add, sum_add_distrib]

/-- A commuting operator preserves the splitting in a pairing of two families. -/
theorem self_g_eighteen_parity_pair (T : 𝓛 →ₗᵢ[ℝ] 𝓛) (A : 𝓛 →L[ℝ] 𝓛)
    (hA : ∀ φ, T (A φ) = A (T φ)) (p q : Fin 7 → 𝓛) :
    let E := fun φ => (2 : ℝ)⁻¹ • (φ + T φ)
    let O := fun φ => (2 : ℝ)⁻¹ • (φ - T φ)
    (∑ a, ⟪A (p a), q a⟫) =
      (∑ a, ⟪A (E (p a)), E (q a)⟫) + ∑ a, ⟪A (O (p a)), O (q a)⟫ := by
  intro E O
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [E, O, map_smul, map_add, map_sub, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, ← hA, T.inner_map_map]
  ring

end HarmonicMap
