module

public import HarmonicMap.SixSphere.SelfAKLink
public import HarmonicMap.SixSphere.SelfAngularCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The odd comparison in the two singular bases

III.5A.2 of `main.tex`. Scale the centered diagonal matrix of the given frame.
The scale used for the spread in (G19) also covers zero spread.
-/

open MeasureTheory Metric Set Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The trace-free multiplier and its size for the spread variable of (G19). -/
theorem self_ak_matched_scale (α : Fin 7 → ℝ) :
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    S₀ᵀ = S₀ ∧ S₀.trace = 0 ∧ 0 ≤ p ∧ 54 * ‖S₀‖ ≤ 7.114 * p ∧
      ∃ v : Fin 6 → ℝ, (54 : ℝ) • S₀ = diagonal v ∧ (diagonal v).trace = 0 ∧
        ‖diagonal v‖ ≤ 7.114 * p := by
  intro M₀ m S₀ p
  have ht : S₀.trace = 0 := by
    unfold S₀ m
    rw [trace_smul, trace_diagonal, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hk : 54 * ‖S₀‖ ≤ 7.114 * p := by
    unfold p
    rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0 : ℝ) < 6.85)]
    linarith only [norm_nonneg S₀]
  let v := (54 : ℝ) • ((Real.sqrt 6 / (7 * M₀)) • (fun i : Fin 6 => α i.castSucc - m))
  have he : (54 : ℝ) • S₀ = diagonal v := by
    unfold S₀ v
    rw [diagonal_smul, diagonal_smul]
  refine ⟨by unfold S₀; rw [transpose_smul, diagonal_transpose], ht, by unfold p; positivity,
    hk, v, he, ?_, ?_⟩
  · rw [← he, trace_smul, ht, smul_zero]
  · rw [← he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 54)]
    exact hk

/-- (AK1) with the axis, target directions and spread matrix of the chosen frame. -/
theorem self_ak_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    p < 1 →
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (F z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (F z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M z - M (-z))
    let E := fun z => (1 / 2 : ℝ) • (D z + D (-z))
    let S := fun z => selfAKSym (O z)
    let N := fun z => selfAKSkew (O z)
    let h := fun z => selfAKTrace (O z)
    let DS := fun z => selfAKSym (E z)
    let DN := fun z => selfAKSkew (E z)
    let H := fun z => selfAKTrace (E z)
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let B := fun z : ℝ => selfWRBc + 1.14 * (1 - z ^ 2)
    let F := fun z => B z * ‖DS z‖ ^ 2 + B z * ‖DN z‖ ^ 2 + B z * H z ^ 2 +
      selfAKOddRaw ((54 : ℝ) • S₀) (S z) (N z) (h z) z
    let G := fun z => B z * ‖DS z - selfAKShift z • S z‖ ^ 2 +
      B z * ‖DN z - selfAKShift z • N z‖ ^ 2 + B z * H z ^ 2 +
      selfAKOddBound p (S z) (N z) (h z) z
    Integrable G ρ ∧ Integrable F ρ ∧ (∫ z, G z ∂ρ) ≤ ∫ z, F z ∂ρ := by
  intro B a M₀ m S₀ p hp
  obtain ⟨-, -, hn, -, v, he, hz, hk⟩ := self_ak_matched_scale α
  obtain ⟨B', -, hB, h, -⟩ := self_angular_coordinates e
  have hm : ⇑B' = B := funext hB
  change (54 : ℝ) • S₀ = diagonal v at he
  have q := self_ak_link hu B' a h (e.norm_eq_one _) (fun i => f i.castSucc) v hz hn hp.le hk
  rw [hm, ← he] at q
  exact q

end HarmonicMap
