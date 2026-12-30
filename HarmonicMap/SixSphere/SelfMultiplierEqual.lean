module

public import HarmonicMap.SixSphere.SelfMultiplierSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The multiplier on equal degrees

III.2C.2, `main.tex` lines 11285–11334. Polarize the diagonal estimate on
two inputs of equal norm, obtained by cross multiplication of their norms.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem multiplier_polar (φ ψ : 𝓛) (θ : 𝕋 → ℝ)
    (hi : ∀ z : 𝓛, Integrable (fun η => θ η * (z η) ^ 2) σ) (c : ℝ)
    (ha : |∫ η, θ η * ((φ + ψ) η) ^ 2 ∂σ| ≤ c * ‖φ + ψ‖ ^ 2)
    (hb : |∫ η, θ η * ((φ - ψ) η) ^ 2 ∂σ| ≤ c * ‖φ - ψ‖ ^ 2) :
    2 * |∫ η, θ η * φ η * ψ η ∂σ| ≤ c * (‖φ‖ ^ 2 + ‖ψ‖ ^ 2) := by
  have he : 4 * (∫ η, θ η * φ η * ψ η ∂σ) =
      (∫ η, θ η * ((φ + ψ) η) ^ 2 ∂σ) - (∫ η, θ η * ((φ - ψ) η) ^ 2 ∂σ) := by
    rw [← integral_sub (hi _) (hi _), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add φ ψ, Lp.coeFn_sub φ ψ] with η ha' hb'
    simp only [ha', hb', Pi.add_apply, Pi.sub_apply]
    ring
  have h := (abs_sub_le (∫ η, θ η * ((φ + ψ) η) ^ 2 ∂σ) 0
    (∫ η, θ η * ((φ - ψ) η) ^ 2 ∂σ))
  rw [sub_zero, zero_sub, abs_neg] at h
  replace h := h.trans (add_le_add ha hb)
  rw [← he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    norm_add_sq_real, norm_sub_sq_real] at h
  linarith only [h]

/-- The bilinear estimate for every equal-degree pair, including the zero cases. -/
theorem self_multiplier_equal (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0)
    (hn : ‖T‖ ^ 2 = 24) (i : ℕ)
    {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 i) (hψ : ψ ∈ sphericalHarmonic 5 i) :
    |∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η * ψ η ∂σ| ≤
      (i : ℝ) / (i + 3) * Real.sqrt (if i = 2 then 12.8 else if i = 3 then 11 else 20) *
        ‖φ‖ * ‖ψ‖ := by
  obtain ⟨e, t, he, _, _, _⟩ := self_multiplier_basis T hs ht hn
  let θ := fun η : 𝕋 => (⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ : ℝ)
  let c := (i : ℝ) / (i + 3) * Real.sqrt (if i = 2 then 12.8 else if i = 3 then 11 else 20)
  have hi : ∀ z : 𝓛, Integrable (fun η => θ η * (z η) ^ 2) σ :=
    fun z => (self_multiplier_frame T e t he z).1
  by_cases h : φ = 0
  · rw [h, norm_zero, mul_zero, zero_mul]
    apply abs_nonpos_iff.mpr
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 σ] with η hz
    change (0 : 𝓛) η = 0 at hz
    rw [hz, mul_zero, zero_mul, Pi.zero_apply]
  by_cases g : ψ = 0
  · rw [g, norm_zero, mul_zero]
    apply abs_nonpos_iff.mpr
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 σ] with η hz
    change (0 : 𝓛) η = 0 at hz
    rw [hz, mul_zero, Pi.zero_apply]
  have ha := Submodule.smul_mem (sphericalHarmonic 5 i) ‖ψ‖ hφ
  have hb := Submodule.smul_mem (sphericalHarmonic 5 i) ‖φ‖ hψ
  have hp := multiplier_polar (‖ψ‖ • φ) (‖φ‖ • ψ) θ hi c
    (self_multiplier_square T hs ht hn i (Submodule.add_mem _ ha hb))
    (self_multiplier_square T hs ht hn i (Submodule.sub_mem _ ha hb))
  have heq : (∫ η, θ η * (‖ψ‖ • φ) η * (‖φ‖ • ψ) η ∂σ) =
      ‖φ‖ * ‖ψ‖ * ∫ η, θ η * φ η * ψ η ∂σ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul ‖ψ‖ φ, Lp.coeFn_smul ‖φ‖ ψ] with η hx hy
    simp only [hx, hy, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (norm_nonneg _)] at hp
  have hpos := mul_pos (norm_pos_iff.mpr h) (norm_pos_iff.mpr g)
  change |∫ η, θ η * φ η * ψ η ∂σ| ≤ c * ‖φ‖ * ‖ψ‖
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hp]

end HarmonicMap
