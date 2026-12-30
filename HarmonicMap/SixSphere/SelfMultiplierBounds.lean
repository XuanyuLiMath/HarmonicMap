module

public import HarmonicMap.SixSphere.SelfMultiplierEqual
public import HarmonicMap.SixSphere.SelfMultiplierJump
public import HarmonicMap.SixSphere.SelfMultiplierPair
public import HarmonicMap.SixSphere.SelfMultiplierNorm
import Mathlib.Tactic.Positivity

/-!
# The projected multiplier bounds on the five-sphere

III.2C.2 (2C.3), `main.tex` lines 11285–11334. Both columns are estimates
for orthogonal projections. The vanishing statement treats both orders
of the degrees and covers the two gaps of one.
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

/-- No other pair of angular degrees is coupled by the quadratic multiplier. -/
theorem self_multiplier_gap (T : 𝕄) {i j : ℕ} {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 i) (hψ : ψ ∈ sphericalHarmonic 5 j)
    (h₀ : i ≠ j) (h₁ : i + 2 ≠ j) (h₂ : j + 2 ≠ i) :
    (∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η * ψ η ∂σ) = 0 := by
  rcases lt_or_gt_of_ne h₀ with h | h
  · by_cases he : j = i + 1
    · subst j
      exact self_multiplier_pair_one T i hφ hψ
    exact self_multiplier_pair_gap T hφ hψ (by omega)
  have he : (∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * ψ η * φ η ∂σ) = 0 := by
    by_cases he : i = j + 1
    · subst i
      exact self_multiplier_pair_one T j hψ hφ
    exact self_multiplier_pair_gap T hψ hφ (by omega)
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)) he
  exact mul_right_comm _ _ _

/-- Both columns of (2C.3), with the improved constants at the low degrees. -/
theorem self_multiplier_bounds (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0)
    (hn : ‖T‖ ^ 2 = 24) (i : ℕ)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 i) :
    let f := fun η : 𝕋 => ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η
    let D := (i : ℝ) / (i + 3) * Real.sqrt (if i = 2 then 12.8 else if i = 3 then 11 else 20)
    let U := Real.sqrt (if i = 1 then 1.35 else
      24 * ((i : ℝ) + 1) * (i + 2) / ((2 * (i : ℝ) + 6) * (2 * i + 8)))
    ‖harmonicProj 5 i f‖ ≤ D * ‖φ‖ ∧
      ‖harmonicProj 5 (i + 2) f‖ ≤ U * ‖φ‖ ∧
      ∀ j, i ≠ j → i + 2 ≠ j → j + 2 ≠ i → harmonicProj 5 j f = 0 := by
  intro f D U
  refine ⟨self_multiplier_norm T φ i D (by unfold D; positivity)
    (fun _ hψ => self_multiplier_equal T hs ht hn i hφ hψ), ?_, ?_⟩
  · refine self_multiplier_norm T φ (i + 2) U (Real.sqrt_nonneg _) fun ψ hψ => ?_
    unfold U
    split
    next he =>
      subst i
      exact self_multiplier_one T hs ht hn hφ hψ
    · exact self_multiplier_jump T hn i hφ hψ
  · intro j h₀ h₁ h₂
    have h := self_multiplier_norm T φ j 0 le_rfl fun ψ hψ => by
      rw [self_multiplier_gap T hφ hψ h₀ h₁ h₂, abs_zero, zero_mul, zero_mul]
    simpa only [zero_mul, norm_le_zero_iff] using h

end HarmonicMap
