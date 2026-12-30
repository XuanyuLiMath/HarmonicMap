module

public import HarmonicMap.SixSphere.SelfOCArguments
public import HarmonicMap.SixSphere.SelfOCDirections
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two-to-three angular comparison

III.5D.2 of `main.tex`. Use the signed coefficients for each of the two
directions before combining them. The even radial case will also be
used in III.5G.2.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The two degree-thirteen comparisons applied to the signed matrix operator. -/
theorem self_oc_matrix (b v : 𝔽) (even : Bool) (r : ℝ)
    {B D : Fin 6 → 𝓛} (hb : ∀ l, B l ∈ sphericalHarmonic 5 2)
    (hD : ∀ l, D l ∈ sphericalHarmonic 5 3)
    {K₁ K₂ C : ℝ} (hk₁ : 0 ≤ K₁) (hk₂ : 0 ≤ K₂)
    (ha : ∀ p ≤ 4, selfOCBlockB even p r ≤ K₁)
    (hc : ∀ p ≤ 4, selfOCBlockV even p r ≤ K₂) :
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    (K₁ / 12 + K₂ / 160) * σ ≤ C →
    let mB := 51.8925 * r - 4.7175 * r ^ 3
    let mV := (-298.03125) * r + 27.09375 * r ^ 3
    let hB := if even then (-28.5) + 167.5 * r ^ 2 - 54 * (r ^ 2) ^ 2
      else (-104.5) + 305.5 * r ^ 2 - 90 * (r ^ 2) ^ 2
    let hV := if even then (-24) + 112 * r ^ 2 else (-88) + 208 * r ^ 2
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := mB • b + mV • v
    let H := hB • b + hV • v
    let δ : ℝ := if even then 0.5 else 0
    let L := (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (B k))
    let N := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (D k))
    |selfModeInteraction J (M - H) (M + H) B D| ≤
      Real.sqrt C * Real.sqrt ((∑ k, ‖B k‖ ^ 2) - δ * ‖L‖ ^ 2) *
        Real.sqrt ((∑ k, ‖D k‖ ^ 2) + δ * ‖N‖ ^ 2) := by
  intro σ hσ mB mV h₁ h₂ J M H δ L N
  have h₃ : M - H = (mB - h₁) • b + (mV - h₂) • v := by
    unfold M H
    rw [sub_smul mB h₁ b, sub_smul mV h₂ v, add_sub_add_comm]
  have h₄ : M + H = (mB + h₁) • b + (mV + h₂) • v := by
    unfold M H
    rw [add_smul mB h₁ b, add_smul mV h₂ v, add_add_add_comm]
  rw [h₃, h₄]
  refine self_oc_directions b v σ le_rfl even (selfWJCoeffB r) mB h₁
    (selfWJCoeffV r) mV h₂ hk₁ hk₂ ?_ ?_ hσ hb hD
  · intro p hp
    exact (self_oc_arguments even p r).1.symm.trans_le (ha p hp)
  · intro p hp
    exact (self_oc_arguments even p r).2.symm.trans_le (hc p hp)

end HarmonicMap
