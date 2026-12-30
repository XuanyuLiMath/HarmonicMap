module

public import HarmonicMap.SixSphere.SelfReciprocal
public import HarmonicMap.SixSphere.SelfReciprocalRows
public import HarmonicMap.SixSphere.SelfTrace
public import HarmonicMap.SixSphere.SelfTraceMass
public import HarmonicMap.SixSphere.DegreeParity
public import HarmonicMap.SixSphere.DegreeCoupling

/-!
# The five quadratic concentration bounds

III.1.10, `main.tex` lines 6913–6978. Apply the reciprocal majorants
directly at the five thresholds. The estimates multiplied by the quadratic
mass remain valid when that mass vanishes.
-/

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The numerical table following (TH), in one ordered frame.
Each row supplies both the weighted estimate and the strict bound at nonzero mass. -/
theorem self_quadratic_concentration {k : ℕ} {u : (𝔼 6) → 𝔼 k}
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    let M := sixHarmonics u x
    let row := fun D τ : ℝ => spread x ≤ D →
      τ * M.q 2 ≤ M.θ * M.q 2 ∧ (M.q 2 ≠ 0 → τ < M.θ)
    row 0.36 0.04 ∧ row 0.335 0.07 ∧ row 0.30 0.10 ∧
      row 0.25 0.135 ∧ row 0.20 0.15 := by
  intro M row
  let valid := fun D τ : ℝ =>
      ∀ p : ℝ, 0 < p → p ≤ τ →
        let S := 7 * (1 - τ) + p
        let A := 7 * (D + (1 - τ) ^ 2) - p ^ 2
        ∃ u v c : ℝ, 0 < u ∧ 0 < v ∧ c < v ∧
          2 * (v - c) * u ≤ v ^ 2 - c ^ 2 - A + 2 * v * S - 6 * v ^ 2 ∧
          p * (A - (2 * v + u) * S + 6 * (v ^ 2 + 2 * u * v)) ≤ u * v ^ 2
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  have hq : 0 ≤ M.q 2 := div_nonneg (degreeMass_nonneg u 2) (sub_pos.mpr ht).le
  have apply_row {D τ t : ℝ} (h : valid D τ) (hlt : t < τ) : row D t := by
    intro hd
    have hmass : τ * degreeMass u 2 ≤ M.θ * degreeMass u 2 := by
      apply self_trace_mass hF hs ht
      refine self_trace_rayleigh hF.antitone ?_
      intro hp
      obtain ⟨u', v, c, hu', hv, hc, h₁, h₂⟩ :=
        h (τ - x 6) (sub_pos.mpr hp) (sub_le_self _ (hx 6))
      exact self_reciprocal_bound hsum hd hp hu' hv hc h₁ h₂
    have hmul : τ * M.q 2 ≤ M.θ * M.q 2 := by
      change τ * (degreeMass u 2 / (linkEnergy u - 6)) ≤
        M.θ * (degreeMass u 2 / (linkEnergy u - 6))
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hmass (sub_pos.mpr ht).le
    refine ⟨(mul_le_mul_of_nonneg_right hlt.le hq).trans hmul, fun hne => ?_⟩
    exact hlt.trans_le (le_of_mul_le_mul_right hmul (lt_of_le_of_ne hq hne.symm))
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := self_reciprocal_rows
  exact ⟨apply_row h₁ (by norm_num), apply_row h₂ (by norm_num), apply_row h₃ (by norm_num),
    apply_row h₄ (by norm_num), apply_row h₅ (by norm_num)⟩

end HarmonicMap
