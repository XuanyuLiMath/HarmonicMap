module

public import HarmonicMap.SixSphere.SelfConcentration

/-!
# The refined quadratic angle in (TH2)

III.1.24, `main.tex` lines 9754–9785. Shift the mean of the first
six axes by the proposed threshold. Use the two nodes `n - b` and
`n + a` with `a b = 7 v / 6`. A linear upper bound on the largest
deviation keeps the two nodes distinct even when the variance vanishes.
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem theta_two_nodes {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.059) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 < b ∧ b ≤ 0.587 ∧ 5 * a ≤ b ∧ b - a ≤ 0.47 ∧
      a * b = 7 * v / 6 := by
  let b := 0.41 + 3 * v
  have hb : 0 < b := by unfold b; linarith only [hv]
  refine ⟨7 * v / 6 / b, b, by positivity, hb, by unfold b; linarith only [hv'], ?_, ?_,
    div_mul_cancel₀ _ hb.ne'⟩
  · rw [← mul_div_assoc, div_le_iff₀ hb]
    unfold b
    linarith only [hv', sq_nonneg (v - 0.059)]
  · rw [sub_le_comm, le_div_iff₀ hb]
    unfold b
    linarith only [hv', mul_nonneg hv (sub_nonneg.mpr hv')]

/-- The reciprocal bound for (TH2), independent of the choice of quadratic components. -/
theorem self_g_fifteen_theta_two_reciprocal {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl : 0 ≤ x 6) (hl' : x 6 ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x 6) ^ 2 / 6)
    (hv' : spread x - (1 - x 6) ^ 2 / 6 ≤ 0.059) :
    let v := spread x - (1 - x 6) ^ 2 / 6
    let τ := 1 / 6 + 0.78 * x 6 - 0.316 * v
    x 6 < τ → (∀ i ∈ (univ : Finset (Fin 7)).erase 6, τ < x i) ∧
      (τ - x 6) * (∑ i ∈ (univ : Finset (Fin 7)).erase 6, 1 / (x i - τ)) ≤ 1 := by
  intro v τ hp
  change 0 ≤ v at hv
  change v ≤ 0.059 at hv'
  let n := (7 - x 6) / 6 - τ
  let p := τ - x 6
  obtain ⟨a, b, ha, hb, hb', hba, hgap, hab⟩ := theta_two_nodes hv hv'
  have hn : 1 - x 6 ≤ n := by unfold n τ; linarith only [hl, hv]
  have hu : 0 < n - b := by linarith only [hn, hl', hb']
  have huv : n - b < n + a := by linarith only [ha, hb]
  have hprod : a * b ≤ (n - 6 * p) * (n - b + a) := by
    have h₁ : n - 6 * p = 28 / 75 * x 6 + 2.212 * v := by unfold n p τ; ring
    have h₂ : 0.53 - x 6 ≤ n - b + a := by linarith only [hn, hgap]
    rw [hab, h₁]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity))
    linarith only [hl, hv, mul_nonneg hl (sub_nonneg.mpr hl'),
      mul_nonneg hl (sub_nonneg.mpr hv')]
  have hd : spread x ≤ v + (1 - x 6) ^ 2 / 6 := sub_le_iff_le_add.mp le_rfl
  have hS : 7 * (1 - τ) + (τ - x 6) = 6 * n := by unfold n; ring
  have hA : 7 * (v + (1 - x 6) ^ 2 / 6 + (1 - τ) ^ 2) - (τ - x 6) ^ 2 =
      6 * n ^ 2 + 6 * (a * b) := by
    rw [hab]
    unfold n
    ring
  refine self_reciprocal_bound hs hd hp hu (hu.trans huv) huv ?_ ?_
  · rw [hS, hA]
    linarith only [mul_nonneg (add_nonneg ha hb.le) (sub_nonneg.mpr hba)]
  · rw [hS, hA]
    unfold p at hprod
    linarith only [mul_le_mul_of_nonneg_right hprod (hu.trans huv).le]

/-- The lower bound (TH2) at nonzero quadratic mass. -/
theorem self_g_fifteen_theta_two {u : 𝔼 → 𝔼}
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    let D := sixHarmonics u x
    D.q 2 ≠ 0 → 1 / 6 + 0.78 * x (Fin.last 6) -
      0.316 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) ≤ D.θ := by
  intro D hq
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  have hpos : 0 < degreeMass u 2 := by
    refine (degreeMass_nonneg u 2).lt_of_ne fun he => hq ?_
    change degreeMass u 2 / (linkEnergy u - 6) = 0
    rw [← he, zero_div]
  apply le_of_mul_le_mul_right _ hpos
  apply self_trace_mass hF hs ht
  exact self_trace_rayleigh hF.antitone (self_g_fifteen_theta_two_reciprocal hsum (hx 6) hl hv hv')

end HarmonicMap
