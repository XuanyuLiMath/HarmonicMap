module

public import HarmonicMap.SixSphere.SelfConcentration

/-!
# Quadratic concentration at the last axis in (G15)

III.1.23, `main.tex` lines 9695–9713. In the reciprocal estimate
for the trace constraint, take the mean of the six shifted axes
minus .587 and plus .117 as the two interpolation nodes.
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem fifteen_reciprocal {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl : 0 ≤ x 6) (hl' : x 6 ≤ 0.10)
    (hv : spread x - (1 - x 6) ^ 2 / 6 ≤ 0.059) :
    let τ := 0.147 + 0.70 * x 6
    x 6 < τ → (∀ i ∈ (univ : Finset (Fin 7)).erase 6, τ < x i) ∧
      (τ - x 6) * (∑ i ∈ (univ : Finset (Fin 7)).erase 6, 1 / (x i - τ)) ≤ 1 := by
  intro τ hp
  let y := (7 - x 6) / 6
  let u := y - τ - 0.587
  let v := y - τ + 0.117
  have hu : 0 < u := by unfold u y τ; linarith only [hl']
  have huv : u < v := by unfold u v; linarith
  refine self_reciprocal_bound hs (sub_le_iff_le_add.mp hv) hp hu (hu.trans huv) huv ?_ ?_
  · unfold u v y τ
    linarith only
  · unfold u v y τ
    linarith only [hl, mul_nonneg hl (sub_nonneg.mpr hl'), pow_nonneg hl 3]

/-- At nonzero quadratic mass the angle increases with the least axis. -/
theorem self_g_fifteen_theta {u : 𝔼 → 𝔼} (_hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (_hX : x 0 ≤ 1.754) (_h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10)
    (_hd : spread x ≤ 0.226) (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    let D := sixHarmonics u x
    D.q 2 ≠ 0 → 0.147 + 0.70 * x (Fin.last 6) ≤ D.θ := by
  intro D hq
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  have hm : (0.147 + 0.70 * x (Fin.last 6)) * degreeMass u 2 ≤ D.θ * degreeMass u 2 := by
    apply self_trace_mass hF hs ht
    exact self_trace_rayleigh hF.antitone (fifteen_reciprocal hsum (hx 6) hl hv')
  have hpos : 0 < degreeMass u 2 := by
    refine (degreeMass_nonneg u 2).lt_of_ne fun he => hq ?_
    change degreeMass u 2 / (linkEnergy u - 6) = 0
    rw [← he, zero_div]
  exact le_of_mul_le_mul_right hm hpos

end HarmonicMap
