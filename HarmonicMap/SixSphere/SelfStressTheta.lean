module

public import HarmonicMap.SixSphere.SelfConcentration

/-!
# Quadratic concentration for the first stress test

In III.1.16, `main.tex` lines 8369–8382, the deficit of the last axis
below 0.20 is at most 0.04. This gives a two-moment certificate for (TH)
with shifted lower bound 0.015 plus the deficit.
-/

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The quadratic concentration bound used in region I of the stress test. -/
theorem self_stress_theta {k : ℕ} {u : (𝔼 6) → 𝔼 k}
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hd : spread x ≤ 0.25) (hl : 0.16 ≤ x (Fin.last 6)) :
    let D := sixHarmonics u x
    D.q 2 ≠ 0 → 0.20 ≤ D.θ := by
  intro D hq
  obtain ⟨-, -, hsum⟩ := frame_weights hF hs
  have hm : 0.20 * degreeMass u 2 ≤ D.θ * degreeMass u 2 := by
    apply self_trace_mass hF hs ht
    refine self_trace_rayleigh hF.antitone ?_
    intro hp
    change 0.16 ≤ x 6 at hl
    let p := 0.20 - x 6
    have hp₀ : 0 < p := sub_pos.mpr hp
    have hp₁ : p ≤ 0.04 := by unfold p; linarith only [hl]
    refine self_reciprocal_bound (u := 0.015 + p) (v := 1.12) (c := 0) hsum hd hp
      (by positivity) (by norm_num) (by norm_num) ?_ ?_
    all_goals rw [show 0.20 - x 6 = p from rfl]
    · linarith only [sq_nonneg p]
    · linarith only [hp₁, mul_self_le_mul_self hp₀.le hp₁, pow_nonneg hp₀.le 3]
  have hpos : 0 < degreeMass u 2 := by
    refine (degreeMass_nonneg u 2).lt_of_ne fun he => hq ?_
    change degreeMass u 2 / (linkEnergy u - 6) = 0
    rw [← he, zero_div]
  exact le_of_mul_le_mul_right hm hpos

end HarmonicMap
