module

public import HarmonicMap.SixSphere.SelfConcentration

/-!
# Quadratic concentration in (G13)

III.1.21, `main.tex` lines 9311–9316. For (TH) majorize the reciprocal
on the first six axes using the lower shifted endpoint .33 and a double
contact at 1. The bound on the full spread controls the quadratic sum.
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem g_thirteen_reciprocal {x : Fin 7 → ℝ} (ha : Antitone x)
    (hs : ∑ i, x i = 7) (hl : 0.10 ≤ x 6) (hl' : x 6 ≤ 0.16)
    (h₆ : 0.553 ≤ x 5) (hd : spread x ≤ 0.194) :
    (∀ i ∈ (univ : Finset (Fin 7)).erase 6, 0.22 < x i) ∧
      (0.22 - x 6) * (∑ i ∈ (univ : Finset (Fin 7)).erase 6, 1 / (x i - 0.22)) ≤ 1 := by
  let I := (univ : Finset (Fin 7)).erase 6
  let F := fun z : ℝ => (z - 1) ^ 2 - 0.77 * (z - 1) + 0.451
  have hlow (i : Fin 7) (hi : i ∈ I) : 0.55 ≤ x i := by
    have hne := (mem_erase.mp hi).1
    exact (le_trans (by norm_num) h₆).trans (ha (show i ≤ 5 by omega))
  refine ⟨fun i hi => lt_of_lt_of_le (by norm_num) (hlow i hi), ?_⟩
  have hpoint (i : Fin 7) (hi : i ∈ I) :
      0.33 * (1 / (x i - 0.22)) ≤ F (x i) := by
    have hx := hlow i hi
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by linarith only [hx])]
    unfold F
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x i - 1.22))]
  have htotal : ∑ i, F (x i) ≤ 4.515 := by
    have hz : ∑ i, (x i - 1) = 0 := by rw [sum_sub_distrib, hs]; norm_num
    simp only [F, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, hz,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    unfold spread at hd
    linarith only [hd]
  rw [← add_sum_erase _ _ (mem_univ 6)] at htotal
  have hm := sum_le_sum hpoint
  rw [← Finset.mul_sum] at hm
  have hlast : 1.80 ≤ F (x 6) := by
    unfold F
    linarith only [hl', sq_nonneg (x 6 - 0.16)]
  have hb : (∑ i ∈ I, 1 / (x i - 0.22)) ≤ 8.3 := by
    unfold I at hm ⊢
    linarith only [hm, htotal, hlast]
  linarith only [hl, mul_le_mul_of_nonneg_left hb (show 0 ≤ 0.22 - x 6 by linarith only [hl'])]

/-- The lower threshold in (G13) whenever the quadratic mass is nonzero. -/
theorem self_g_thirteen_theta {u : 𝔼 → 𝔼} (_hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hl : 0.10 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) ≤ 0.16)
    (h₆ : 0.553 ≤ x 5) (_hX : x 0 ≤ 1.754) (hd : spread x ≤ 0.194)
    (_hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    let D := sixHarmonics u x
    D.q 2 ≠ 0 → 0.22 ≤ D.θ := by
  intro D hq
  obtain ⟨-, -, hsum⟩ := frame_weights hF hs
  have hm : 0.22 * degreeMass u 2 ≤ D.θ * degreeMass u 2 := by
    apply self_trace_mass hF hs ht
    exact self_trace_rayleigh hF.antitone fun _ =>
      g_thirteen_reciprocal hF.antitone hsum hl hl' h₆ hd
  have hpos : 0 < degreeMass u 2 := by
    refine (degreeMass_nonneg u 2).lt_of_ne fun he => hq ?_
    change degreeMass u 2 / (linkEnergy u - 6) = 0
    rw [← he, zero_div]
  exact le_of_mul_le_mul_right hm hpos

end HarmonicMap
