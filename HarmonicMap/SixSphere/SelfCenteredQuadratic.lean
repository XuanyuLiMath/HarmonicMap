module

public import HarmonicMap.SixSphere.SelfConcentration

/-!
# Quadratic concentration for six centered axes

For `main.tex` III.1.14, apply the trace test (TH) at `1 / 8`. On the
first six axes the reciprocal majorant has remainder
`(z - 0.45) * (z - 1.375) ^ 2` after clearing the denominator.
-/

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem centered_reciprocal {x : Fin 7 → ℝ} (hx : Antitone x)
    (hsum : ∑ i, x i = 7) (hd : spread x ≤ 0.30)
    (h₅ : 0.45 ≤ x 5) (h₆ : x 6 ≤ 0.20) (h₀ : 0 ≤ x 6) (hp : x 6 < 0.125) :
    (∀ i ∈ (Finset.univ : Finset (Fin 7)).erase 6, 0.125 < x i) ∧
      (0.125 - x 6) * (∑ i ∈ (Finset.univ : Finset (Fin 7)).erase 6,
        1 / (x i - 0.125)) ≤ 1 := by
  let I := (Finset.univ : Finset (Fin 7)).erase 6
  let F := fun z : ℝ => (z - 1) ^ 2 - 1.075 * (z - 1) + 0.66875
  have hlow (i : Fin 7) (hi : i ∈ I) : 0.45 ≤ x i := by
    have hne := (Finset.mem_erase.mp hi).1
    exact h₅.trans (hx (show i ≤ 5 by omega))
  refine ⟨fun i hi => lt_of_lt_of_le (by norm_num) (hlow i hi), ?_⟩
  have hpoint (i : Fin 7) (hi : i ∈ I) :
      0.5078125 * (1 / (x i - 0.125)) ≤ F (x i) := by
    have hi' := hlow i hi
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by linarith only [hi'])]
    unfold F
    linarith only [mul_nonneg (sub_nonneg.mpr hi') (sq_nonneg (x i - 1.375))]
  have htotal : ∑ i, F (x i) ≤ 6.78125 := by
    have hz : ∑ i, (x i - 1) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]
      norm_num
    simp only [F, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hz,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    unfold spread at hd
    linarith only [hd]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 6)] at htotal
  have hb := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum] at hb
  have hm : 0.5078125 * (∑ i ∈ I, 1 / (x i - 0.125)) ≤ 6.78125 - F (x 6) :=
    hb.trans (le_sub_iff_add_le'.mpr htotal)
  have hlast : (0.125 - x 6) * (6.78125 - F (x 6)) ≤ 0.5078125 := by
    unfold F
    linarith only [h₀, sq_nonneg (x 6), mul_nonneg (sq_nonneg (x 6)) (sub_nonneg.mpr h₆)]
  have h := (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hp.le)).trans hlast
  rw [mul_left_comm] at h
  exact le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) (by norm_num : (0 : ℝ) < 0.5078125)

/-- The strict threshold used for (J4) when the quadratic mass is nonzero. -/
theorem self_centered_quadratic {k : ℕ} {u : (𝔼 6) → 𝔼 k}
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hd : spread x ≤ 0.30) (h₅ : 0.45 ≤ x 5) (h₆ : x 6 ≤ 0.20) :
    let D := sixHarmonics u x
    D.q 2 ≠ 0 → 0.12 < D.θ := by
  intro D hq
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  have hm : 0.125 * degreeMass u 2 ≤ D.θ * degreeMass u 2 := by
    apply self_trace_mass hF hs ht
    exact self_trace_rayleigh hF.antitone
      (centered_reciprocal hF.antitone hsum hd h₅ h₆ (hx 6))
  have hpos : 0 < degreeMass u 2 := by
    refine (degreeMass_nonneg u 2).lt_of_ne fun he => hq ?_
    change degreeMass u 2 / (linkEnergy u - 6) = 0
    rw [← he, zero_div]
  exact lt_of_lt_of_le (by norm_num) (le_of_mul_le_mul_right hm hpos)

end HarmonicMap
