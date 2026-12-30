module

public import HarmonicMap.SixSphere.SelfShortRange

/-!
# The range after (G3)

III.1.9, `main.tex` lines 6760–6767. Keep the two mean bounds separate
when applying (21) and the one-axis estimate (14).
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The mass, largest axis, and energy bounds for the sixth comparison. -/
theorem self_sixth_range {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hz : (sixHarmonics u x).z < 0.665) (he : (sixHarmonics u x).eStar < 0.065)
    (he' : 0.58 ≤ (sixHarmonics u x).z → (sixHarmonics u x).eStar < 0.023) :
    let D := sixHarmonics u x
    D.w < 0.139 ∧ 0.877 < D.s ∧ x 0 < 2.19 ∧ D.Z₀ < 0.807 ∧ linkEnergy u < 6.94 := by
  intro D
  have hs0 : 0 < D.s := hs
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hz0 : 0 < D.z := div_pos ht0 hs0
  have hw := (coupled_sixHarmonics hu.toIsSmoothLink hF hs ht ((frame_facts hF hs).1 0)).w_le
  have hZ : D.Z₀ = D.z * (1 + 6 * D.eStar) := by
    change (D.t + 6 * D.B) / D.s = D.t / D.s * (1 + 6 * (D.B / D.t))
    field_simp
  have hX : x 0 < 0.2943 * (6 + 6 * D.w + D.z) := by
    have hp := (projection_bounds le_rfl hu ht.le).2.1 (e 0) (e.norm_eq_one 0)
    rw [← real_inner_self_eq_norm_sq, hF.inner_firstHarmonic, ite_eq_left rfl] at hp
    have hE : 6 + 6 * D.w + D.z = linkEnergy u / D.s := by
      change 6 + 6 * ((1 - D.s) / D.s) + (linkEnergy u - 6) / D.s = _
      field_simp
      ring
    rw [hE, ← mul_div_assoc, lt_div_iff₀ hs0, mul_comm (x 0)]
    exact hp
  have h : D.w < 0.139 ∧ x 0 < 2.19 ∧ D.Z₀ < 0.807 := by
    rcases lt_or_ge D.z 0.58 with hlo | hhi
    · have hze := mul_lt_mul_of_pos_left he hz0
      refine ⟨?_, ?_, ?_⟩ <;> linarith only [hw, hX, hZ, hlo, hze]
    · have hze := mul_lt_mul_of_pos_left (he' hhi) hz0
      refine ⟨?_, ?_, ?_⟩ <;> linarith only [hw, hX, hZ, hz, hze]
  refine ⟨h.1, ?_, h.2.1, h.2.2, ?_⟩
  · linarith only [(div_lt_iff₀ hs0).mp h.1]
  · obtain ⟨hsum, -, -, h₁, hn⟩ := degreeMass_sums hu.toIsSmoothLink
    have h1 : D.s ≤ 1 := h₁.ge.trans (le_hasSum hsum 1 fun j _ => hn j)
    have ht' : linkEnergy u - 6 < 0.665 * D.s := (div_lt_iff₀ hs0).mp hz
    linarith only [ht', h1]

end HarmonicMap
