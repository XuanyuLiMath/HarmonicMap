module

public import HarmonicMap.SixSphere.SelfInitialBounds
public import HarmonicMap.SixSphere.NormalizedFrame

/-!
# Improved singular value bounds in III.1.3

For `Z₀ ≤ 1.61`, the projection bounds (14) and energy splitting give the
two prefix bounds for the majorizing vector `(2.596, 2.254, 2.15, 0, …)`
after (21) in `main.tex` lines 4821–4823.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem self_improved_spread {x : Fin 7 → ℝ} (hx : Antitone x)
    (h0 : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (h1 : x 0 ≤ 2.596) (h2 : x 0 + x 1 ≤ 4.85) : spread x < 1.35 := by
  have h01 := hx (show (0 : Fin 7) ≤ 1 by decide)
  have h12 := hx (show (1 : Fin 7) ≤ 2 by decide)
  have tail : ∀ i : Fin 7, 2 ≤ i → x i ^ 2 ≤ x 2 * x i := fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hx hi) (h0 i)
  simp only [spread, Fin.sum_univ_seven] at hsum ⊢
  have h3 : x 0 + x 1 + x 2 ≤ 7 := by linarith only [hsum, h0 3, h0 4, h0 5, h0 6]
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2
      ≤ 2.596 * x 0 + 2.254 * x 1 + 2.15 * x 2 := by
    have h4 := mul_nonneg (sub_nonneg.mpr h01) (sub_nonneg.mpr h1)
    have h5 := mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr h2)
    have h6 := congrArg (fun t => x 2 * t) hsum
    linarith only [h4, h5, h6, tail 3 (by decide), tail 4 (by decide),
      tail 5 (by decide), tail 6 (by decide)]
  linarith only [hsum, h1, h2, h3, hsq]

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

/-- The improved bounds on the first two prefix sums of the normalized spectrum. -/
theorem self_improved_prefix (hu : IsStableLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hZ : (sixScalars u x).Z₀ ≤ 1.61) :
    x 0 < 2.596 ∧ x 0 + x 1 < 4.85 := by
  change (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2) / firstHarmonicMass u ≤ 1.61 at hZ
  rw [div_le_iff₀ hs] at hZ
  have hE : linkEnergy u ≤ 8.8175 * firstHarmonicMass u := by
    linarith only [hZ, (energy_splitting hu.toIsSmoothLink).2.1]
  have hA : ∀ i, ‖firstHarmonic u (e i)‖ ^ 2 = firstHarmonicMass u * x i := fun i => by
    rw [← real_inner_self_eq_norm_sq, hF.inner_firstHarmonic, ite_eq_left rfl]
  obtain ⟨-, p1, p2, -⟩ := projection_bounds le_rfl hu ht.le
  have h1 := p1 (e 0) (e.norm_eq_one 0)
  have h2 := p2 (e 0) (e 1) (e.norm_eq_one 0) (e.norm_eq_one 1) (e.inner_eq_zero (by decide))
  rw [hA] at h1
  rw [hA, hA] at h2
  constructor
  · refine lt_of_mul_lt_mul_left ?_ hs.le
    linarith only [h1, hE, hs]
  · refine lt_of_mul_lt_mul_left ?_ hs.le
    linarith only [h2, hE, hs]

/-- The improved range following (21) when `Z₀ ≤ 1.61`. -/
theorem self_improved_bounds (hu : IsStableLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hZ : (sixScalars u x).Z₀ ≤ 1.61) :
    x 0 < 2.6 ∧ spread x < 1.35 := by
  obtain ⟨-, hx, hsum⟩ := normalized_frame hF hs
  obtain ⟨h1, h2⟩ := self_improved_prefix hu hF hs ht hZ
  exact ⟨h1.trans (by norm_num), self_improved_spread hF.antitone hx hsum h1.le h2.le⟩

end HarmonicMap
