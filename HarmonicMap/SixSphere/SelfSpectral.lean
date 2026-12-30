module

public import HarmonicMap.SixSphere.SpectralOddTail
public import HarmonicMap.SixSphere.CubicCoupling

/-!
# The two spectral identities of III.1.4

The raw Parseval identities include degree one. Removing its mass contributes
`2 m / 9` and removing the pair of degrees one and three contributes `-P₃ / 9`.
In (S) the latter coefficient vanishes. In (S1) it recovers the cubic integral.
-/

open MeasureTheory Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

private theorem erase_one_summable {f : ℕ → ℝ} (hf : Summable f) (t : ℝ) :
    Summable (fun j => if j = 1 then 0 else f j / t) := by
  refine ((hf.hasSum.sub (hasSum_ite_eq 1 (f 1))).div_const t).summable.congr fun j => ?_
  by_cases hj : j = 1
  · subst j
    simp
  · simp [hj]

/-- The two Parseval identities preceding (S), with `x = (1 - s) / t` in the paper. -/
theorem self_spectral_parseval (hu : IsSmoothLink 6 k u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    HasSum D.q ((1 - D.s) / D.t) ∧
      HasSum (fun j => (sphericalEigenvalue 6 j - 6) * D.q j) 1 := by
  obtain ⟨h₀, hL, -, h₁, -⟩ := degreeMass_sums hu
  let t := linkEnergy u - 6
  constructor
  · refine ((h₀.sub (hasSum_ite_eq 1 (firstHarmonicMass u))).div_const t).congr_fun fun j => ?_
    by_cases hj : j = 1
    · subst j
      simp [sixHarmonics, h₁]
    · simp [sixHarmonics, t, hj]
  · have h := (hL.sub (h₀.mul_left 6)).div_const t
    rw [mul_one, div_self (sub_pos.mpr ht).ne'] at h
    refine h.congr_fun fun j => ?_
    by_cases hj : j = 1
    · subst j
      norm_num [sixHarmonics, sphericalEigenvalue]
    · simp only [sixHarmonics, ite_eq_right hj, t, sub_mul, mul_div_assoc, sub_div]

/-- Each series used in (S) and (S1) converges separately, including the series
of pairs with the quadratic weight `cDegree`. -/
theorem self_spectral_summable (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    let D := sixHarmonics u x
    Summable D.M ∧ Summable (fun j => sphericalEigenvalue 6 j * D.M j) ∧
    Summable D.N ∧ Summable (fun j => cDegree j * D.N j) := by
  obtain ⟨hM, hL, h₁, -, h₃⟩ := weighted_spectral_identities hu hharm hF hs
  have hN : Summable (weightedPair u) :=
    ((h₁.summable.sub hM).mul_left (1 / 2)).congr fun j => by ring
  have hC : Summable (fun j => cDegree j * weightedPair u j) := by
    refine ((h₃.summable.sub (hN.mul_left 324)).mul_left (1 / 16)).congr fun j => ?_
    simp only [sphericalEigenvalue, cDegree]
    push_cast
    ring
  let t := linkEnergy u - 6
  refine ⟨erase_one_summable hM t, ?_, erase_one_summable hN t, ?_⟩
  · refine (erase_one_summable hL t).congr fun j => ?_
    simp only [sixHarmonics, t, mul_ite, mul_zero, mul_div_assoc]
  · refine (erase_one_summable hC t).congr fun j => ?_
    simp only [sixHarmonics, t, mul_ite, mul_zero, mul_div_assoc]

/-- Pass a raw identity to the normalized coefficients, retaining the pair at degree one. -/
private theorem normalized_weighted_sum (hu : IsSmoothLink 6 k u)
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (A B : ℕ → ℝ) (C : ℝ)
    (h : HasSum (fun j => A j * weightedMass u j + B j * weightedPair u j) C) :
    HasSum (fun j => A j * (sixHarmonics u x).M j + B j * (sixHarmonics u x).N j)
      (C / (linkEnergy u - 6) + A 1 * (2 / 9 * (sixHarmonics u x).m)
        - B 1 * (weightedPair u 1 / (linkEnergy u - 6))) := by
  let t := linkEnergy u - 6
  have hm : (sixHarmonics u x).m = spread x * firstHarmonicMass u / t := by
    change spread x / (t / firstHarmonicMass u) = _
    rw [div_div_eq_mul_div]
  have h' := (h.sub (hasSum_ite_eq 1 (A 1 * weightedMass u 1 + B 1 * weightedPair u 1))).div_const t
  rw [show C / (linkEnergy u - 6) + A 1 * (2 / 9 * (sixHarmonics u x).m)
        - B 1 * (weightedPair u 1 / (linkEnergy u - 6))
      = (C - (A 1 * weightedMass u 1 + B 1 * weightedPair u 1)) / t by
    rw [hm, weightedMass_one hu hF hs]
    dsimp only [t]
    ring]
  refine h'.congr_fun fun j => ?_
  by_cases hj : j = 1
  · subst j
    simp [sixHarmonics]
  · simp [sixHarmonics, t, hj, add_div, mul_div_assoc]

/-- **III.1.4, (S).** Both identities in the singular frame. The same computation
applies to every target dimension. -/
theorem self_spectral_identities (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    let D := sixHarmonics u x
    D.m = (∑' j, (7 / 4 * sphericalEigenvalue 6 j - 6) * D.M j)
        + 3 / 2 * ∑' j, cDegree j * D.N j ∧
    D.kE = 9 / 2 * (∑' j, (sphericalEigenvalue 6 j - 6) * D.M j)
        + 5 * ∑' j, cDegree j * D.N j := by
  obtain ⟨-, -, h₁, h₂, h₃⟩ := weighted_spectral_identities hu hharm hF hs
  obtain ⟨hM, hL, -, hC⟩ := self_spectral_summable hu hharm hF hs
  let D := sixHarmonics u x
  constructor
  · have h := normalized_weighted_sum hu hF hs (fun j => 7 / 4 * sphericalEigenvalue 6 j - 6)
        (fun j => 3 / 2 * cDegree j) 0 (by
      have h := ((h₂.mul_left (7 / 4)).sub (h₁.mul_left 6)).sub (h₃.mul_left (1 / 8))
      convert h.congr_fun (g := fun j => (7 / 4 * sphericalEigenvalue 6 j - 6) * weightedMass u j
        + 3 / 2 * cDegree j * weightedPair u j) (fun j => by
          simp only [sphericalEigenvalue, cDegree]
          push_cast
          ring) using 1
      ring)
    have hA : Summable (fun j => (7 / 4 * sphericalEigenvalue 6 j - 6) * D.M j) :=
      ((hL.mul_left (7 / 4)).sub (hM.mul_left 6)).congr fun j => by ring
    have h' := (hA.hasSum.add (hC.hasSum.mul_left (3 / 2))).congr_fun
      (g := fun j => (7 / 4 * sphericalEigenvalue 6 j - 6) * D.M j
        + 3 / 2 * cDegree j * D.N j) fun j => by ring
    have h'' := h.unique h'
    norm_num [show sphericalEigenvalue 6 1 = 6 by norm_num [sphericalEigenvalue],
      show cDegree 1 = 0 by norm_num [cDegree]] at h''
    linarith only [h'']
  · let K := ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))
    have h := normalized_weighted_sum hu hF hs
        (fun j => 9 / 2 * (sphericalEigenvalue 6 j - 6)) (fun j => 5 * cDegree j) K (by
      have h := ((h₂.mul_left (9 / 2)).sub (h₁.mul_left 27)).sub (h₃.mul_left (1 / 4))
      convert h.congr_fun (g := fun j => 9 / 2 * (sphericalEigenvalue 6 j - 6) * weightedMass u j
        + 5 * cDegree j * weightedPair u j) (fun j => by
          simp only [sphericalEigenvalue, cDegree]
          push_cast
          ring) using 1
      dsimp only [K]
      ring)
    have hA : Summable (fun j => (sphericalEigenvalue 6 j - 6) * D.M j) :=
      (hL.sub (hM.mul_left 6)).congr fun j => by ring
    have h' := ((hA.hasSum.mul_left (9 / 2)).add (hC.hasSum.mul_left 5)).congr_fun
      (g := fun j => 9 / 2 * (sphericalEigenvalue 6 j - 6) * D.M j
        + 5 * cDegree j * D.N j) fun j => by ring
    have h'' := h.unique h'
    norm_num [show sphericalEigenvalue 6 1 = 6 by norm_num [sphericalEigenvalue],
      show cDegree 1 = 0 by norm_num [cDegree]] at h''
    exact h''

/-- **III.1.4, (S1).** The cubic term is `P₃ = 9 ∫ ζ u₁ · u₃ / t`.
The degree-three coefficients in the second line vanish separately. -/
theorem self_spectral_cubic (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    let D := sixHarmonics u x
    D.m - 0.3 * D.kE = (∑' j, (0.4 * sphericalEigenvalue 6 j + 2.1) * D.M j) ∧
    9 * (weightedPair u 1 / D.t) = 13 / 11 * D.m - 3 / 22 * D.kE
        + 13 / 44 * (∑' j, (sphericalEigenvalue 6 j - 24) * D.M j)
        + 9 / 22 * ∑' j, (cDegree j - 22) * D.N j := by
  let D := sixHarmonics u x
  let K := ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))
  have hL₁ : sphericalEigenvalue 6 1 = 6 := by norm_num [sphericalEigenvalue]
  constructor
  · have h := normalized_weighted_sum hu hF hs
        (fun j => 0.4 * sphericalEigenvalue 6 j + 2.1) (fun _ => 0) _
        ((weighted_spectral_Ra hu hharm hF hs).congr_fun fun j => by ring)
    simp only [zero_mul, add_zero, sub_zero, hL₁] at h
    rw [h.tsum_eq]
    change D.m - 0.3 * (K / D.t) = -(0.3 * K) / D.t + _ * (2 / 9 * D.m)
    ring
  · obtain ⟨hM, hL, hN, hC⟩ := self_spectral_summable hu hharm hF hs
    have hA : Summable (fun j => (sphericalEigenvalue 6 j - 24) * D.M j) :=
      (hL.sub (hM.mul_left 24)).congr fun j => by ring
    have hB : Summable (fun j => (cDegree j - 22) * D.N j) :=
      (hC.sub (hN.mul_left 22)).congr fun j => by ring
    have h := normalized_weighted_sum hu hF hs
        (fun j => 13 * (sphericalEigenvalue 6 j - 24)) (fun j => 18 * (cDegree j - 22)) _
        ((weighted_spectral_Rb hu hharm hF hs).congr_fun fun j => by ring)
    have h' := ((hA.hasSum.mul_left 13).add (hB.hasSum.mul_left 18)).congr_fun
      (g := fun j => 13 * (sphericalEigenvalue 6 j - 24) * D.M j
        + 18 * (cDegree j - 22) * D.N j) fun j => by ring
    have h'' := h.unique h'
    rw [hL₁, show cDegree 1 = 0 by norm_num [cDegree], mul_div_assoc 6,
      show K / (linkEnergy u - 6) = D.kE from rfl,
      show linkEnergy u - 6 = D.t from rfl] at h''
    linear_combination h'' / 44

/-- The odd part of the two series in the cubic formula (S1), starting at degree five. -/
theorem self_spectral_odd_tail (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    (-(13 / 44 * (x 0 - 1) * D.rOdd)) ≤
      ∑' i : ℕ, (13 / 44 * ((sphericalEigenvalue 6 (2 * i + 5) - 24) * D.M (2 * i + 5))
        + 9 / 22 * ((cDegree (2 * i + 5) - 22) * D.N (2 * i + 5))) := by
  intro D
  let t := linkEnergy u - 6
  have ht' : 0 < t := sub_pos.mpr ht
  have hr : D.rOdd =
      (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * degreeMass u (2 * i + 5)) / t := by
    rw [SixHarmonics.rOdd, ← tsum_div_const]
    refine tsum_congr fun i => ?_
    simp only [D, sixHarmonics, ite_eq_right (show 2 * i + 5 ≠ 1 by omega), mul_div_assoc, t]
  have h := div_le_div_of_nonneg_right (odd_tail_ge hu hharm hF hs)
    (show (0 : ℝ) ≤ 44 * t by positivity)
  rw [hr]
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · rw [div_mul_eq_div_div]
    ring
  · rw [← tsum_div_const]
    refine tsum_congr fun i => ?_
    rw [div_mul_eq_div_div]
    simp only [D, sixHarmonics, ite_eq_right (show 2 * i + 5 ≠ 1 by omega), t]
    ring

end HarmonicMap
