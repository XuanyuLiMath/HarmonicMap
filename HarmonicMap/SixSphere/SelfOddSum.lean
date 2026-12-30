module

public import HarmonicMap.SixSphere.SelfSpectral
public import HarmonicMap.SixSphere.SelfThird
public import HarmonicMap.SixSphere.DegreeCoupling
import HarmonicMap.SixSphere.EvenSums

/-!
# The odd upper bound in the first spectral identity

III.1.4 and III.1.7, `main.tex` lines 5094–5099 and 5912–5925. At
degree three the exact correction is retained until the use of (TC1).
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

private theorem odd_mass_term {j : ℕ} (hj : 5 ≤ j) {q M : ℝ} (hq : 0 ≤ q)
    (hM : M ≤ 2 * (j : ℝ) / (2 * j + 7) * q) :
    (0.4 * sphericalEigenvalue 6 j + 2.1) * M ≤
      5.4 * q + 0.4 * ((sphericalEigenvalue 6 j - 24) * q) := by
  have hj' : (5 : ℝ) ≤ j := by exact_mod_cast hj
  have he : sphericalEigenvalue 6 j = (j : ℝ) * (j + 5 : ℝ) := by
    unfold sphericalEigenvalue
    push_cast
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left hM (by positivity)).trans ?_
  have h := mul_nonneg (show (0 : ℝ) ≤ (j : ℝ) - 3 by linarith) hq
  have hc : (0.4 * ((j : ℝ) * (j + 5)) + 2.1) * (2 * j / (2 * (j : ℝ) + 7) * q) =
      5.4 * q + 0.4 * (((j : ℝ) * (j + 5) - 24) * q) -
        1.4 * ((j : ℝ) - 3) * q := by
    field_simp
    ring
  linarith only [hc, h]

/-- Upper bound for the odd sum of (S1), starting with the actual cubic term. -/
theorem self_odd_sum_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    let A := fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * D.M j
    (∑' i, A (2 * i + 3)) ≤ 5.4 * (∑' i, D.q (2 * i + 3)) +
      0.4 * D.rOdd - 11.7 * (6 / 13 * D.q 3 - D.M 3) := by
  intro D A
  let R := fun j => (sphericalEigenvalue 6 j - 24) * D.q j
  obtain ⟨hM, hL, -⟩ := self_spectral_summable hu hharm hF hs
  obtain ⟨hq, hlam⟩ := self_spectral_parseval (x := x) hu ht
  have hA : Summable A :=
    ((hL.mul_left 0.4).add (hM.mul_left 2.1)).congr fun j => by unfold A D; ring
  have hR : Summable R :=
    (hlam.summable.sub (hq.summable.mul_left 18)).congr fun j => by unfold R D; ring
  have tail {f : ℕ → ℝ} (hf : Summable f) : Summable fun i : ℕ => f (2 * i + 5) :=
    hf.comp_injective (i := fun i : ℕ => 2 * i + 5) (fun _ _ h => by simpa using h)
  have hq' := (tail hq.summable).mul_left 5.4
  have hr' := (tail hR).mul_left 0.4
  have h (j : ℕ) (hj : 5 ≤ j) : A j ≤ 5.4 * D.q j + 0.4 * R j := by
    refine odd_mass_term hj ?_ ((degree_coupling hu hF hs ht).2.1 j (by omega))
    rw [sixHarmonics_q (show j ≠ 1 by omega)]
    exact div_nonneg ((degreeMass_sums hu).2.2.2.2 _) (sub_pos.mpr ht).le
  have hb := (tail hA).tsum_le_tsum (fun i => h (2 * i + 5) (by omega)) (hq'.add hr')
  rw [hq'.tsum_add hr', tsum_mul_left, tsum_mul_left] at hb
  have step {f : ℕ → ℝ} (hf : Summable f) :
      (∑' i, f (2 * i + 3)) = f 3 + ∑' i, f (2 * i + 5) := by
    have ho : Summable fun i : ℕ => f (2 * i + 3) :=
      hf.comp_injective (i := fun i : ℕ => 2 * i + 3) (fun _ _ h => by simpa using h)
    rw [← ho.sum_add_tsum_nat_add 1, Finset.sum_range_one, mul_zero, zero_add]
    exact congrArg (f 3 + ·) (tsum_congr fun i => by
      rw [show 2 * (i + 1) + 3 = 2 * i + 5 by omega])
  have he : 5.4 * D.q 3 - A 3 = 11.7 * (6 / 13 * D.q 3 - D.M 3) := by
    unfold A
    rw [show sphericalEigenvalue 6 3 = 24 by norm_num [sphericalEigenvalue]]
    ring
  rw [step hA, step hq.summable, show D.rOdd = ∑' i, R (2 * i + 5) from rfl]
  linarith only [he, hb]

private theorem skip_zero_odd_term {f : ℕ → ℝ} (hf : Summable f) {j : ℕ} (hj : f j = 0) :
    (∑' i : ℕ, f (2 * i + j)) = ∑' i : ℕ, f (2 * i + (j + 2)) := by
  have ho : Summable fun i : ℕ => f (2 * i + j) :=
    hf.comp_injective (i := fun i : ℕ => 2 * i + j) (fun _ _ h => by simpa using h)
  rw [← ho.sum_add_tsum_nat_add 1, Finset.sum_range_one, mul_zero, zero_add, hj, zero_add]
  exact tsum_congr fun i => by rw [show 2 * (i + 1) + j = 2 * i + (j + 2) from by omega]

private theorem sum_even_odd_three {f : ℕ → ℝ} (hf : Summable f) (h1 : f 1 = 0) :
    (∑' j, f j) = (∑' i, f (2 * i)) + ∑' i, f (2 * i + 3) := by
  have he : Summable fun i : ℕ => f (2 * i) :=
    hf.comp_injective (i := fun i : ℕ => 2 * i) (fun _ _ h => by simpa using h)
  have ho : Summable fun i : ℕ => f (2 * i + 1) :=
    hf.comp_injective (i := fun i : ℕ => 2 * i + 1) (fun _ _ h => by simpa using h)
  rw [← tsum_even_add_odd he ho, skip_zero_odd_term hf h1]

/-- The even comparison in (GC) with the cubic correction retained. -/
private theorem odd_even_raw (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    let A := fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * D.M j
    D.m - 0.3 * D.kE ≤ (∑' i, A (2 * i)) + 5.4 * (∑' i, D.q (2 * i + 3)) +
      0.4 * D.rOdd - 11.7 * (6 / 13 * D.q 3 - D.M 3) := by
  intro D A
  obtain ⟨hM, hL, -⟩ := self_spectral_summable hu hharm hF hs
  have hA : Summable A :=
    ((hL.mul_left 0.4).add (hM.mul_left 2.1)).congr fun j => by unfold A D; ring
  have h1 : A 1 = 0 := by simp [A, D, sixHarmonics]
  have he : D.m - 0.3 * D.kE = ∑' j, A j := (self_spectral_cubic hu hharm hF hs).1
  rw [he, sum_even_odd_three hA h1, add_assoc, add_sub_assoc]
  exact add_le_add_right (self_odd_sum_le hu hharm hF hs ht) _

/-- The even comparison with the (TC1) surplus subtracted from the even sum,
so that the coefficient of the cubic pairing is unchanged in (GC). -/
theorem self_spectral_even_le_reserve (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    let A := fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * D.M j
    let C := 11.7 * (6 / 13 * D.q 3 - D.M 3)
    let B := 0.44 * (9 * weightedPair u 1 / (linkEnergy u - 6)) -
      0.308 * (1 - spreadGain x) * D.m
    D.m - 0.3 * D.kE ≤ ((∑' i, A (2 * i)) - (C - B)) + 5.4 * (∑' i, D.q (2 * i + 3)) +
      0.4 * D.rOdd - B := by
  intro D A C B
  refine (odd_even_raw hu hharm hF hs ht).trans_eq ?_
  change (∑' i, A (2 * i)) + 5.4 * (∑' i, D.q (2 * i + 3)) + 0.4 * D.rOdd - C = _
  ring

/-- The even comparison after applying (TC1). -/
theorem self_spectral_even_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    let A := fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * D.M j
    D.m - 0.3 * D.kE ≤ (∑' i, A (2 * i)) + 5.4 * (∑' i, D.q (2 * i + 3)) +
      0.4 * D.rOdd - (0.44 * (9 * weightedPair u 1 / (linkEnergy u - 6)) -
        0.308 * (1 - spreadGain x) * D.m) := by
  exact (odd_even_raw hu hharm hF hs ht).trans
    (sub_le_sub_left (self_third_estimates hu hF hs ht).2.2 _)

end HarmonicMap
