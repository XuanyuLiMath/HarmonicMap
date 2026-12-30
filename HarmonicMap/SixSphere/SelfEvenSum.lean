module

public import HarmonicMap.SixSphere.SelfSpectral

/-!
# Even and odd contributions to (GC)

In III.1.7 the second line of (S1) eliminates the cubic pair. Its odd sum
starts at degree five. The odd mass in the first line starts at degree three,
where the Parseval weight is exactly eighteen.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- Stated once for its uses here and in `SelfOddSum`. -/
theorem self_skip_zero_odd_term {f : ℕ → ℝ} (hf : Summable f) {j : ℕ} (hj : f j = 0) :
    (∑' i : ℕ, f (2 * i + j)) = ∑' i : ℕ, f (2 * i + (j + 2)) := by
  have ho : Summable fun i : ℕ => f (2 * i + j) :=
    hf.comp_injective (i := fun i : ℕ => 2 * i + j) (fun _ _ h => by simpa using h)
  rw [← ho.sum_add_tsum_nat_add 1, Finset.sum_range_one, mul_zero, zero_add, hj, zero_add]
  exact tsum_congr fun i => by rw [show 2 * (i + 1) + j = 2 * i + (j + 2) from by omega]

/-- Stated once for its uses here and in `SelfOddSum`. -/
theorem self_sum_even_odd_three {f : ℕ → ℝ} (hf : Summable f) (h1 : f 1 = 0) :
    (∑' j, f j) = (∑' i, f (2 * i)) + ∑' i, f (2 * i + 3) := by
  have he : Summable fun i : ℕ => f (2 * i) :=
    hf.comp_injective (i := fun i : ℕ => 2 * i) (fun _ _ h => by simpa using h)
  have ho : Summable fun i : ℕ => f (2 * i + 1) :=
    hf.comp_injective (i := fun i : ℕ => 2 * i + 1) (fun _ _ h => by simpa using h)
  rw [← tsum_even_add_odd he ho, self_skip_zero_odd_term hf h1]

/-- The lower bound for `P₃` used in III.1.7, (GC). Both coefficients at degree
three vanish, so the bound for the odd tail applies to the whole odd contribution. -/
theorem self_cubic_even_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    13 / 11 * D.m - 3 / 22 * D.kE +
      (∑' i : ℕ, (13 / 44 * ((sphericalEigenvalue 6 (2 * i) - 24) * D.M (2 * i))
        + 9 / 22 * ((cDegree (2 * i) - 22) * D.N (2 * i)))) -
      13 / 44 * (x 0 - 1) * D.rOdd ≤ 9 * weightedPair u 1 / (linkEnergy u - 6) := by
  intro D
  obtain ⟨hM, hL, hN, hC⟩ := self_spectral_summable hu hharm hF hs
  let A := fun j => (sphericalEigenvalue 6 j - 24) * D.M j
  let B := fun j => (cDegree j - 22) * D.N j
  let F := fun j => 13 / 44 * A j + 9 / 22 * B j
  have ha : Summable A := (hL.sub (hM.mul_left 24)).congr fun j => by dsimp only [A]; ring
  have hb : Summable B := (hC.sub (hN.mul_left 22)).congr fun j => by dsimp only [B]; ring
  have hf : Summable F := (ha.mul_left (13 / 44)).add (hb.mul_left (9 / 22))
  have h1 : F 1 = 0 := by simp [F, A, B, D, sixHarmonics]
  have h3 : F 3 = 0 := by norm_num [F, A, B, sphericalEigenvalue, cDegree]
  have hp : 9 * weightedPair u 1 / (linkEnergy u - 6) =
      13 / 11 * D.m - 3 / 22 * D.kE + ∑' j, F j := by
    rw [mul_div_assoc, show linkEnergy u - 6 = D.t from rfl,
      (self_spectral_cubic hu hharm hF hs).2]
    unfold F
    rw [(ha.mul_left (13 / 44)).tsum_add (hb.mul_left (9 / 22)), tsum_mul_left, tsum_mul_left,
      add_assoc]
  rw [hp, self_sum_even_odd_three hf h1, self_skip_zero_odd_term hf h3, ← add_assoc, sub_eq_add_neg]
  exact add_le_add_right (self_spectral_odd_tail hu hharm hF hs ht) _

/-- Parseval in the form needed to replace eighteen times the odd mass in (GC). -/
theorem self_odd_mass_eq (hu : IsSmoothLink 6 k u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    18 * (∑' i : ℕ, D.q (2 * i + 3)) = 1 - D.rOdd -
      ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i) := by
  intro D
  obtain ⟨hq, hL⟩ := self_spectral_parseval (x := x) hu ht
  let F := fun j => (sphericalEigenvalue 6 j - 6) * D.q j
  let R := fun j => (sphericalEigenvalue 6 j - 24) * D.q j
  have hf : Summable F := hL.summable
  have hr : Summable R :=
    (hf.sub (hq.summable.mul_left 18)).congr fun j => by dsimp only [F, R]; ring
  have h1 : F 1 = 0 := by norm_num [F, sphericalEigenvalue]
  have h3 : R 3 = 0 := by norm_num [R, sphericalEigenvalue]
  have hinj : Function.Injective (fun i : ℕ => 2 * i + 3) := fun _ _ h => by simpa using h
  have hr3 : Summable fun i : ℕ => R (2 * i + 3) := hr.comp_injective hinj
  have hq3 : Summable fun i : ℕ => D.q (2 * i + 3) := hq.summable.comp_injective hinj
  have hodd : (∑' i : ℕ, F (2 * i + 3)) = D.rOdd + 18 * ∑' i : ℕ, D.q (2 * i + 3) := by
    rw [show D.rOdd = (∑' i : ℕ, R (2 * i + 3)) from (self_skip_zero_odd_term hr h3).symm,
      ← hq3.tsum_mul_left 18, ← hr3.tsum_add (hq3.mul_left 18)]
    exact tsum_congr fun i => by dsimp only [F, R]; ring
  have h : (∑' j, F j) = 1 := hL.tsum_eq
  rw [self_sum_even_odd_three hf h1, hodd] at h
  linear_combination h

/-- The contribution discarded when replacing `18 γ q₃` by the full odd mass
in III.1.7 is nonnegative for `γ ≥ 0`. -/
theorem self_q_three_le_odd_mass (hu : IsSmoothLink 6 k u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    D.q 3 ≤ ∑' i : ℕ, D.q (2 * i + 3) := by
  intro D
  have hq := (self_spectral_parseval (x := x) hu ht).1.summable
  have hq3 : Summable fun i : ℕ => D.q (2 * i + 3) :=
    hq.comp_injective (i := fun i : ℕ => 2 * i + 3) (fun _ _ h => by simpa using h)
  refine le_hasSum hq3.hasSum 0 fun i _ => ?_
  simp only [D, sixHarmonics, ite_eq_right (show 2 * i + 3 ≠ 1 by omega)]
  exact div_nonneg ((degreeMass_sums hu).2.2.2.2 _) (sub_pos.mpr ht).le

end HarmonicMap
