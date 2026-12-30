module

public import HarmonicMap.SixSphere.CoreSeries
public import HarmonicMap.SixSphere.SelfSpectral

/-!
# Collecting the even degrees in the self-map comparison

III.1.7, `main.tex` lines 6005–6119. This is the version of Part II's
`core_series` with the additional cubic multiplier. Separate the terms of
degree zero and two before majorizing any of the higher harmonics.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}
  {x : Fin 7 → ℝ}

/-- The identity before (MC), (QC), (HC) and (AC). All four scalar
coefficients are free and the paired series starts at degree two. -/
theorem self_even_series (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (G H L J γ : ℝ) :
    let D := sixHarmonics u x
    let Q := 0.44 + 2 * γ
    let W := 52.5 * L + 16 * G + 135 / 11 * Q
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + (0.3 + γ) * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L * (contractionCost u j / D.t)
    D.t * (∑' i : ℕ, ((0.3 + γ) * (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i)
      + (13 / 44 * Q * (sphericalEigenvalue 6 (2 * i) - 24)
         - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) * D.M (2 * i)
      + 9 / 22 * Q * (cDegree (2 * i) - 22) * D.N (2 * i)))
      + L * (∑' i : ℕ, ((36.25 + 100 / nuDegree (2 * i)) * degreeMass u (2 * i)
        - (36.25 + 12.5 / nuDegree (2 * i)) * weightedMass u (2 * i)
        - 5 * contractionCost u (2 * i) - 52.5 * weightedPair u (2 * i)))
      + (8 * G + J) * (∑' i : ℕ, (degreeMass u (2 * i) - weightedMass u (2 * i)
        - 2 * weightedPair u (2 * i)))
      + H * (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i) - 24) * degreeMass u (2 * i))
    = ((-24 * H - 6 * (0.3 + γ) + 8 * G + J + 61.25 * L) * ‖sphereAverage u‖ ^ 2
        - 35 * L * ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
            ∂(sphereMeasure (𝔼 6)))
      + ((-10 * H + 8 * (0.3 + γ) + 8 * G + J + L * (36.25 + 100 / 18)) * degreeMass u 2
        - (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18)) * weightedMass u 2
        - 5 * L * contractionCost u 2)
      + -((W + 2 * J) * weightedPair u 0)
      + D.t * (∑' i : ℕ, tail (2 * i + 4)) + D.t * ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2) := by
  intro D Q W A tail
  have hx := (frame_weights hF hs).1 0
  have ht0 : D.t ≠ 0 := (sub_pos.mpr ht).ne'
  obtain ⟨-, -, hn0, -, -⟩ := degreeMass_sums hu
  obtain ⟨hM0, -, hC0⟩ := weighted_degree_zero hu hF hs
  have hl : ∀ i : ℕ, 0 ≤ sphericalEigenvalue 6 (2 * i) := fun i => by
    rw [sphericalEigenvalue]; push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hν : ∀ i : ℕ, 0 ≤ 1 / nuDegree (2 * i) ∧ 1 / nuDegree (2 * i) ≤ 1 := fun i => by
    have h1 : 1 ≤ nuDegree (2 * i) := by
      rw [nuDegree]; push_cast
      nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    exact ⟨by positivity, (div_le_one (by linarith)).mpr h1⟩
  have bound := fun (w : ℕ → ℝ) (C : ℝ) hw =>
    summable_even_weight hu hF hs hx (w := w) (C := C) hw
  have w4 := (bound (fun i => 36.25 + 100 / nuDegree (2 * i)) 200 fun i => by
    have h1 : 100 / nuDegree (2 * i) = 100 * (1 / nuDegree (2 * i)) := by ring
    rw [h1, abs_le]; constructor <;> linarith [hl i, (hν i).1, (hν i).2]).1
  have w5 := (bound (fun i => 36.25 + 12.5 / nuDegree (2 * i)) 200 fun i => by
    have h1 : 12.5 / nuDegree (2 * i) = 12.5 * (1 / nuDegree (2 * i)) := by ring
    rw [h1, abs_le]; constructor <;> linarith [hl i, (hν i).1, (hν i).2]).2.1
  have w6 := bound (fun _ => 1) 1 fun i => by rw [abs_one]; linarith [hl i]
  simp only [one_mul] at w6
  have w7 := (bound (fun i => sphericalEigenvalue 6 (2 * i) - 24) 30 fun i => by
    rw [abs_le]; constructor <;> linarith [hl i]).1
  have he : Function.Injective (fun i : ℕ => 2 * i) := fun _ _ h => by simpa using h
  obtain ⟨hM, hL, hN, hC⟩ := self_spectral_summable hu hharm hF hs
  have hq := (self_spectral_parseval (x := x) hu ht).2.summable
  have s1 : Summable fun i : ℕ => D.t * ((0.3 + γ) * (sphericalEigenvalue 6 (2 * i) - 6)
        * D.q (2 * i) + (13 / 44 * Q * (sphericalEigenvalue 6 (2 * i) - 24)
        - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) * D.M (2 * i)
        + 9 / 22 * Q * (cDegree (2 * i) - 22) * D.N (2 * i)) := by
    have hm := (hL.mul_left (13 / 44 * Q - 0.4)).sub (hM.mul_left (13 / 44 * Q * 24 + 2.1))
    have hn := (hC.sub (hN.mul_left 22)).mul_left (9 / 22 * Q)
    refine (((((hq.mul_left (0.3 + γ)).add hm).add hn).comp_injective he).mul_left D.t).congr
      fun i => ?_
    simp only [Function.comp_apply, D]
    ring
  have s2 : Summable fun i : ℕ => (36.25 + 100 / nuDegree (2 * i)) * degreeMass u (2 * i)
      - (36.25 + 12.5 / nuDegree (2 * i)) * weightedMass u (2 * i)
      - 5 * contractionCost u (2 * i) - 52.5 * weightedPair u (2 * i) :=
    ((w4.sub w5).sub ((summable_contractionCost hu hharm hF hs ht hx).mul_left 5)).sub
      (w6.2.2.mul_left 52.5)
  have s3 : Summable fun i : ℕ => degreeMass u (2 * i) - weightedMass u (2 * i)
      - 2 * weightedPair u (2 * i) := (w6.1.sub w6.2.1).sub (w6.2.2.mul_left 2)
  have s5 : Summable fun i : ℕ => D.t * (A (2 * i) * D.N (2 * i)) := by
    have hn := (hC.mul_left (9 / 22 * Q)).sub (hN.mul_left (9 * Q + 16 * G + 52.5 * L + 2 * J))
    refine ((hn.comp_injective he).mul_left D.t).congr fun i => ?_
    simp only [Function.comp_apply, D, A]
    ring
  have hqj : ∀ i : ℕ, D.t * D.q (2 * i) = degreeMass u (2 * i) ∧
      D.t * D.M (2 * i) = weightedMass u (2 * i) ∧
      D.t * D.N (2 * i) = weightedPair u (2 * i) := fun i => by
    have h1 : 2 * i ≠ 1 := by omega
    dsimp only [D]
    rw [sixHarmonics_q h1, (sixHarmonics_MN h1).1, (sixHarmonics_MN h1).2]
    exact ⟨mul_div_cancel₀ _ ht0, mul_div_cancel₀ _ ht0, mul_div_cancel₀ _ ht0⟩
  have h := tsum_split_degrees s1 s2 s3 w7 s5 (c₂ := L) (c₃ := 8 * G + J) (c₄ := H)
    (g := fun i => D.t * tail (2 * i)) fun i => by
    obtain ⟨q1, q2, q3⟩ := hqj i
    have c1 : D.t * (contractionCost u (2 * i) / D.t) = contractionCost u (2 * i) :=
      mul_div_cancel₀ _ ht0
    dsimp only [tail, A]
    linear_combination (-H * (sphericalEigenvalue 6 (2 * i) - 24)
      - L * (36.25 + 100 / nuDegree (2 * i)) - (8 * G + J)) * q1
      + (L * (36.25 + 12.5 / nuDegree (2 * i)) + 8 * G + J) * q2
      + (52.5 * L + 2 * (8 * G + J)) * q3 + 5 * L * c1
  have e4 : ∀ i : ℕ, 2 * (i + 2) = 2 * i + 4 := fun i => by ring
  have e5 : ∀ i : ℕ, 2 * (i + 1) = 2 * i + 2 := fun i => by ring
  simp only [e4, e5, mul_zero, tsum_mul_left] at h
  have hzero : D.t * tail 0 =
      (-24 * H - 6 * (0.3 + γ) + 8 * G + J + 61.25 * L) * ‖sphereAverage u‖ ^ 2
        - 35 * L * ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
            ∂(sphereMeasure (𝔼 6)) := by
    obtain ⟨h₁, h₂, -⟩ := hqj 0
    simp only [mul_zero, hM0, hn0] at h₁ h₂
    have h₃ := mul_div_cancel₀ (contractionCost u 0) ht0
    rw [hC0] at h₃
    dsimp only [tail]
    rw [hC0, show nuDegree 0 = 4 by norm_num [nuDegree],
      show sphericalEigenvalue 6 0 = 0 by norm_num [sphericalEigenvalue]]
    linear_combination (-24 * H - 6 * (0.3 + γ) + 8 * G + J + 61.25 * L) * h₁
      - (2.1 + 13 / 44 * Q * 24 + 8 * G + J + L * (36.25 + 12.5 / 4)) * h₂ - 5 * L * h₃
  have htwo : D.t * tail 2 =
      (-10 * H + 8 * (0.3 + γ) + 8 * G + J + L * (36.25 + 100 / 18)) * degreeMass u 2
      - (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18)) * weightedMass u 2
      - 5 * L * contractionCost u 2 := by
    obtain ⟨h₁, h₂, -⟩ := hqj 1
    simp only [mul_one] at h₁ h₂
    have h₃ := mul_div_cancel₀ (contractionCost u 2) ht0
    dsimp only [tail, Q]
    rw [show nuDegree 2 = 18 by norm_num [nuDegree],
      show sphericalEigenvalue 6 2 = 14 by norm_num [sphericalEigenvalue]]
    linear_combination (-10 * H + 8 * (0.3 + γ) + 8 * G + J + L * (36.25 + 100 / 18)) * h₁
      - (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18)) * h₂ - 5 * L * h₃
  have hpair : D.t * (A 0 * D.N 0) = -((W + 2 * J) * weightedPair u 0) := by
    have h₀ := (hqj 0).2.2
    rw [mul_zero] at h₀
    dsimp only [A, W]
    rw [show cDegree 0 = -8 by norm_num [cDegree]]
    linear_combination (9 / 22 * Q * (-8 - 22) - 16 * G - 52.5 * L - 2 * J) * h₀
  rw [hzero, htwo, hpair] at h
  exact h

end HarmonicMap
