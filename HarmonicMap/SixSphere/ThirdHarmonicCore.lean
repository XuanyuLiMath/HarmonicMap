module

public import HarmonicMap.SixSphere.SpectralIdentities
public import HarmonicMap.SixSphere.SpectralOddTail
public import HarmonicMap.SixSphere.CubicCoupling
public import HarmonicMap.SixSphere.DegreeSums
public import HarmonicMap.SixSphere.DegreeCoupling
public import HarmonicMap.SixSphere.ThirdHarmonicScalar
public import HarmonicMap.SixSphere.EvenSums
public import HarmonicMap.SixSphere.CoreSeries

/-!
# The core third-harmonic comparison

The comparison inequality that precedes the estimate of the third harmonic (`main.tex` lines
3098–3118). Assembled from the weighted spectral identities, the degree-coupling bound and the
odd-tail reserve through the scalar collection step; the last term keeps the raw degree-one weighted
pair `weightedPair u 1`, which chapters II.3, II.5 and II.D then estimate differently.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- The comparison before the third-harmonic estimate (`main.tex` lines 3098–3118). -/
theorem third_harmonic_core (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    -0.66 + (1.16 - 0.02 * (sixHarmonics u x).z) * (sixHarmonics u x).m
        + 0.02 * spread x * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
        - (0.10 + 0.13 * (x 0 - 1)) * (sixHarmonics u x).rOdd + 0.36 * (sixHarmonics u x).deltaPhi
        + (∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6) * (sixHarmonics u x).q (2 * i)
          + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i)
              - 2.1) * (sixHarmonics u x).M (2 * i)
          + 0.18 * (cDegree (2 * i) - 22) * (sixHarmonics u x).N (2 * i)))
        + (11.7 * (6 / 13 * (sixHarmonics u x).q 3 - (sixHarmonics u x).M 3)
          - 3.96 * (weightedPair u 1 / (linkEnergy u - 6))) ≤ 0 := by
  obtain ⟨hx0, hxX, h7⟩ := frame_weights hF hs
  have htpos : (0 : ℝ) < linkEnergy u - 6 := by linarith
  have htne : (linkEnergy u - 6) ≠ 0 := ne_of_gt htpos
  set t := linkEnergy u - 6 with htdef
  obtain ⟨hsumWM, hsumLWM, -, -, -⟩ := weighted_spectral_identities hu hharm hF hs
  obtain ⟨hsumDM, hsumLDM, -, hDM1, hDMnn⟩ := degreeMass_sums hu
  have hRa := weighted_spectral_Ra hu hharm hF hs
  have hRb := weighted_spectral_Rb hu hharm hF hs
  have hodd := odd_tail_ge hu hharm hF hs
  have hM1 := weightedMass_one hu hF hs
  obtain ⟨-, hcoup, -, -, -⟩ := degree_coupling hu hF hs ht
  -- the eight scalar hypotheses of the collection step
  have hqs : Summable (fun j => degreeMass u j / t) := hsumDM.summable.div_const t
  have hq : HasSum (fun j => (sphericalEigenvalue 6 j - 6) * (degreeMass u j / t)) 1 := by
    have h := (hsumLDM.sub (hsumDM.mul_left 6)).div_const t
    rw [show (linkEnergy u - 6 * 1) / t = 1 from by rw [htdef]; field_simp] at h
    exact h.congr_fun fun j => by ring
  have ha : HasSum (fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * (weightedMass u j / t))
      (-(0.3 * (sixHarmonics u x).kE)) := by
    have h := hRa.div_const t
    rw [show (sixHarmonics u x).kE
        = (∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) / t from rfl]
    rw [show -(0.3 * ((∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) / t))
        = -(0.3 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) / t from
      by ring]
    exact h.congr_fun fun j => by ring
  have hb : HasSum (fun j => 13 * ((sphericalEigenvalue 6 j - 24) * (weightedMass u j / t))
      + 18 * ((cDegree j - 22) * (weightedPair u j / t))) (6 * (sixHarmonics u x).kE) := by
    have h := hRb.div_const t
    rw [show (sixHarmonics u x).kE
        = (∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) / t from rfl]
    rw [show 6 * ((∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) / t)
        = (6 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) / t from
      by ring]
    exact h.congr_fun fun j => by ring
  have hM : (weightedMass u 1 / t) = -(2 / 9 * ((sixHarmonics u x).m)) := by
    rw [hM1, show (sixHarmonics u x).m = firstHarmonicMass u * spread x / t from by
      change spread x / (sixHarmonics u x).z = _
      rw [show (sixHarmonics u x).z = t / firstHarmonicMass u from rfl]
      field_simp]
    field_simp
  have hQ : ∀ i : ℕ, weightedMass u (2 * i + 5) / t
      ≤ 2 * ((2 * i + 5 : ℕ) : ℝ) / (2 * ((2 * i + 5 : ℕ) : ℝ) + 7)
        * (degreeMass u (2 * i + 5) / t) :=
    fun i => by
      have h := hcoup (2 * i + 5) (by omega)
      rw [(sixHarmonics_MN (show (2 * i + 5 : ℕ) ≠ 1 by omega)).1,
        sixHarmonics_q (show (2 * i + 5 : ℕ) ≠ 1 by omega)] at h
      exact h
  have hq0 : ∀ j, 0 ≤ degreeMass u j / t := fun j => div_nonneg (hDMnn j) htpos.le
  have hT : -(13 * (x 0 - 1)
        * ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * (degreeMass u (2 * i + 5) / t))
      ≤ ∑' i : ℕ, (13 * ((sphericalEigenvalue 6 (2 * i + 5) - 24)
          * (weightedMass u (2 * i + 5) / t))
        + 18 * ((cDegree (2 * i + 5) - 22) * (weightedPair u (2 * i + 5) / t))) := by
    rw [show (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * (degreeMass u (2 * i + 5) / t))
        = (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * degreeMass u (2 * i + 5)) / t
        from by
      rw [← tsum_div_const]; exact tsum_congr fun i => by ring,
      show (∑' i : ℕ, (13 * ((sphericalEigenvalue 6 (2 * i + 5) - 24)
            * (weightedMass u (2 * i + 5) / t))
          + 18 * ((cDegree (2 * i + 5) - 22) * (weightedPair u (2 * i + 5) / t))))
        = (∑' i : ℕ, (13 * ((sphericalEigenvalue 6 (2 * i + 5) - 24) * weightedMass u (2 * i + 5))
            + 18 * ((cDegree (2 * i + 5) - 22) * weightedPair u (2 * i + 5)))) / t from by
        rw [← tsum_div_const]; exact tsum_congr fun i => by ring]
    rw [show -(13 * (x 0 - 1)
          * ((∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * degreeMass u (2 * i + 5)) / t))
        = -(13 * (x 0 - 1)
          * ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * degreeMass u (2 * i + 5)) / t from
      by ring]
    exact (div_le_div_iff_of_pos_right htpos).mpr hodd
  have hR5 := third_harmonic_scalar (X := x 0) hqs hq ha hb hM hQ hq0 hT
  -- translate the structure fields and the scalar identity
  have hq3 : (sixHarmonics u x).q 3 = degreeMass u 3 / t := sixHarmonics_q (by norm_num)
  have hM3 : (sixHarmonics u x).M 3 = weightedMass u 3 / t := (sixHarmonics_MN (by norm_num)).1
  have hrOdd : (sixHarmonics u x).rOdd
      = ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * (degreeMass u (2 * i + 5) / t) :=
    tsum_congr fun i => by rw [sixHarmonics_q (show (2 * i + 5 : ℕ) ≠ 1 by omega)]
  have heven : (∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6) * (sixHarmonics u x).q (2 * i)
        + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1)
            * (sixHarmonics u x).M (2 * i)
        + 0.18 * (cDegree (2 * i) - 22) * (sixHarmonics u x).N (2 * i)))
      = ∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6) * (degreeMass u (2 * i) / t)
        + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1)
            * (weightedMass u (2 * i) / t)
        + 0.18 * (cDegree (2 * i) - 22) * (weightedPair u (2 * i) / t)) :=
    tsum_congr fun i => by
      rw [sixHarmonics_q (show (2 * i : ℕ) ≠ 1 by omega),
        (sixHarmonics_MN (show (2 * i : ℕ) ≠ 1 by omega)).1,
        (sixHarmonics_MN (show (2 * i : ℕ) ≠ 1 by omega)).2]
  rw [hq3, hM3, hrOdd, heven]
  have hsc : -0.66 + (1.16 - 0.02 * (sixHarmonics u x).z) * (sixHarmonics u x).m
        + 0.02 * spread x * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
        + 0.36 * (sixHarmonics u x).deltaPhi
      = 1.52 * (sixHarmonics u x).m - 0.36 * (sixHarmonics u x).kE - 0.3 := by
    rw [show (sixHarmonics u x).z = t / firstHarmonicMass u from rfl,
      show (sixHarmonics u x).w = (1 - firstHarmonicMass u) / firstHarmonicMass u from rfl,
      show (sixHarmonics u x).m = firstHarmonicMass u * spread x / t from by
        change spread x / (sixHarmonics u x).z = _
        rw [show (sixHarmonics u x).z = t / firstHarmonicMass u from rfl]; field_simp,
      show (sixHarmonics u x).deltaPhi
        = 1 + (firstHarmonicMass u * spread x / t) / firstHarmonicMass u - (sixHarmonics u x).kE
        from by
          change 1 + (sixHarmonics u x).m / (sixHarmonics u x).s - (sixHarmonics u x).kE = _
          rw [show (sixHarmonics u x).s = firstHarmonicMass u from rfl,
            show (sixHarmonics u x).m = firstHarmonicMass u * spread x / t from by
              change spread x / (sixHarmonics u x).z = _
              rw [show (sixHarmonics u x).z = t / firstHarmonicMass u from rfl]; field_simp]]
    field_simp
    ring
  linarith [hR5, hsc]

end HarmonicMap
