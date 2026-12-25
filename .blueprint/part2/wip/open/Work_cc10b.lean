module

public import P2.Work_cc10
public import P2.Work_cc7
public import P2.DegreeSums

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- C10. The odd tail reserve: `-13(X-1) ∑ (λ_j-24) q_j ≤ ∑ [13(λ_j-24) M_j + 18(c_j-22) N_j]` over
`j = 2i+5`. -/
theorem odd_tail_ge (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    -(13 * (x 0 - 1)
        * ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * degreeMass u (2 * i + 5))
      ≤ ∑' i : ℕ, (13 * ((sphericalEigenvalue 6 (2 * i + 5) - 24) * weightedMass u (2 * i + 5))
        + 18 * ((cDegree (2 * i + 5) - 22) * weightedPair u (2 * i + 5))) := by
  have hinj5 : Function.Injective (fun i : ℕ => 2 * i + 5) := fun a b h => by simpa using h
  obtain ⟨hsumWM, hsumLWM, -, -, -⟩ := weighted_spectral_identities hu hharm hF hs
  obtain ⟨hsumDM, hsumLDM, -, -, -⟩ := degreeMass_sums hu
  have sDM := hsumDM.summable.comp_injective hinj5
  have sLDM := hsumLDM.summable.comp_injective hinj5
  have sWM := hsumWM.comp_injective hinj5
  have sLWM := hsumLWM.comp_injective hinj5
  have sRb := (weighted_spectral_Rb hu hharm hF hs).summable.comp_injective hinj5
  have sdm1 : Summable (fun i => (sphericalEigenvalue 6 (2 * i + 5) - 24)
      * degreeMass u (2 * i + 5)) :=
    (sLDM.sub (sDM.mul_left 24)).congr fun i => by simp only [Function.comp_apply]; ring
  have swm1 : Summable (fun i => (sphericalEigenvalue 6 (2 * i + 5) - 24)
      * weightedMass u (2 * i + 5)) :=
    (sLWM.sub (sWM.mul_left 24)).congr fun i => by simp only [Function.comp_apply]; ring
  have sRb' : Summable (fun i => 13 * ((sphericalEigenvalue 6 (2 * i + 5) - 24)
        * weightedMass u (2 * i + 5))
      + 18 * ((cDegree (2 * i + 5) - 22) * weightedPair u (2 * i + 5))) :=
    sRb.congr fun i => by simp only [Function.comp_apply]
  have hf : Summable (fun i => 13 * (sphericalEigenvalue 6 (2 * i + 5) - 24)
      * ((x 0 - 1) * degreeMass u (2 * i + 5) + weightedMass u (2 * i + 5))) :=
    ((sdm1.mul_left (13 * (x 0 - 1))).add (swm1.mul_left 13)).congr fun i => by ring
  have hfg : Summable (fun i => (13 * (sphericalEigenvalue 6 (2 * i + 5) - 24)
        * ((x 0 - 1) * degreeMass u (2 * i + 5) + weightedMass u (2 * i + 5)))
      + 18 * (cDegree (2 * i + 5) - 22) * weightedPair u (2 * i + 5)) :=
    ((sdm1.mul_left (13 * (x 0 - 1))).add sRb').congr fun i => by ring
  have hmain := tsum_nonneg_of_shifted_sums (odd_tail_pointwise hF hs) hf hfg
  rw [show (fun i => (13 * (sphericalEigenvalue 6 (2 * i + 5) - 24)
        * ((x 0 - 1) * degreeMass u (2 * i + 5) + weightedMass u (2 * i + 5)))
      + 18 * (cDegree (2 * i + 5) - 22) * weightedPair u (2 * i + 5))
      = fun i => 13 * (x 0 - 1) * ((sphericalEigenvalue 6 (2 * i + 5) - 24)
          * degreeMass u (2 * i + 5))
        + (13 * ((sphericalEigenvalue 6 (2 * i + 5) - 24) * weightedMass u (2 * i + 5))
          + 18 * ((cDegree (2 * i + 5) - 22) * weightedPair u (2 * i + 5))) from
    funext fun i => by ring,
    (sdm1.mul_left (13 * (x 0 - 1))).tsum_add sRb', tsum_mul_left] at hmain
  linarith [hmain]

end HarmonicMap
