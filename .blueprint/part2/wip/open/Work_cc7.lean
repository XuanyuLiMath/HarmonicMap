module

public import P2.Work_cc6
public import HarmonicMap.Defs.SixSphereComparison

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- (Ra) `∑_j (0.4 λ_j + 2.1) M_j = -0.3 K`, with `K = ∫ |∇u|² ζ`. -/
theorem weighted_spectral_Ra (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    HasSum (fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * weightedMass u j)
      (-(0.3 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6)))) := by
  obtain ⟨-, -, hS1, hS2, hS3⟩ := weighted_spectral_identities hu hharm hF hs
  have h := (((hS2.mul_left 8).sub hS3).add (hS1.mul_left 42)).mul_left (1 / 20)
  have c := h.congr_fun (g := fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * weightedMass u j)
    fun j => by simp only [sphericalEigenvalue]; push_cast; ring
  rwa [show (1 / 20 : ℝ)
      * ((8 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))
        - 14 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6)))
        + 42 * 0)
      = -(0.3 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6)))
      from by ring] at c

/-- (Rb) `∑_j (13 (λ_j - 24) M_j + 18 (c_j - 22) N_j) = 6 K`, with `K = ∫ |∇u|² ζ`. -/
theorem weighted_spectral_Rb (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    HasSum (fun j => 13 * ((sphericalEigenvalue 6 j - 24) * weightedMass u j)
        + 18 * ((cDegree j - 22) * weightedPair u j))
      (6 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) := by
  obtain ⟨-, -, hS1, hS2, hS3⟩ := weighted_spectral_identities hu hharm hF hs
  have h := ((hS2.mul_left 13).sub (hS3.mul_left (1 / 2))).sub (hS1.mul_left 312)
  have c := h.congr_fun (g := fun j => 13 * ((sphericalEigenvalue 6 j - 24) * weightedMass u j)
      + 18 * ((cDegree j - 22) * weightedPair u j))
    fun j => by simp only [sphericalEigenvalue, cDegree]; push_cast; ring
  rwa [show (13 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))
        - 1 / 2 * (14 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))))
        - 312 * 0
      = 6 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6)) from by ring]
    at c

end HarmonicMap
