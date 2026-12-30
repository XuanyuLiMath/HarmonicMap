module

public import HarmonicMap.SixSphere.SelfEvenCoeffs
public import HarmonicMap.SixSphere.SelfSeries
public import HarmonicMap.SixSphere.SelfMeanCoeff
public import HarmonicMap.SixSphere.MeanCoupling
public import HarmonicMap.SixSphere.TestWedge

/-!
# The even and mean contributions before absorbing the remaining costs

III.1.7, `main.tex` lines 5970–6119. Keep the contraction, the centered
mean and the odd reserve visible. Both sides are in units of `t` times (GC).
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- Combine (AP), (PE), (PD), (MC) and (QC) before paying for (FC) and
the mixed mean terms. The even diagonal tail is kept in its exact form. -/
theorem self_even_collection {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (ht' : linkEnergy u - 6 < 1.8)
    {β L G J D' b₄ : ℝ} (hβ : 0 ≤ β) (hG : 0 ≤ G) (hL : 0 ≤ L) (hJ : 2.5 * L ≤ J)
    (hD : D' ≤ (110 * L + 5 * J) / 7)
    (hem : 14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + b₄ * spread x * (sixHarmonics u x).U)
    (a c H γ : ℝ) :
    let s := firstHarmonicMass u
    let t := linkEnergy u - 6
    let V := normalizedHarmonic u
    let v := sphereAverage u
    let B := ‖v‖ ^ 2
    let F := ∫ ξ, ⟪V ξ, v⟫ ^ 2 ∂(sphereMeasure 𝔼)
    let Y := ∫ ξ, ⟪u ξ, v⟫ ^ 2 ∂(sphereMeasure 𝔼)
    let j := ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, V ξ⟫ ∂(sphereMeasure 𝔼)
    let p := 13.5 - 4 * t
    let d₀ := 13.5 * s / p
    let MR := 2 * c * (37.5 * d₀ * B - 31.25 * a * √s * j)
      - c ^ 2 * (6.25 * (B + 5 * Y - 225 * B ^ 2 / p))
    let w := (1 - s) / s
    let z := t / s
    let eStar := B / t
    let g := t / (1 - 8 * t / 27)
    let Lc := 62.5 * β * a * c
    let mc := -24 * H - 6 * (0.3 + γ) + 61.25 * L - 6 * G
      + 6.25 * β * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
        - 6 * c ^ 2 * w + 50 / 3 * c ^ 2 * z * eStar * (1 + 8 * g / 27))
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
    let S := (∑' i : ℕ, ((0.3 + γ) * (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i)
      + (13 / 44 * Q * (sphericalEigenvalue 6 (2 * i) - 24)
         - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) * D.M (2 * i)
      + 9 / 22 * Q * (cDegree (2 * i) - 22) * D.N (2 * i)))
    let QC := 8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9 + 4 / 3 * ((110 * L + 5 * J) / 7 - D')) * D.θ
    let I := angularDefect u x + 18 * cubicTail u
    let P := firstHarmonicMass (evenContraction u)
    let P' := evenContractionMass u - P
    mc * B - (Lc * (j / √s - B) + 28 * G * lengthMean x * ⟪v, weightedEvenMean u⟫
        + W * weightedPair u 0)
      + (G * I - 26.25 * L * evenContractionMass u - J * P'
        - (31.25 * β * c ^ 2 + 35 * L) * F - D' * loweredMass u 2)
      + QC * (t * D.q 2) - G * b₄ * spread x * (t * D.U)
      + t * (∑' i, tail (2 * i + 4)) + t * (∑' i, A (2 * i + 2) * D.N (2 * i + 2))
      + H * (t * D.rOdd)
    ≤ G * (t * D.deltaPhi) + H * (t * (1 - 18 * (D.w / D.z))) + t * S
      + L * ((31.25 * evenWedgeMass u + 0.8 * currentDefect u) / s)
      + J * (wedgeDefect u / (18 * s)) + β * (MR / s) := by
  intro s t V v B F Y j p d₀ MR w z eStar g Lc mc D Q W A tail S QC I P P'
  have ht0 : 0 < t := sub_pos.mpr ht
  have hx := (frame_weights hF hs).1 0
  obtain ⟨hA, -, -, -⟩ := angular_energy_estimates hu hharm hF hs ht
  obtain ⟨-, -, hPE, -, -, -, -, -, hPD⟩ := exterior_product_estimates hu hharm hF hs ht
  obtain ⟨h₁, h₂⟩ := even_length_integrals hu hF hs ht hx
  rw [h₁] at hA h₂
  rw [h₂, ← sub_add_eq_sub_sub _ (loweredWedgeMass u) (loweredMass u 2)] at hPD
  obtain ⟨-, hμ, hμ'⟩ := lengthMean_mem hF hs
  have hj : 0 ≤ J := by linarith only [hJ, hL]
  have hv : ‖∫ ξ, ‖normalizedHarmonic u ξ‖ • evenPart u ξ ∂(sphereMeasure 𝔼)‖ ^ 2
      = lengthMean x ^ 2 * ‖sphereAverage u‖ ^ 2
        + 2 * lengthMean x * ⟪sphereAverage u, weightedEvenMean u⟫ + ‖weightedEvenMean u‖ ^ 2 := by
    rw [integral_length_smul_evenPart hu hF hs, @norm_add_sq_real, norm_smul, mul_pow,
      real_inner_smul_left, Real.norm_eq_abs, sq_abs]
    ring
  have he := (div_le_iff₀ ht0).mp hem
  have hcol := collect_series hG hL hj (sq_nonneg ‖sphereAverage u‖) hμ hμ'
    hA hPE hPD hv he (self_even_series hu hharm hF hs ht G H L J γ)
    (core_mean_series hu hF hs ht hx)
  have hq := self_quadratic_coeff hu hharm hF hs ht hL hJ hD G H γ 1.2
  have hm := self_mean_coeff hu hs ht ht' hβ a c H G L γ
  have hn : degreeMass u 2 = t * D.q 2 := (mul_div_cancel₀ _ ht0.ne').symm.trans
    (congrArg (t * ·) (sixHarmonics_q (u := u) (x := x) (j := 2) (by norm_num)).symm)
  dsimp only at hq
  rw [hn] at hq hcol
  dsimp only [I, P', P, QC, S, tail, A, W, Q, D, mc, Lc, g, eStar, z, w, MR, d₀, p, j, Y, F,
    B, v, V, t, s] at *
  linear_combination hcol + hq + hm

end HarmonicMap
