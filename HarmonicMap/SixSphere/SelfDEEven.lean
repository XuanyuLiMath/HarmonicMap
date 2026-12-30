module

public import HarmonicMap.Defs.SelfDE
public import HarmonicMap.SixSphere.SelfDEHigh
public import HarmonicMap.SixSphere.SelfDEAdjacent
import HarmonicMap.SixSphere.CoupledScalars
import HarmonicMap.SixSphere.EvenSums

/-!
# The retained even masses before eliminating the quadratic coupling

III.3A.1, `main.tex` lines 11807–11876. Deduct the variance cost
and retain the signed pairing and the off-diagonal correction.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The even series from the trial dominates the normalized cost ℒ. -/
theorem self_de_even {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {H : ℝ}
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hd : spread x ≤ 0.226) (hH : 0.9045 ≤ H)
    (off : ℝ) :
    let D := sixHarmonics u x
    let a : ℝ := 0.59
    let γ : ℝ := 0
    let Q : ℝ := 0.44
    let G := 0.36 + 0.68 * (2.5 * (2.25 * (1 - a) ^ 2) - a * (4.5 - 7.1 * a))
    let L := 0.68 * a ^ 2
    let J := 18 * 0.68 * (a * (4.5 - 7.1 * a))
    let Dm := (110 * L + 5 * J) / 7
    let QC := fun α₀ : ℝ =>
      8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9 + 4 / 3 * (Dm - α₀ * Dm)) * D.θ
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + 0.3 * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L * (contractionCost u j / D.t)
    selfDECost H D.θ off (D.N 2) D.q ≤ (QC 0.8 - 0.113) * D.q 2 -
      (G * 0.265 * spread x + 0.113) * D.U +
      (∑' i, tail (2 * i + 4)) + (∑' i, A (2 * i + 2) * D.N (2 * i + 2)) +
      1.2 * G * off := by
  intro D a γ Q G L J Dm QC A tail
  have hc := coupled_sixHarmonics hu hF hs ht ((frame_facts hF hs).1 0)
  have hθ : 0 ≤ D.θ := hc.θ_nonneg
  have hq : 11.04 - 10 * H + 6.47 * D.θ ≤ QC 0.8 := by
    dsimp only [QC, Dm, γ, G, L, J, a]
    linarith only [hX, hθ]
  have hG : G = 0.8782093 := by norm_num [G, a]
  let J₀ := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
  have hA : A 2 = -(2 * J₀ / 1.9) := by norm_num [A, cDegree, Q, hG, L, J, a, J₀]
  have hh := self_de_high hu hharm hF hs ht hX h₆ hd hH
  have ha := (self_de_adjacent hu hharm hF hs ht hX).2
  change (12 * H + 10.5) * D.q 4 + (42 * H + 5.5) * D.q 6 +
      (∑' i : ℕ, (0.92 * sphericalEigenvalue 6 (2 * i + 8) - 33) * D.q (2 * i + 8)) ≤
      -(G * 0.265 * spread x + 0.113) * D.U + ∑' i : ℕ, tail (2 * i + 4) at hh
  change A 2 * D.N 2 - 12.51 * Real.sqrt (D.q 4 * D.q 6) - 10 * Real.sqrt (D.q 6 * D.q 8) -
      0.18 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 8) *
        Real.sqrt (D.q (2 * i + 8) * D.q (2 * i + 8 + 2))) ≤
      ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2) at ha
  have h2 : 0 ≤ D.q 2 := hc.q_nonneg 2
  have hgain := congrArg (fun r => 1.2 * r * off) hG
  have hpair := congrArg (fun r => r * D.N 2) hA
  unfold selfDECost
  dsimp only
  unfold J₀ at hpair
  linarith only [mul_le_mul_of_nonneg_right hq h2, hh, ha, hgain, hpair]

end HarmonicMap
