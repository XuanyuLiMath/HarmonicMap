module

public import HarmonicMap.SixSphere.CorePieces

/-!
# The even diagonal coefficients after the physical variations

III.1.7, `main.tex` lines 5970–5988 and 6073–6110. We retain the
optional reduction of the coefficient of the lowered quadratic mass.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}
  {x : Fin 7 → ℝ}

/-- **(QC)** in units of the quadratic mass, allowing an arbitrary payment
`D'` up to the full lowered coefficient. Use (CT) from III.1.9 here
so that every later comparison has the stronger factor 4/3. -/
theorem self_quadratic_coeff (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {L J D' : ℝ} (hL : 0 ≤ L) (hJ : 2.5 * L ≤ J) (hD : D' ≤ (110 * L + 5 * J) / 7)
    (G H γ b₂ : ℝ) :
    let θ := (sixHarmonics u x).θ
    let D := (110 * L + 5 * J) / 7
    let n := degreeMass u 2
    let QC := 8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * b₂ + 4 * J / 9 - 5 * L / 9 + 4 / 3 * (D - D')) * θ
    QC * n - D' * loweredMass u 2 ≤
      ((-10 * H + 8 * (0.3 + γ) + 8 * G + J + L * (36.25 + 100 / 18)) * n
        - (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18)) * weightedMass u 2
        - 5 * L * contractionCost u 2)
      - G * b₂ * (θ * n) - J * (loweredWedgeMass u + loweredMass u 2) := by
  dsimp only
  rw [theta_mul_mass hF hs ht ((frame_weights hF hs).1 0)]
  have hfull := core_degree_two hu hharm hF hs ht hL hJ le_rfl
  have hct := mul_le_mul_of_nonneg_left (loweredMass_two_le hF hs ht) (sub_nonneg.mpr hD)
  linear_combination hfull + hct

private theorem self_high_weight_nonneg {G J L γ : ℝ} (hG : 0 ≤ G) (hJ : 0 ≤ J)
    (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hγ' : γ ≤ 0.08) (j : ℕ) :
    0 ≤ 0.4 * sphericalEigenvalue 6 j + 2.1
      - 13 / 44 * (0.44 + 2 * γ) * (sphericalEigenvalue 6 j - 24) + 8 * G + J
      + L * (36.25 + 12.5 / nuDegree j) := by
  have hev : 0 ≤ sphericalEigenvalue 6 j := by
    rw [sphericalEigenvalue]
    push_cast
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hν : 0 < nuDegree j := by unfold nuDegree; positivity
  have hprod : 0 ≤ L * (36.25 + 12.5 / nuDegree j) := by positivity
  linarith only [hG, hJ, hγ, hprod, hev, mul_nonneg (sub_nonneg.mpr hγ') hev]

/-- **(HC)**, with the term from the centered even mean already subtracted.
The contraction bound and multiplier estimate apply to every even degree at least four. -/
theorem self_high_coeff (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {G J L γ : ℝ} (hG : 0 ≤ G) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hγ : 0 ≤ γ)
    (hγ' : γ ≤ 0.08) (H b₄ : ℝ) (i : ℕ) :
    let D := sixHarmonics u x
    let j := 2 * i + 4
    let Λ := sphericalEigenvalue 6 j
    let Q := 0.44 + 2 * γ
    let Z := 0.4 * Λ + 2.1 - 13 / 44 * Q * (Λ - 24) + 8 * G + J
      + L * (36.25 + 12.5 / nuDegree j)
    let HC := H * (Λ - 24) + (0.3 + γ) * (Λ - 6) + G * (8 - b₄ * spread x)
      + J + L * (36.25 + 100 / nuDegree j - 85 * x 0 / 8)
      - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z
    HC * D.q j ≤
      ((H * (Λ - 24) + (0.3 + γ) * (Λ - 6) + 8 * G + J + L * (36.25 + 100 / nuDegree j))
        * D.q j - Z * D.M j - 5 * L * (contractionCost u j / D.t))
      - G * b₄ * spread x * D.q j := by
  intro D j Λ Q Z HC
  have hz : 0 ≤ Z := self_high_weight_nonneg hG hJ hL hγ hγ' j
  have hm := (degree_coupling hu hF hs ht).2.1 j (by dsimp only [j]; omega)
  obtain ⟨-, -, -, -, -, -, -, hc, -⟩ := exterior_product_estimates hu hharm hF hs ht
  have hq : contractionCost u j / D.t ≤ 17 / 8 * x 0 * D.q j := by
    have ht0 : 0 < D.t := sub_pos.mpr ht
    rw [show D.q j = degreeMass u j / D.t from
      sixHarmonics_q (by dsimp only [j]; omega), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hc i) ht0.le
  change D.M j ≤ 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * D.q j at hm
  dsimp only [HC]
  linear_combination Z * hm + 5 * L * hq

end HarmonicMap
