module

public import HarmonicMap.SixSphere.SelfFirstCost
public import HarmonicMap.SixSphere.AngularEnergy
public import HarmonicMap.SixSphere.InverseDefect
public import HarmonicMap.SixSphere.CoreCollect

/-!
# The remaining projection cost

III.1.7, (RC) in `main.tex` lines 6045–6075. The degree-one projection
and its orthogonal complement receive the distinct coefficients from (FC).
The inverse-moment bound pays their common part after the mixed mean term.
Keep the dependence on `v_*` for both rows of III.1.8.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

/-- **(RC)** from the total mass and first-harmonic bounds of (D1). -/
theorem self_reserve_le (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {D₀ DH DF : ℝ} (hD : DH ≤ DF) :
    let D := sixHarmonics u x
    let v := D.vStar
    let RC := D.R₀ * (max (DH - D₀) 0 / (18 * D.s) * (1 - v) +
      0.015 * max (DF - max D₀ DH) 0 * D.Z₀ * v * (1 - v))
    (DF - D₀) * firstHarmonicMass (evenContraction u) + (DH - D₀) *
      (evenContractionMass u - firstHarmonicMass (evenContraction u)) ≤ D.t * RC := by
  intro D v RC
  have ht0 : 0 < linkEnergy u - 6 := sub_pos.mpr ht
  obtain ⟨-, hY, hP, h₁⟩ := angular_energy_estimates hu hharm hF hs ht
  have h₀ : 0 ≤ firstHarmonicMass (evenContraction u) := integral_nonneg fun ξ => sq_nonneg _
  have hle := (firstHarmonicMass_evenContraction hu e).2
  rw [div_le_iff₀ ht0] at hY h₁
  have hPP := hP.trans (div_le_div_of_nonneg_right hY hs.le)
  refine (projection_cost_ge (D₀ := D₀) h₀ hle hD hPP h₁).trans_eq ?_
  dsimp only [RC, v, D]
  rw [max_comm (0 : ℝ), max_comm (0 : ℝ),
    show (sixHarmonics u x).s = firstHarmonicMass u from rfl,
    show (sixHarmonics u x).t = linkEnergy u - 6 from rfl]
  field_simp

/-- The combination of (FC), (INV) and (RC), in units of `t` times (GC).
The coefficient `Dm` can be the full or reduced value of `D₋`. -/
theorem self_projection_reserve (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 1.51)
    {C β T K Df c L J Dm G Lc κ : ℝ}
    (hC : IsInverseMomentConstant (firstHarmonicMass u) x C) :
    let D := sixHarmonics u x
    let v := D.vStar
    let A := β * (T ^ 2 / Df - 31.25 * c ^ 2) - 35 * L - Dm
    let DF := 26.25 * L + Dm - β * K ^ 2 / Df + (β * T * K / Df + Dm) ^ 2 / A
    let DH := 26.25 * L + J
    let E₁ := Lc ^ 2 * v / (32 * κ)
    let D₀ := G / C - E₁
    let RC := D.R₀ * (max (DH - D₀) 0 / (18 * D.s) * (1 - v) +
      0.015 * max (DF - max D₀ DH) 0 * D.Z₀ * v * (1 - v))
    let V := normalizedHarmonic u
    let w := T • V.adjoint (sphereAverage u) +
      K • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    let F := ∫ ξ, ⟪V ξ, sphereAverage u⟫ ^ 2 ∂μ
    let Q := angularDefect u x + 18 * cubicTail u
    0 < A → DH ≤ DF → 0 ≤ D₀ →
      E₁ * (C * Q) - D.t * RC ≤
        G * Q - 26.25 * L * evenContractionMass u
          - J * (evenContractionMass u - firstHarmonicMass (evenContraction u))
          + β * (‖w‖ ^ 2 / (7 * Df)) - (31.25 * β * c ^ 2 + 35 * L) * F
          - Dm * loweredMass u 2 := by
  intro D v A DF DH E₁ D₀ RC V w F Q hA hD paid
  have hC0 : 0 < C := by
    obtain ⟨η, -, hη, -, -, -, -, h, -⟩ := hC
    have hpos : 0 < 18 * firstHarmonicMass u * C := lt_of_lt_of_le (by positivity) h
    exact pos_of_mul_pos_right hpos (by positivity)
  have hi := evenContractionMass_le_defect hu hF hs hd hC
  have hr := self_reserve_le hu hharm hF hs ht (D₀ := D₀) hD
  let gD := ∫ ξ, ⟪V ξ, sphereAverage u⟫ * ⟪u ξ, V ξ⟫ ∂μ
  let Sf := β * (‖w‖ ^ 2 / (7 * Df)) - 31.25 * β * c ^ 2 * F
  have hdm : loweredMass u 2 = firstHarmonicMass (evenContraction u) - 2 * gD + F :=
    loweredMass_two_eq hu
  have h8 : 0 ≤ (Sf - 35 * L * F - Dm * F + 2 * Dm * gD)
      + (DF - 26.25 * L - Dm) * firstHarmonicMass (evenContraction u) + 0 * (0 : ℝ) := by
    have hfc := self_first_projection_cost hu (K := K) hA
    change 0 ≤ β * (‖w‖ ^ 2 / (7 * Df)) - (31.25 * β * c ^ 2 + 35 * L) * F
      - Dm * loweredMass u 2 + (DF - 26.25 * L) * firstHarmonicMass (evenContraction u) at hfc
    rw [hdm] at hfc
    unfold Sf
    linear_combination hfc
  have h := collect_projections (G := G) (L₀ := L) (J := J) (E₁ := E₁) (β := β) (cD := 0)
    (CZ := 0) (P₀ := 0) (pc := D.t * RC) hC0 paid rfl
    (show D₀ = G / C - E₁ - β * 0 by rw [mul_zero, sub_zero]) hdm h8 hr hi
  change E₁ * (C * Q) - D.t * RC - 0 * 0 ≤ _ at h
  unfold Sf at h
  linear_combination h

end HarmonicMap
