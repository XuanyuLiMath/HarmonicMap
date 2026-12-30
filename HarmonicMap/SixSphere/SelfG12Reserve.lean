module

public import HarmonicMap.SixSphere.SelfZCost
import HarmonicMap.SixSphere.EvenSums

/-!
# Projection costs for (G12)

III.1.20, `main.tex` lines 9100–9116. Use one square to control
the mixed projection cost. After paying for the full even contraction,
the remaining reserve is bounded by a cubic in the normalized mass.
-/

open MeasureTheory
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem g_twelve_cost_scalar {a b t q U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hU : 0 ≤ U)
    (hZ : a ≤ 4 / 21 * 0.00083 * (t * (q + U))) (h₁ : b ≤ t * (0.060 * q + 0.225 * U)) :
    12.1 * a + 14.7 * √a * √b ≤ t * (0.055 * q + 0.11 * U) := by
  have hmix : 14.7 * √a * √b ≤ 150 * a + 7.35 ^ 2 / 150 * b := by
    linarith only [sq_nonneg (150 * √a - 7.35 * √b), Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith only [hmix, hZ, h₁, mul_nonneg ht hq, mul_nonneg ht hU]

/-- The extra two terms in the first projection estimate for (G12). -/
theorem self_g_twelve_cost {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    (hu : IsSmoothLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (T : TestCoeffs)
    (hT : ∑ i, x i * T.p i ^ 2 ≤ 0.00083)
    (h₁ : let D := sixHarmonics u x
          firstHarmonicMass (evenContraction u) ≤ D.t * (0.060 * D.q 2 + 0.225 * D.U)) :
    let D := sixHarmonics u x
    let W := corrMap u e T
    let Z := (firstHarmonic fun ξ => (⟪W ξ, u ξ - sphereAverage u⟫ : ℝ)).adjoint (1 : ℝ)
    12.1 * (‖Z‖ ^ 2 / 7) + 14.7 * √(‖Z‖ ^ 2 / 7) * √(firstHarmonicMass (evenContraction u)) ≤
      D.t * (0.055 * D.q 2 + 0.11 * D.U) := by
  intro D W Z
  have ht₀ : 0 < D.t := sub_pos.mpr ht
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  exact g_twelve_cost_scalar (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    ht₀.le (hq 2) hU (self_z_centered_bound hu hF hs ht T hT) h₁

/-- The angular reserve pays the charge .081 on the whole contraction.
The remaining cost in (RC) uses the identity for the normalized even mass. -/
theorem self_g_twelve_reserve {s Z R v q U : ℝ} (_hs : 0.932 ≤ s) (hZ : 0 ≤ Z)
    (hZ' : Z ≤ 0.50) (hR : 0 ≤ R) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hRv : R * v = 8 * q + 30 * U) :
    let β : ℝ := 0.4
    let a : ℝ := 0.57
    let b : ℝ := 0.43
    let c : ℝ := 1.58
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let DH := 26.25 * L + J
    let G := 0.36 + β * (2.5 * (2.25 * b ^ 2) - a * (4.5 - 7.1 * a))
    let Lc := 62.5 * β * a * c
    let D₀ := G / 0.080 - Lc ^ 2 * v / (32 * 8.5) - 0.081
    let RC := R * (max (DH - D₀) 0 / (18 * s) * (1 - v) +
      0.015 * max (11.06 - max D₀ DH) 0 * Z * v * (1 - v))
    DH ≤ 11.06 ∧ 0 ≤ D₀ ∧ RC ≤ 0.060 * q + 0.225 * U + 0.0035 * R := by
  intro β a b c L J DH G Lc D₀ RC
  have hd : 8.40 - 1.87 * v - 0.081 ≤ D₀ := by
    norm_num [D₀, G, Lc, β, a, b, c]
    linarith only [hv]
  have hh : DH ≤ 5.271 := by norm_num [DH, J, L, β, a]
  have hpaid : DH ≤ D₀ := hh.trans ((show (5.271 : ℝ) ≤ 8.40 - 1.87 * v - 0.081 by
    linarith only [hv']).trans hd)
  refine ⟨by linarith only [hh], by linarith only [hd, hv'], ?_⟩
  have hp : max (11.06 - max D₀ DH) 0 ≤ 2.75 + 1.87 * v := by
    rw [max_eq_left hpaid]
    exact max_le (by linarith only [hd]) (by positivity)
  have h : 0.015 * max (11.06 - max D₀ DH) 0 * Z ≤ 0.015 * (2.75 + 1.87 * v) * 0.50 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hZ' hZ (by positivity)
  have hc : 0.015 * max (11.06 - max D₀ DH) 0 * Z * v * (1 - v) ≤ 0.0075 * v + 0.0035 := by
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hv (sub_nonneg.mpr hv')),
      mul_nonneg (sq_nonneg (v - 0.42)) (show 0 ≤ 1.87 * v + 2.4508 by positivity), hv']
  unfold RC
  rw [max_eq_right (sub_nonpos.mpr hpaid), zero_div, zero_mul, zero_add]
  linarith only [mul_le_mul_of_nonneg_left hc hR, hRv]

end HarmonicMap
