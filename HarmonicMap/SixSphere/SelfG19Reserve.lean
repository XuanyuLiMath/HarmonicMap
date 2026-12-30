module

public import HarmonicMap.SixSphere.SelfReserve
public import HarmonicMap.SixSphere.SelfG15First
public import HarmonicMap.SixSphere.SelfG15Reserve
public import HarmonicMap.SixSphere.SelfZCost
import HarmonicMap.SixSphere.CoupledScalars
import HarmonicMap.SixSphere.StressFrame

/-!
# The retained reserve in (G19)

III.1.27, `main.tex` lines 10277–10307. At κ = 7.1 evaluate the full
cubic reserve while keeping the factor Z₀. This leaves only the
original projection costs on the quadratic and higher components.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The cubic bound in (RC) with the full coefficient at κ = 7.1. -/
theorem self_g_nineteen_reserve_cubic {v : ℝ} (hv : 0 ≤ v) :
    0.015 * (3.1 + 2.961 * v) * v * (1 - v) ≤ 0.0177 := by
  linarith only [sq_nonneg (v - 0.575), sq_nonneg (v - 0.576),
    mul_nonneg hv (sq_nonneg (v - 0.575))]

/-- After multiplication by z, keep the pure quadratic term in z and
bound the remaining cost in terms of the mean mass. -/
theorem self_g_nineteen_reserve_split {z B : ℝ} (hz : z ≤ 0.388) (hB : 0 ≤ B) :
    0.0177 * (z + 6 * B) ^ 2 ≤ 0.0177 * z ^ 2 + 0.083 * B + 0.638 * B ^ 2 := by
  linarith only [mul_le_mul_of_nonneg_right hz hB, hB, sq_nonneg B]

/-- The charge .164 on the even contraction leaves a reserve cost at most .0177 Z₀ R₀. -/
theorem self_g_nineteen_reserve {s Z R v : ℝ} (hZ : 0 ≤ Z)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    let β : ℝ := 0.4
    let a : ℝ := 0.57
    let b : ℝ := 0.43
    let c : ℝ := 1.82
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let DH := 26.25 * L + J
    let G := 0.36 + β * (2.5 * (2.25 * b ^ 2) - a * (4.5 - 7.1 * a))
    let Lc := 62.5 * β * a * c
    let D₀ := G / 0.080 - Lc ^ 2 * v / (32 * 7.1) - 0.164
    let RC := R * (max (DH - D₀) 0 / (18 * s) * (1 - v) +
      0.015 * max (11.2 - max D₀ DH) 0 * Z * v * (1 - v))
    DH ≤ 11.2 ∧ 0 ≤ D₀ ∧ RC ≤ 0.0177 * Z * R := by
  intro β a b c L J DH G Lc D₀ RC
  have hd : 8.40 - 2.961 * v - 0.164 ≤ D₀ := by
    norm_num [D₀, G, Lc, β, a, b, c]
    linarith only [hv]
  have hh : DH ≤ 5.271 := by norm_num [DH, J, L, β, a]
  have hpaid : DH ≤ D₀ := hh.trans ((show (5.271 : ℝ) ≤ 8.40 - 2.961 * v - 0.164 by
    linarith only [hv']).trans hd)
  refine ⟨by linarith only [hh], by linarith only [hd, hv'], ?_⟩
  have hp : max (11.2 - max D₀ DH) 0 ≤ 3.1 + 2.961 * v := by
    rw [max_eq_left hpaid]
    exact max_le (by linarith only [hd]) (by positivity)
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 0.015)) hZ
  unfold RC
  rw [max_eq_right (sub_nonpos.mpr hpaid), zero_div, zero_mul, zero_add, mul_comm (0.0177 * Z)]
  apply mul_le_mul_of_nonneg_left _ hR
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hv (sub_nonneg.mpr hv')),
    mul_le_mul_of_nonneg_right (self_g_nineteen_reserve_cubic hv) hZ]

/-- The centered correction and reserve together cost at most
`.051 q + .095 U + .0177 Z₀ R₀`, including the full even contraction. -/
theorem self_g_nineteen_projection {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs' : 0.938 ≤ firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 1.51)
    (hZ : (sixHarmonics u x).Z₀ ≤ 0.448)
    (hC : IsInverseMomentConstant (firstHarmonicMass u) x 0.080)
    (T : TestCoeffs) (hp : ∀ i, -0.0051 ≤ T.p i) (hT : ∑ i, x i * T.p i ^ 2 ≤ 0.000643) :
    let D := sixHarmonics u x
    let β : ℝ := 0.4
    let a : ℝ := 0.57
    let b : ℝ := 0.43
    let k : ℝ := 251 / 171
    let c : ℝ := 1.82
    let Df : ℝ := 61.5
    let Tf := 70 * a - 15.75 * b + 37.5 * c
    let K := 3.5 * a + 15.75 * b
    let KZ := 3.5 + 15.75 * k
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let D' := 1 * ((110 * L + 5 * J) / 7)
    let V := normalizedHarmonic u
    let v := sphereAverage u
    let w := Tf • V.adjoint v + K • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    let W := corrMap u e T
    let Z := (firstHarmonic fun ξ => (⟪W ξ, u ξ - v⟫ : ℝ)).adjoint (1 : ℝ)
    let w' := w + ((73.5 : ℝ) • W.adjoint v + KZ • Z)
    let G : ℝ := 0.672741
    let Lc := 62.5 * β * a * c
    let E₁ := Lc ^ 2 * D.vStar / (32 * 7.1)
    let F := ∫ ξ, ⟪V ξ, v⟫ ^ 2 ∂μ
    let Q := angularDefect u x + 18 * cubicTail u
    E₁ * (0.080 * Q) - D.t * (0.0177 * D.Z₀ * D.R₀ + 0.051 * D.q 2 + 0.095 * D.U) ≤
      G * Q - 26.25 * L * evenContractionMass u
        - J * (evenContractionMass u - firstHarmonicMass (evenContraction u))
        + β * (‖w'‖ ^ 2 / (7 * Df)) - (31.25 * β * c ^ 2 + 35 * L) * F
        - D' * loweredMass u 2 - 0.164 * evenContractionMass u := by
  intro D β a b k c Df Tf K KZ L J D' V v w W Z w' G Lc E₁ F Q
  have hs : 0 < firstHarmonicMass u := lt_of_lt_of_le (by norm_num) hs'
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hZ0 : 0 ≤ D.Z₀ := div_nonneg (add_nonneg ht0.le
    (mul_nonneg (by norm_num) (sq_nonneg _))) hs.le
  have hR : 0 < D.R₀ := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) ht0.le))
  have hx : 0 ≤ x 0 := by
    rw [← normSq_normalizedHarmonic_basis hF hs]
    exact sq_nonneg _
  have hc := coupled_sixHarmonics hu hF hs ht hx
  have hG : 0.36 + β * (2.5 * (2.25 * b ^ 2) - a * (4.5 - 7.1 * a)) = G := by
    norm_num [G, a, b, β]
  let DH := 26.25 * L + J
  let D₀ := G / 0.080 - E₁ - 0.164
  let RC := D.R₀ * (max (DH - D₀) 0 / (18 * D.s) * (1 - D.vStar) +
    0.015 * max (11.2 - max D₀ DH) 0 * D.Z₀ * D.vStar * (1 - D.vStar))
  obtain ⟨hdf, hd0, hrc⟩ : DH ≤ 11.2 ∧ 0 ≤ D₀ ∧
      RC ≤ 0.0177 * D.Z₀ * D.R₀ := by
    unfold RC D₀
    rw [← hG]
    exact self_g_nineteen_reserve (s := D.s) hZ0 hR.le hc.v_nonneg hc.v_le
  have hi : evenContractionMass u ≤ 0.080 * Q := evenContractionMass_le_defect hu hF hs hd hC
  have hpay := mul_le_mul_of_nonneg_left hi (add_nonneg hd0 (by norm_num : (0 : ℝ) ≤ 0.164))
  have hr : (11.2 - D₀) * firstHarmonicMass (evenContraction u) + (DH - D₀) *
      (evenContractionMass u - firstHarmonicMass (evenContraction u)) ≤ D.t * RC :=
    self_reserve_le hu hharm hF hs ht hdf
  have hf : 0 ≤ β * (‖w'‖ ^ 2 / (7 * Df)) - (31.25 * β * c ^ 2 + 35 * L) * F -
      D' * loweredMass u 2 + (11.2 - 26.25 * L) * firstHarmonicMass (evenContraction u)
      + 13.6 * (‖Z‖ ^ 2 / 7) + 15.8 * √(‖Z‖ ^ 2 / 7) * √(firstHarmonicMass (evenContraction u)) :=
    self_g_fifteen_first_projection_cost hu e T hp
  have hz : 13.6 * (‖Z‖ ^ 2 / 7) + 15.8 * √(‖Z‖ ^ 2 / 7) *
      √(firstHarmonicMass (evenContraction u)) ≤ D.t * (0.051 * D.q 2 + 0.095 * D.U) :=
    self_g_fifteen_cost hu hF hs ht T hT
      (self_z_cost_first hu hharm hF hs ht (hZ.trans (by norm_num)))
  unfold D₀ at hr hpay
  unfold DH at hr
  linarith only [hpay, hr, hf, hz, mul_le_mul_of_nonneg_left hrc ht0.le]

end HarmonicMap
