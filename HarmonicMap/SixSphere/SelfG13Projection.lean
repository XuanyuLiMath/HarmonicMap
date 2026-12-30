module

public import HarmonicMap.SixSphere.SelfReserve
public import HarmonicMap.SixSphere.SelfStressFirst
public import HarmonicMap.SixSphere.SelfZCost
import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.CoupledScalars
import HarmonicMap.SixSphere.StressFrame

/-!
# Projection and contraction costs for (G13)

III.1.21, `main.tex` lines 9281–9316. Use the first projection
estimate from row I of III.1.16 with a larger squared correction mass
and a charge of .754 on the full even contraction in (RC).
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem g_thirteen_cost {a b t q U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hU : 0 ≤ U)
    (hZ : a ≤ 4 / 21 * 0.008 * (t * (q + U))) (h₁ : b ≤ t * (0.060 * q + 0.225 * U)) :
    11.4 * a + 12.2 * √a * √b ≤ t * (0.17 * q + 0.30 * U) := by
  have hmix : 12.2 * √a * √b ≤ 47 * a + 37.21 / 47 * b := by
    linarith only [sq_nonneg (47 * √a - 6.1 * √b), Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith only [hmix, hZ, h₁, mul_nonneg ht hq, mul_nonneg ht hU]

private theorem g_thirteen_reserve {s Z R v : ℝ} (hZ : 0 ≤ Z) (hZ' : Z ≤ 0.50)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    let G : ℝ := 0.36 + 0.425 * (0.756 - 7 * 0.030)
    let L : ℝ := 0.425 * 0.60 ^ 2
    let J : ℝ := 18 * 0.425 * (0.60 * (4.5 - 7.1 * 0.60))
    let DH := 26.25 * L + J
    let Lc : ℝ := 62.5 * 0.425 * 0.60 * 1.55
    let D₀ := G / 0.078 - Lc ^ 2 * v / (32 * 11.8) - 0.754
    let RC := R * (max (DH - D₀) 0 / (18 * s) * (1 - v) +
      0.015 * max (9.96 - max D₀ DH) 0 * Z * v * (1 - v))
    DH ≤ 9.96 ∧ 0 ≤ D₀ ∧ RC ≤ R * 0.0078 := by
  intro G L J DH Lc D₀ RC
  have hd : 6.836 - 1.617 * v ≤ D₀ := by
    norm_num [D₀, G, Lc]
    linarith only [hv]
  have hh : DH ≤ 5.12 := by norm_num [DH, L, J]
  have hpaid : DH ≤ D₀ := hh.trans ((show (5.12 : ℝ) ≤ 6.836 - 1.617 * v by
    linarith only [hv']).trans hd)
  refine ⟨by linarith only [hh], by linarith only [hd, hv'], ?_⟩
  unfold RC
  apply mul_le_mul_of_nonneg_left _ hR
  rw [max_eq_right (sub_nonpos.mpr hpaid), zero_div, zero_mul, zero_add, max_eq_left hpaid]
  have hp : max (9.96 - D₀) 0 ≤ 3.124 + 1.617 * v :=
    max_le (by linarith only [hd]) (by positivity)
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 0.015))
    hZ' hZ (by positivity)
  have h₂ : v * (1 - v) ≤ 1 / 4 := by linarith only [sq_nonneg (v - 0.5)]
  have h₃ : v ^ 2 * (1 - v) ≤ 4 / 27 := by
    linarith only [mul_nonneg (sq_nonneg (v - 2 / 3)) (show 0 ≤ v + 1 / 3 by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hv (sub_nonneg.mpr hv')), h₂, h₃]

/-- Projection costs for the final stress test, including the even contraction. -/
theorem self_g_thirteen_projection {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs' : 0.932 ≤ firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 1.51)
    (hZ : (sixHarmonics u x).Z₀ ≤ 0.50)
    (hC : IsInverseMomentConstant (firstHarmonicMass u) x 0.078)
    (T : TestCoeffs) (hp : ∀ i, -0.015 ≤ T.p i) (hT : ∑ i, x i * T.p i ^ 2 ≤ 0.008) :
    let D := sixHarmonics u x
    let a : ℝ := 0.60
    let b : ℝ := 0.40
    let k : ℝ := 14 / 9
    let c : ℝ := 1.55
    let Df : ℝ := 61.5
    let Tf := 70 * a - 15.75 * b + 37.5 * c
    let K := 3.5 * a + 15.75 * b
    let KZ := 3.5 + 15.75 * k
    let L := 0.425 * a ^ 2
    let J := 18 * 0.425 * (a * (4.5 - 7.1 * a))
    let D' := 0.90 * ((110 * L + 5 * J) / 7)
    let V := normalizedHarmonic u
    let v := sphereAverage u
    let w := Tf • V.adjoint v + K • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    let W := corrMap u e T
    let Z := (firstHarmonic fun ξ => (⟪W ξ, u ξ - v⟫ : ℝ)).adjoint (1 : ℝ)
    let w' := w + ((73.5 : ℝ) • W.adjoint v + KZ • Z)
    let G : ℝ := 0.36 + 0.425 * (0.756 - 7 * 0.030)
    let Lc := 62.5 * 0.425 * a * c
    let E₁ := Lc ^ 2 * D.vStar / (32 * 11.8)
    let Fv := ∫ ξ, ⟪V ξ, v⟫ ^ 2 ∂μ
    let Q := angularDefect u x + 18 * cubicTail u
    E₁ * (0.078 * Q) - D.t * (0.0078 * D.R₀ + 0.17 * D.q 2 + 0.30 * D.U) ≤
      G * Q - 26.25 * L * evenContractionMass u
        - J * (evenContractionMass u - firstHarmonicMass (evenContraction u))
        + 0.425 * (‖w'‖ ^ 2 / (7 * Df)) - (31.25 * 0.425 * c ^ 2 + 35 * L) * Fv
        - D' * loweredMass u 2 - 0.754 * evenContractionMass u := by
  intro D a b k c Df Tf K KZ L J D' V v w W Z w' G Lc E₁ Fv Q
  have hs : 0 < firstHarmonicMass u := lt_of_lt_of_le (by norm_num) hs'
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hZ0 : 0 ≤ D.Z₀ := div_nonneg (add_nonneg ht0.le
    (mul_nonneg (by norm_num) (sq_nonneg _))) hs.le
  have hR : 0 ≤ D.R₀ := add_nonneg zero_le_one
    (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) ht0.le))
  have hx : 0 ≤ x 0 := by
    rw [← normSq_normalizedHarmonic_basis hF hs]
    exact sq_nonneg _
  have hc := coupled_sixHarmonics hu hF hs ht hx
  let DH := 26.25 * L + J
  let D₀ := G / 0.078 - E₁ - 0.754
  let RC := D.R₀ * (max (DH - D₀) 0 / (18 * D.s) * (1 - D.vStar) +
    0.015 * max (9.96 - max D₀ DH) 0 * D.Z₀ * D.vStar * (1 - D.vStar))
  obtain ⟨hdf, hd0, hrc⟩ : DH ≤ 9.96 ∧ 0 ≤ D₀ ∧ RC ≤ D.R₀ * 0.0078 :=
    g_thirteen_reserve (s := D.s) hZ0 hZ hR hc.v_nonneg hc.v_le
  have hi : evenContractionMass u ≤ 0.078 * Q := evenContractionMass_le_defect hu hF hs hd hC
  have hpay := mul_le_mul_of_nonneg_left hi (add_nonneg hd0 (by norm_num : (0 : ℝ) ≤ 0.754))
  have hr : (9.96 - D₀) * firstHarmonicMass (evenContraction u) + (DH - D₀) *
      (evenContractionMass u - firstHarmonicMass (evenContraction u)) ≤ D.t * RC :=
    self_reserve_le hu hharm hF hs ht hdf
  have hf : 0 ≤ 0.425 * (‖w'‖ ^ 2 / (7 * Df)) - (31.25 * 0.425 * c ^ 2 + 35 * L) * Fv -
      D' * loweredMass u 2 + (9.96 - 26.25 * L) * firstHarmonicMass (evenContraction u)
      + 11.4 * (‖Z‖ ^ 2 / 7) + 12.2 * √(‖Z‖ ^ 2 / 7) * √(firstHarmonicMass (evenContraction u)) :=
    self_stress_first_projection_cost hu e T
      (β := 0.425) (α := 0.90) (ε := 0.015) (DF := 9.96) (E := 11.4) (F := 12.2)
      (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hp
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have hz : 11.4 * (‖Z‖ ^ 2 / 7) + 12.2 * √(‖Z‖ ^ 2 / 7) *
      √(firstHarmonicMass (evenContraction u)) ≤ D.t * (0.17 * D.q 2 + 0.30 * D.U) :=
    g_thirteen_cost (by positivity) (integral_nonneg fun _ => sq_nonneg _) ht0.le (hq 2) hU
      (self_z_centered_bound hu hF hs ht T hT) (self_z_cost_first hu hharm hF hs ht hZ)
  unfold D₀ at hr hpay
  unfold DH at hr
  linarith only [hpay, hr, hf, hz, mul_le_mul_of_nonneg_left hrc ht0.le]

end HarmonicMap
