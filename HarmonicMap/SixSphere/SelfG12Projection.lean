module

public import HarmonicMap.SixSphere.SelfReserve
public import HarmonicMap.SixSphere.SelfG12First
public import HarmonicMap.SixSphere.SelfG12Reserve
public import HarmonicMap.SixSphere.SelfZCost
import HarmonicMap.SixSphere.CoupledScalars
import HarmonicMap.SixSphere.StressFrame

/-!
# Projection and contraction costs in (G12)

III.1.20, `main.tex` lines 9093–9116. Combine the adjusted first
projection with the inverse bound and the remaining reserve in (RC).
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The centered correction and reserve together cost at most
`.115 q + .335 U + .0035 R₀`, including the full even contraction. -/
theorem self_g_twelve_projection {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs' : 0.932 ≤ firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 1.51)
    (hZ : (sixHarmonics u x).Z₀ ≤ 0.50)
    (hC : IsInverseMomentConstant (firstHarmonicMass u) x 0.080)
    (T : TestCoeffs) (hp : ∀ i, -0.0077 ≤ T.p i) (hT : ∑ i, x i * T.p i ^ 2 ≤ 0.00083) :
    let D := sixHarmonics u x
    let β : ℝ := 0.4
    let a : ℝ := 0.57
    let b : ℝ := 0.43
    let k : ℝ := 251 / 171
    let c : ℝ := 1.58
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
    let E₁ := Lc ^ 2 * D.vStar / (32 * 8.5)
    let F := ∫ ξ, ⟪V ξ, v⟫ ^ 2 ∂μ
    let Q := angularDefect u x + 18 * cubicTail u
    E₁ * (0.080 * Q) - D.t * (0.0035 * D.R₀ + 0.115 * D.q 2 + 0.335 * D.U) ≤
      G * Q - 26.25 * L * evenContractionMass u
        - J * (evenContractionMass u - firstHarmonicMass (evenContraction u))
        + β * (‖w'‖ ^ 2 / (7 * Df)) - (31.25 * β * c ^ 2 + 35 * L) * F
        - D' * loweredMass u 2 - 0.081 * evenContractionMass u := by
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
  have hRv : D.R₀ * D.vStar = 8 * D.q 2 + 30 * D.U := mul_div_cancel₀ _ hR.ne'
  have hG : 0.36 + β * (2.5 * (2.25 * b ^ 2) - a * (4.5 - 7.1 * a)) = G := by
    norm_num [G, a, b, β]
  let DH := 26.25 * L + J
  let D₀ := G / 0.080 - E₁ - 0.081
  let RC := D.R₀ * (max (DH - D₀) 0 / (18 * D.s) * (1 - D.vStar) +
    0.015 * max (11.06 - max D₀ DH) 0 * D.Z₀ * D.vStar * (1 - D.vStar))
  obtain ⟨hdf, hd0, hrc⟩ : DH ≤ 11.06 ∧ 0 ≤ D₀ ∧
      RC ≤ 0.060 * D.q 2 + 0.225 * D.U + 0.0035 * D.R₀ := by
    unfold RC D₀
    rw [← hG]
    exact self_g_twelve_reserve hs' hZ0 hZ hR.le hc.v_nonneg hc.v_le hRv
  have hi : evenContractionMass u ≤ 0.080 * Q := evenContractionMass_le_defect hu hF hs hd hC
  have hpay := mul_le_mul_of_nonneg_left hi (add_nonneg hd0 (by norm_num : (0 : ℝ) ≤ 0.081))
  have hr : (11.06 - D₀) * firstHarmonicMass (evenContraction u) + (DH - D₀) *
      (evenContractionMass u - firstHarmonicMass (evenContraction u)) ≤ D.t * RC :=
    self_reserve_le hu hharm hF hs ht hdf
  have hf : 0 ≤ β * (‖w'‖ ^ 2 / (7 * Df)) - (31.25 * β * c ^ 2 + 35 * L) * F -
      D' * loweredMass u 2 + (11.06 - 26.25 * L) * firstHarmonicMass (evenContraction u)
      + 12.1 * (‖Z‖ ^ 2 / 7) + 14.7 * √(‖Z‖ ^ 2 / 7) * √(firstHarmonicMass (evenContraction u)) :=
    self_g_twelve_first_projection_cost hu e T hp
  have hz : 12.1 * (‖Z‖ ^ 2 / 7) + 14.7 * √(‖Z‖ ^ 2 / 7) *
      √(firstHarmonicMass (evenContraction u)) ≤ D.t * (0.055 * D.q 2 + 0.11 * D.U) :=
    self_g_twelve_cost hu hF hs ht T hT (self_z_cost_first hu hharm hF hs ht hZ)
  unfold D₀ at hr hpay
  unfold DH at hr
  linarith only [hpay, hr, hf, hz, mul_le_mul_of_nonneg_left hrc ht0.le]

end HarmonicMap
