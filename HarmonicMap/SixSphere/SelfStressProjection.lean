module

public import HarmonicMap.SixSphere.SelfReserve
public import HarmonicMap.SixSphere.SelfStressFirst
public import HarmonicMap.SixSphere.SelfStressReserve
public import HarmonicMap.SixSphere.SelfStressCost
import HarmonicMap.SixSphere.CoupledScalars
import HarmonicMap.SixSphere.StressFrame

/-!
# Projection and contraction costs with the diagonal variation

III.1.16, `main.tex` lines 8305–8330. Combine (ZC) and (RC) with the
extra charge from the even exterior product.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- In both rows the projection cost includes the full charge on the even contraction. -/
theorem self_stress_projection {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs' : 0.932 ≤ firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 1.51)
    (hZ : (sixHarmonics u x).Z₀ ≤ 0.50)
    {β τ α κ ε C cD DF E F rc M q₀ u₀ : ℝ}
    (hrow : (β = 0.425 ∧ τ = 0.030 ∧ α = 0.90 ∧ κ = 11.8 ∧ ε = 0.015 ∧ C = 0.078 ∧
         cD = 0.522 ∧ DF = 9.96 ∧ E = 11.4 ∧ F = 12.2 ∧ rc = 0.0073 ∧ M = 0.0076 ∧
         q₀ = 0.133 ∧ u₀ = 0.264) ∨
        (β = 0.48 ∧ τ = 0.0475 ∧ α = 0.72 ∧ κ = 14 ∧ ε = 0.020 ∧ C = 0.074 ∧
         cD = 0.182 ∧ DF = 10.1 ∧ E = 13 ∧ F = 13 ∧ rc = 0.009 ∧ M = 0.0037 ∧
         q₀ = 0.13 ∧ u₀ = 0.18))
    (hC : IsInverseMomentConstant (firstHarmonicMass u) x C)
    (T : TestCoeffs) (hp : ∀ i, -ε ≤ T.p i) (hT : ∑ i, x i * T.p i ^ 2 ≤ M) :
    let D := sixHarmonics u x
    let a : ℝ := 0.60
    let b : ℝ := 0.40
    let k : ℝ := 14 / 9
    let c : ℝ := 1.55
    let Df : ℝ := 61.5
    let Tf := 70 * a - 15.75 * b + 37.5 * c
    let K := 3.5 * a + 15.75 * b
    let KZ := 3.5 + 15.75 * k
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let D' := α * ((110 * L + 5 * J) / 7)
    let V := normalizedHarmonic u
    let v := sphereAverage u
    let w := Tf • V.adjoint v + K • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    let W := corrMap u e T
    let Z := (firstHarmonic fun ξ => (⟪W ξ, u ξ - v⟫ : ℝ)).adjoint (1 : ℝ)
    let w' := w + ((73.5 : ℝ) • W.adjoint v + KZ • Z)
    let G := 0.36 + β * (0.756 - 7 * τ)
    let Lc := 62.5 * β * a * c
    let E₁ := Lc ^ 2 * D.vStar / (32 * κ)
    let Fv := ∫ ξ, ⟪V ξ, v⟫ ^ 2 ∂μ
    let Q := angularDefect u x + 18 * cubicTail u
    E₁ * (C * Q) - D.t * (rc * D.R₀ + q₀ * D.q 2 + u₀ * D.U) ≤
      G * Q - 26.25 * L * evenContractionMass u
        - J * (evenContractionMass u - firstHarmonicMass (evenContraction u))
        + β * (‖w'‖ ^ 2 / (7 * Df)) - (31.25 * β * c ^ 2 + 35 * L) * Fv
        - D' * loweredMass u 2 - cD * evenContractionMass u := by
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
  have hrowrc : (β = 0.425 ∧ τ = 0.030 ∧ κ = 11.8 ∧ C = 0.078 ∧ cD = 0.522 ∧ DF = 9.96 ∧
         rc = 0.0073) ∨
        (β = 0.48 ∧ τ = 0.0475 ∧ κ = 14 ∧ C = 0.074 ∧ cD = 0.182 ∧ DF = 10.1 ∧
         rc = 0.009) := by
    rcases hrow with ⟨rfl, rfl, -, rfl, -, rfl, rfl, rfl, -, -, rfl, -, -, -⟩ |
      ⟨rfl, rfl, -, rfl, -, rfl, rfl, rfl, -, -, rfl, -, -, -⟩
    · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hfirst : (β = 0.425 ∧ α = 0.90 ∧ ε = 0.015 ∧ DF = 9.96 ∧ E = 11.4 ∧ F = 12.2) ∨
        (β = 0.48 ∧ α = 0.72 ∧ ε = 0.020 ∧ DF = 10.1 ∧ E = 13 ∧ F = 13) := by
    rcases hrow with ⟨rfl, -, rfl, -, rfl, -, -, rfl, rfl, rfl, -, -, -, -⟩ |
      ⟨rfl, -, rfl, -, rfl, -, -, rfl, rfl, rfl, -, -, -, -⟩
    · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcost : (E = 11.4 ∧ F = 12.2 ∧ M = 0.0076 ∧ q₀ = 0.133 ∧ u₀ = 0.264) ∨
        (E = 13 ∧ F = 13 ∧ M = 0.0037 ∧ q₀ = 0.13 ∧ u₀ = 0.18) := by
    rcases hrow with ⟨-, -, -, -, -, -, -, -, rfl, rfl, -, rfl, rfl, rfl⟩ |
      ⟨-, -, -, -, -, -, -, -, rfl, rfl, -, rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩
  let DH := 26.25 * L + J
  let D₀ := G / C - E₁ - cD
  let RC := D.R₀ * (max (DH - D₀) 0 / (18 * D.s) * (1 - D.vStar) +
    0.015 * max (DF - max D₀ DH) 0 * D.Z₀ * D.vStar * (1 - D.vStar))
  obtain ⟨hdf, hd0, hrc⟩ : DH ≤ DF ∧ 0 ≤ D₀ ∧ RC ≤ D.R₀ * rc :=
    self_stress_reserve hs' hZ0 hZ hR hc.v_nonneg hc.v_le hrowrc
  have hi : evenContractionMass u ≤ C * Q := evenContractionMass_le_defect hu hF hs hd hC
  have hc₀ : 0 < C ∧ 0 ≤ cD := by
    rcases hrowrc with ⟨-, -, -, rfl, rfl, -, -⟩ | ⟨-, -, -, rfl, rfl, -, -⟩ <;> norm_num
  have hpay := mul_le_mul_of_nonneg_left hi (add_nonneg hd0 hc₀.2)
  have heq : G / C * (C * Q) = G * Q := by rw [← mul_assoc, div_mul_cancel₀ _ hc₀.1.ne']
  have hr : (DF - D₀) * firstHarmonicMass (evenContraction u) + (DH - D₀) *
      (evenContractionMass u - firstHarmonicMass (evenContraction u)) ≤ D.t * RC :=
    self_reserve_le hu hharm hF hs ht hdf
  have hf : 0 ≤ β * (‖w'‖ ^ 2 / (7 * Df)) - (31.25 * β * c ^ 2 + 35 * L) * Fv -
      D' * loweredMass u 2 + (DF - 26.25 * L) * firstHarmonicMass (evenContraction u)
      + E * (‖Z‖ ^ 2 / 7) + F * √(‖Z‖ ^ 2 / 7) * √(firstHarmonicMass (evenContraction u)) :=
    self_stress_first_projection_cost hu e T hfirst hp
  have hz : E * (‖Z‖ ^ 2 / 7) + F * √(‖Z‖ ^ 2 / 7) *
      √(firstHarmonicMass (evenContraction u)) ≤ D.t * (q₀ * D.q 2 + u₀ * D.U) :=
    self_stress_cost hu hF hs ht T hcost hT (self_z_cost_first hu hharm hF hs ht hZ)
  unfold D₀ at hr hpay
  unfold DH at hr
  linarith only [heq, hpay, hr, hf, hz, mul_le_mul_of_nonneg_left hrc ht0.le]

end HarmonicMap
