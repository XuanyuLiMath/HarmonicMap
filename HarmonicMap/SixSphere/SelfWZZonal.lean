module

public import HarmonicMap.SixSphere.SelfGPOdd
public import HarmonicMap.SixSphere.SelfCylStartRate
import Mathlib.Tactic.Linarith

/-!
# Zonal mass in the remaining weak interaction

III.4G.1 of `main.tex`, lines 15952–15975. The degree-three
term and the weighted zonal tail of (RE7) supply the common
coefficient six on the odd remainder.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The zonal terms retained in the cylinder comparison cover six times the odd mass. -/
theorem self_wz_zonal {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun z => ∫ η : 𝕋, y z η ∂σ
    let e₀ := fun z => (F z - F (-z)) / 2 - α (Fin.last 6) * z
    let Z := fun i => ∫ ξ, selfZonal (2 * i + 3) ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f (Fin.last 6)⟫ ∂μ
    let d := fun i : ℕ => 2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78
    let R := 34 * Z 1 ^ 2 + ∑' i, d i * Z (i + 2) ^ 2
    Summable (fun i => d i * Z (i + 2) ^ 2) →
      6 * (∫ z, e₀ z ^ 2 ∂ν) ≤ 6 * Z 0 ^ 2 + R := by
  intro I a a' ρ y ν F e₀ Z d R hs
  have hz : HasSum (fun i => Z i ^ 2) (∫ z, e₀ z ^ 2 ∂ν) := self_gp_odd hu hA
  have hd (i : ℕ) : 6 ≤ d i := by
    unfold d
    linarith only [self_cyl_lambda_odd i]
  have sz := (summable_nat_add_iff 2).mpr hz.summable
  have ht := (sz.mul_left 6).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)) hs
  rw [tsum_mul_left] at ht
  rw [← hz.tsum_eq, ← hz.summable.sum_add_tsum_nat_add 2,
    Finset.sum_range_succ, Finset.sum_range_one]
  unfold R
  linarith only [ht, sq_nonneg (Z 1)]

end HarmonicMap
