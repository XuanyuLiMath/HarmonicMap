module

public import HarmonicMap.Defs.SelfOdd
public import HarmonicMap.SixSphere.SelfGPOdd
import HarmonicMap.Calculus.HomExt
import HarmonicMap.SixSphere.SelfGPTail
import HarmonicMap.SixSphere.SelfOddWeakTail
import HarmonicMap.SixSphere.SelfWHRound
import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.Sphere.ParityParts

/-!
# The weak odd tail of the smooth link

III.4A.5, `main.tex` lines 13945–13954. The zonal projection of the
seventh target is bounded degree by degree by the weak mass. This
allows (RE7) to pay for the odd remainder of the angular mean.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The weighted odd tail retains the contribution orthogonal to the zonal modes. -/
theorem self_gp_weak_tail {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    {s t : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hs' : s ≤ 0.60 * t) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), f (Fin.last 6)⟫ : ℝ)
    let F := fun z => ∫ η, y z η ∂σ
    let e₀ := fun z => (F z - F (-z)) / 2 - α (Fin.last 6) * z
    let Z := fun i => ∫ ξ, selfZonal (2 * i + 3) ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f (Fin.last 6)⟫ ∂μ
    let W := fun i => selfWeakTarget (fun r => harmonicProj 6 (2 * i + 3) (fun ξ => ⟪u ξ, f r⟫))
    let N := fun i => selfOddMass (W i)
    let E := fun i : ℕ => 2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78
    let T := 34 * N 1 + ∑' i, E i * N (i + 2)
    let R := 34 * Z 1 ^ 2 + ∑' i, E i * Z (i + 2) ^ 2
    Summable N → Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * N i) →
      Summable (fun i => E i * Z (i + 2) ^ 2) ∧
        6 * (t - s) * (∫ z, e₀ z ^ 2 ∂ν) + s * (6 * Z 0 ^ 2 + R) + 0.671 * t * (T - R) ≤
          6 * t * Z 0 ^ 2 + 0.671 * t * T := by
  intro B a ν r X y F e₀ Z W N E T R hn hE
  refine self_gp_tail Z N ht hs hs' (self_gp_odd hu hA) ?_ hE hn
  intro i
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have h := (self_wh_round ha (fun ξ => ⟪u ξ, f (Fin.last 6)⟫)
    (memLp_of_continuous_sphere (cu.inner continuous_const))).1 (2 * i + 3)
  unfold N W
  rw [self_odd_weak_mass, ← harmonicComponentSq_eq_normSq 6 _ (fun ξ => ⟪u ξ, f (Fin.last 6)⟫)]
  exact h

end HarmonicMap
