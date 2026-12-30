module

public import HarmonicMap.SixSphere.SelfGPWeakTail
public import HarmonicMap.SixSphere.SelfGPCubic
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Linarith

/-!
# Allocation of the odd weak budget

III.4A.5, `main.tex` lines 13945–13954. Starting with the cubic
of (RE7) in the form used in (RE11), extract the odd remainder
of (GP2), keeping the zonal and nonzonal budgets separate.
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

local notation "𝓛" => Lp ℝ 2 μ

private theorem gp_allocate {s t m Z U V T L : ℝ} (hs : s ≤ 0.60 * (1 - m) * t)
    (hV : Z ≤ V) (h : L ≤ 6 * t * Z + 0.671 * t * T) :
    L + 12 * t * U + 10 * s * (V - Z) ≤
      t * (12 * U + 6 * (1 - m) * V + 6 * m * Z + 0.671 * T) := by
  linarith only [h, mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hV)]

/-- The weak part after (GP2) with its cubic and higher modes still available. -/
theorem self_gp_allocation {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    {S : 𝓛 →ₗᵢ[ℝ] 𝓛} (hS : Function.Involutive S)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, S φ = φ)
    (hM : ∀ i φ, S (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (S φ))
    {s t m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) (hs : 0 ≤ s) (hs' : s ≤ 0.60 * (1 - m) * t) :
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
    let φ := harmonicProj 6 3 (fun ξ => ⟪u ξ, f (Fin.last 6)⟫)
    let p := (2 : ℝ)⁻¹ • (φ + S φ)
    let q := (2 : ℝ)⁻¹ • (φ - S φ)
    let Z₀ := (∫ ξ, selfZonal 3 ⟪(ξ : 𝔼), a⟫ * φ ξ ∂μ) ^ 2
    let Rw := 12 * ‖p‖ ^ 2 + 6 * (1 - m) * ‖q‖ ^ 2 + 6 * m * Z₀
    Summable N → Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * N i) →
      Summable (fun i => E i * Z (i + 2) ^ 2) ∧ Z₀ = Z 0 ^ 2 ∧ Z₀ ≤ ‖q‖ ^ 2 ∧
        6 * (t - s) * (∫ z, e₀ z ^ 2 ∂ν) + s * (6 * Z 0 ^ 2 + R) + 0.671 * t * (T - R) +
          12 * t * ‖p‖ ^ 2 + 10 * s * (‖q‖ ^ 2 - Z₀) ≤ t * (Rw + 0.671 * T) := by
  intro B a ν r X y F e₀ Z W N E T R φ p q Z₀ Rw hn hE
  have ht' : s ≤ 0.60 * t := by linarith only [hs', mul_nonneg hm ht]
  obtain ⟨hR, h⟩ := self_gp_weak_tail hu hA ht hs ht' hn hE
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have he : Z₀ = Z 0 ^ 2 := congrArg (fun z : ℝ => z ^ 2)
    (self_gp_projected (e.norm_eq_one (Fin.last 6)) 3 (fun ξ => ⟪u ξ, f (Fin.last 6)⟫)
      (memLp_of_continuous_sphere (cu.inner continuous_const)))
  have hv : Z₀ ≤ ‖q‖ ^ 2 := self_gp_cubic e hS h₀ hM (harmonicProj_mem 6 3 _)
  refine ⟨hR, he, hv, gp_allocate hs' hv ?_⟩
  rw [he]
  exact h

end HarmonicMap
