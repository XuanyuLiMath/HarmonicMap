module

public import HarmonicMap.SixSphere.SelfOSTwo
public import HarmonicMap.SixSphere.SelfHDContinuous
public import HarmonicMap.SixSphere.SelfHBProfiles
import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.Sphere.ParityParts
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The lowering cubic in the two reflected fields

III.4G.4 and III.5B of `main.tex`. Match the coefficient 11 in
(AW2) to the normalized lowering part of each actual angular cubic.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem hd_cubic_projection {x y : 𝕋 → ℝ} (hx : Continuous x) (hy : Continuous y)
    (c : ℝ) :
    harmonicProj 5 3 (fun η => 1 / 2 * (x η + c * y η)) =
      (1 / 2 : ℝ) • (harmonicProj 5 3 x + c • harmonicProj 5 3 y) := by
  have mx := memLp_of_continuous_sphere hx
  have my := memLp_of_continuous_sphere hy
  have h (η : 𝕋) : 1 / 2 * (x η + c * y η) = 1 / 2 * x η + (1 / 2 * c) * y η := by
    ring
  simp_rw [h]
  rw [harmonicProj_linear_combo _ _ mx.coeFn_toLp.symm my.coeFn_toLp.symm, smul_add, smul_smul]

/-- The cost of the two linear parts and the two reflected lowering cubics. -/
theorem self_hd_two {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
    let n := e (Fin.last 6)
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
    let A₀ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (p₀ z η i - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (A₀ z - A₀ (-z))
    let A := fun z => (1 / 2 : ℝ) • (A₀ z + A₀ (-z))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let q := fun z w => p₀ z w - w
    let F := fun (c : ℝ) z w => (1 / 2 : ℝ) • (q z w + c • q (-z) w)
    let x := fun c z k => harmonicProj 5 3 (fun η : 𝕋 => F c z η k)
    let L := fun c z => ‖(selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (x c z k))‖ ^ 2
    let U := fun z => 1.30 * r z * ‖selfAKSym (O z)‖ ^ 2
    let Y := fun z => ‖selfAKSym (A z) - S₀‖ ^ 2
    Integrable (L 1) ν ∧ Integrable (L (-1)) ν ∧
    selfWSTwo u e f α = (∫ z, U z ∂ν) + 5 * (∫ z, Y z ∂ν) +
      11 * ((∫ z, L 1 z ∂ν) + ∫ z, L (-1) z ∂ν) := by
  intro M₀ ρ₀ S₀ n G r u₀ p₀ A₀ O A ν q F x L U Y
  let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
  let Zh := fun n j z => ∑ k, degreeStep 5 (n + 1) k (B j k z)
  let L₃ := fun z => (Real.sqrt 3 / 2)⁻¹ • Zh 1 3 z
  have hi (c) : Integrable (L c) ν := by
    have h : ContinuousOn (x c) (Icc (-1) 1) := (self_ec_profile hu e f c 3).1
    exact self_pair_integrable n (e.norm_eq_one _)
      ((self_hb_step_continuous 2 (selfModeV 3)⁻¹ h).norm.pow 2)
  have he (c : ℝ) : (∫ z, L c z ∂ν) =
      ∫ z, ‖(1 / 2 : ℝ) • (L₃ z + c • L₃ (-z))‖ ^ 2 ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles n (e.norm_eq_one _)).1] with z hz
    have ht : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    have hn : -z ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
    have cq (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (k : Fin 6) :
        Continuous fun η : 𝕋 => q t η k :=
      (EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ).continuous.comp
        ((self_aw_slice (self_aw_coordinates hu e f).2 ht).sub continuous_subtype_val)
    have hx (k) : x c z k = (1 / 2 : ℝ) • (B 3 k z + c • B 3 k (-z)) :=
      hd_cubic_projection (cq z ht k) (cq (-z) hn k) c
    have hv : selfModeV 3 = Real.sqrt 3 / 2 := by
      rw [show selfModeV 3 = Real.sqrt (3 / 4) by unfold selfModeV; congr 1; norm_num,
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [L, L₃, Zh, hx, hv, map_smul, map_add, ← Finset.smul_sum, Finset.sum_add_distrib]
    rw [smul_comm, smul_add (Real.sqrt 3 / 2)⁻¹, smul_comm _ c]
  refine ⟨hi 1, hi (-1), ?_⟩
  rw [he, he]
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg]
  exact self_os_two hu hA

end HarmonicMap
