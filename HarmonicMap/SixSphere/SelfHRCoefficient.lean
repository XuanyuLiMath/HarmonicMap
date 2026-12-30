module

public import HarmonicMap.SixSphere.SelfHRTest
public import HarmonicMap.SixSphere.SelfHRSeparate
public import HarmonicMap.SixSphere.SelfHRInner
public import HarmonicMap.SixSphere.SelfHREntry
public import HarmonicMap.SixSphere.SelfModeLinear
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A round coefficient of the first angular column

III.3B.3 and III.6A.1 of `main.tex`. Each of the three low round masses is
the squared Frobenius norm of the corresponding normalized matrix row.
The projection uses the original link in the singular frame.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- The separated first angular contribution to a single target coordinate. -/
theorem self_hr_coefficient (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {j : ℕ} {f : ℝ → ℝ} {b : ℝ} (hb : b ≠ 0)
    (hf : ∀ w ∈ sphericalHarmonic 5 1,
      (fun z => f z • w) - selfCylAtom j 1 (b • w) ∈ selfCylSpan j)
    {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    {q : 𝓛} (hq : q ∈ sphericalHarmonic 6 (j + 1))
    {U : ℝ → 𝓗} (hu : selfCylProfile e (harmonicProj 6 (j + 1) (fun ξ : 𝕊 => y ξ)) U)
    (hw : selfCylProfile e q (fun z => (sphericalHarmonic 5 1).starProjection (U z))) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let M := fun i => ∫ z, f z * (∫ η, y (F z η) * (η : 𝔽) i ∂σ) ∂ν
    (∀ n : ℕ, n < j → (∫ z, f z * (z ^ n * Real.sqrt (1 - z ^ 2)) ∂ν) = 0) →
    (∫ z, f z ^ 2 ∂ν) = 1 →
    ‖q‖ ^ 2 = 6 * ∑ i, M i ^ 2 := by
  intro I a F ν M hm hn
  obtain ⟨v, hv, h⟩ := self_hr_separate e hb hf (harmonicProj_mem 6 _ _) hq hu hw hm
  have hqv : ‖q‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, self_hr_inner h h hn]
  obtain ⟨u, hu', hv'⟩ := self_mode_linear hv
  have hY := memLp_sphere_of_continuousOn_homExt 6 y hy.continuousOn
  let Y := hY.toLp (fun ξ : 𝕊 => y ξ)
  have hY' : ⇑Y =ᵐ[μ] (fun ξ : 𝕊 => y ξ) := hY.coeFn_toLp
  rw [harmonicProj_of_ae_eq hY'.symm] at hu
  have hi (i : Fin 6) : u i = 6 * M i := by
    let p : 𝔽 := EuclideanSpace.single i 1
    obtain ⟨w, hw', hp, -⟩ := exists_linear_mem (d := 5) p
    have hc : ⇑w =ᵐ[σ] fun η => (η : 𝔽) i := by
      simpa only [p, EuclideanSpace.inner_single_right, conj_trivial, one_mul] using hp
    obtain ⟨ψ, hψ, hW⟩ := self_hr_test e hf hw' hm
    have hM : M i = ⟪u, p⟫ / ((5 : ℕ) + 1 : ℝ) := by
      calc
        _ = ⟪Y, ψ⟫ := (self_hr_entry e (y := y) hY' hW i hc).symm
        _ = ⟪q, ψ⟫ := self_hr_inner_column hu hw hψ hW
          (fun z => (sphericalHarmonic 5 1).smul_mem _ hw')
        _ = ⟪v, w⟫ := self_hr_inner h hW hn
        _ = _ := by rw [inner_eq_integral_of_aeeq _ _ hu' hp, sphere_inner_moment]
    simp only [p, EuclideanSpace.inner_single_right, conj_trivial, one_mul] at hM
    norm_num at hM
    linarith only [hM]
  rw [EuclideanSpace.real_norm_sq_eq] at hv'
  simp_rw [hi, mul_pow, ← Finset.mul_sum] at hv'
  linarith only [hv', hqv]

end HarmonicMap
