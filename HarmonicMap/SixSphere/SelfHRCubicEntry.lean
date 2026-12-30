module

public import HarmonicMap.SixSphere.SelfHREntry
public import HarmonicMap.SixSphere.SelfHRCubicProfile
public import HarmonicMap.SixSphere.SelfCylParity
public import HarmonicMap.SixSphere.SelfCylReflect
public import HarmonicMap.Defs.SelfOdd
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The unshifted cubic matrix

III.3B.3 and III.6A.1 of `main.tex`. Test the actual third round projection
against the given orthonormal cubic modes. Their radial parity keeps
the even reflection in the first block of (RE12).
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

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Recover the unshifted entries of the cubic in the same reflection frame as (RE12). -/
theorem self_hr_cubic_entry {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {U : Fin 6 → 𝓛} (hU : ∀ j, U j ∈ sphericalHarmonic 6 3)
    (hU' : ∀ j, ⇑(U j) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e j.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun k ξ => (y k ξ - y k (-ξ)) / 2
    let A := fun t => Matrix.of (fun i j : Fin 6 => Real.sqrt 6 *
      ∫ η : 𝕋, H i (Z t η) * (η : 𝔽) j ∂σ)
    let P := fun j i => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, f i⟫)
    let C := fun (h : ℝ → ℝ) => Matrix.of (fun i j => ∫ z, h z * A z i j ∂ν)
    let E := selfRadialEven T (selfStrongTarget (P 3))
    let g := fun z => r z * (z ^ 2 - 1 / 9) / Real.sqrt (32 / 2079)
    ∀ i j : Fin 6, ⟪U j, E i.castSucc⟫ = C g i j := by
  intro B a r Z ν y H A P C E g i j
  obtain ⟨v, hv, hv', hf⟩ := self_hr_cubic_profile e j (hU' j)
  have hu' : T (U j) = U j := by
    have h := self_cyl_reflect e hT h₀ hM (i := 1) (hU j) hf fun z _ =>
      (sphericalHarmonic 5 1).smul_mem _ ((sphericalHarmonic 5 1).smul_mem _ hv)
    rw [show (-1 : ℝ) ^ (3 + 1 : ℕ) = 1 by norm_num, one_smul] at h
    exact h
  have he : ⟪U j, E i.castSucc⟫ = ⟪P 3 i.castSucc, U j⟫ := by
    have h := T.inner_map_map (U j) (P 3 i.castSucc)
    rw [hu'] at h
    simp only [E, selfRadialEven, selfStrongTarget, Fin.castSucc_ne_last, ite_false,
      real_inner_smul_right, inner_add_right, h, real_inner_comm (P 3 i.castSucc)]
    ring
  obtain ⟨-, hH, -, -, hP⟩ := self_cyl_parity hu (f i.castSucc) a
  have hY := memLp_sphere_of_continuousOn_homExt 6 (H i) hH.continuousOn
  let Y := hY.toLp (fun ξ : 𝕊 => H i ξ)
  have hY' : ⇑Y =ᵐ[μ] (fun ξ : 𝕊 => H i ξ) := hY.coeFn_toLp
  have h₃ : harmonicProj 6 3 (fun ξ : 𝕊 => H i ξ) = P 3 i.castSucc :=
    (hP 3).trans (ite_eq_right (Nat.not_even_iff_odd.mpr ⟨1, rfl⟩))
  have hp : selfCylProfile e (U j) (fun z => (g z * Real.sqrt 6) • v) := by
    simp_rw [mul_smul]
    exact hf
  rw [he, ← h₃, harmonicProj_of_ae_eq hY'.symm,
    Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr (hU j),
    self_hr_entry e (y := H i) hY' hp j hv']
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [C, A, Matrix.of_apply]
  rw [mul_assoc]

end HarmonicMap
