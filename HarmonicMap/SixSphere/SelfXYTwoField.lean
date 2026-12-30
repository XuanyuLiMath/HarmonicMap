module

public import HarmonicMap.SixSphere.SelfModeRotation
import HarmonicMap.SixSphere.SelfModeParseval
import HarmonicMap.Sphere.ParityParts
import HarmonicMap.Calculus.HomExt
import Mathlib.Tactic.Choose

/-!
# The centered angular field for (XY2)

III.4C.1, `main.tex` lines 14597–14625. Remove the constant mode
before taking the weighted difference with the angular rotation.
The rotation already has zero mean by III.2C.1.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

private theorem xy_two_component {f g : 𝕋 → ℝ} (hf : MemLp f 2 σ) (hg : MemLp g 2 σ)
    (hg₀ : harmonicProj 5 0 g = 0) (u : ℝ) :
    ∃ X : 𝓛, (⇑X =ᵐ[σ] fun η => u * (f η - ∫ ζ, f ζ ∂σ) - g η) ∧
      (sphericalHarmonic 5 0).starProjection X = 0 ∧
      ∀ i, (sphericalHarmonic 5 (i + 1)).starProjection X =
        u • harmonicProj 5 (i + 1) f - harmonicProj 5 (i + 1) g := by
  let b := hf.toLp f
  let c := hg.toLp g
  let m := harmonicProj 5 0 f
  have hm : m ∈ sphericalHarmonic 5 0 := harmonicProj_mem 5 0 f
  have hb (j : ℕ) : (sphericalHarmonic 5 j).starProjection b = harmonicProj 5 j f :=
    (harmonicProj_of_ae_eq hf.coeFn_toLp.symm).symm
  have hc (j : ℕ) : (sphericalHarmonic 5 j).starProjection c = harmonicProj 5 j g :=
    (harmonicProj_of_ae_eq hg.coeFn_toLp.symm).symm
  refine ⟨u • (b - m) - c, ?_, ?_, fun i => ?_⟩
  · have hb' : ⇑b =ᵐ[σ] f := hf.coeFn_toLp
    have hc' : ⇑c =ᵐ[σ] g := hg.coeFn_toLp
    have hm' : ⇑m =ᵐ[σ] fun _ => ∫ ζ, f ζ ∂σ := self_mode_mean hf
    filter_upwards [Lp.coeFn_sub (u • (b - m)) c, Lp.coeFn_smul u (b - m), Lp.coeFn_sub b m,
      hb', hm', hc'] with η h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, Pi.sub_apply, h₄, h₅, h₆, smul_eq_mul]
  · have hb₀ : (sphericalHarmonic 5 0).starProjection b = m := hb 0
    have hc₀ : (sphericalHarmonic 5 0).starProjection c = 0 := (hc 0).trans hg₀
    simp only [map_sub, map_smul, hb₀, hc₀, Submodule.starProjection_eq_self_iff.mpr hm,
      sub_self, smul_zero]
  · have ho := (sphere_harmonicLadder (d := 5)
      (e := EuclideanSpace.single (0 : Fin 6) 1) (by simp)).orthogonal
    have hp : m ∈ (sphericalHarmonic 5 (i + 1))ᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun y hy => ho (i + 1) 0 (Nat.succ_ne_zero i) y hy m hm
    have hz : (sphericalHarmonic 5 (i + 1)).starProjection m = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) (by simpa using hp)
    simp only [map_sub, map_smul, hb, hc, hz, sub_zero]

/-- Angular coordinates of the field whose contraction occurs in (XY2). -/
theorem self_xy_two_field {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) (u : ℝ) :
    let F := ∫ η : 𝕋, B η ∂σ
    ∃ C : Fin 6 → 𝓛,
      (∀ a, ⇑(C a) =ᵐ[σ] fun η => u * (B η a - F a) - currentOperator B η a) ∧
      (∀ a, (sphericalHarmonic 5 0).starProjection (C a) = 0) ∧
      ∀ i a, (sphericalHarmonic 5 (i + 1)).starProjection (C a) =
        u • harmonicProj 5 (i + 1) (fun η => B η a) -
          harmonicProj 5 (i + 1) (fun η => currentOperator B η a) := by
  intro F
  have cb : Continuous fun η : 𝕋 => B η := continuous_sphere_restrict hB.continuousOn
  have ib := integrable_sphere_of_continuous 5 _ cb
  have hb (a : Fin 6) : MemLp (fun η : 𝕋 => B η a) 2 σ :=
    memLp_of_continuous_sphere ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp cb)
  have hc (a : Fin 6) : MemLp (fun η : 𝕋 => currentOperator B η a) 2 σ :=
    memLp_finsetSum Finset.univ (f := fun k (η : 𝕋) => angularDeriv a k (fun w => B w k) η)
      fun k _ => memLp_angularDeriv a k (g := fun w => B w k)
        (contDiffOn_homExt_CLM_comp (EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ) hB)
  choose C h using fun a => xy_two_component (hb a) (hc a) (self_mode_rotation_zero hB a) u
  refine ⟨C, fun a => ?_, fun a => (h a).2.1, fun i a => (h a).2.2 i⟩
  have hF : (∫ η : 𝕋, B η a ∂σ) = F a := (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm ib
  rw [← hF]
  exact (h a).1

end HarmonicMap
