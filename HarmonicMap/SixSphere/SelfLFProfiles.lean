module

public import HarmonicMap.SixSphere.SelfAKLinkProfiles
public import HarmonicMap.SixSphere.SelfAKFrame

/-!
# The six radial profiles of the linear field

III.6A.4 and III.6B.1 of `main.tex`. The angular frame supplies the
transpose constraints, including at the two poles. Removing the
fixed symmetric coefficient preserves its trace constraint.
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

/-- The hypotheses for the linear rows of (EV1) at an arbitrary smooth link. -/
theorem self_lf_profiles {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (h₀ : ℝ) (S₀ : 𝕄)
    (hs : S₀ᵀ = S₀) (ht : S₀.trace = 0) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let Z := fun z (w : 𝔽) => ι (r z • w) + z • a
    let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₁₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
    let E₁ := fun z => (1 / 2 : ℝ) • (D₁₁ z - D₁₁ (-z))
    let h := fun t => h₀ - selfAKTrace (O t)
    let S := fun t => selfAKSym (O t) - S₀
    let N := fun t => selfAKSkew (O t)
    let h' := fun t => -selfAKTrace (E₁ t)
    let S' := fun t => selfAKSym (E₁ t)
    let N' := fun t => selfAKSkew (E₁ t)
    ContinuousOn h (Icc (-1) 1) ∧ ContinuousOn h' (Icc (-1) 1) ∧
      ContinuousOn S (Icc (-1) 1) ∧ ContinuousOn N (Icc (-1) 1) ∧
      ContinuousOn S' (Icc (-1) 1) ∧ ContinuousOn N' (Icc (-1) 1) ∧
      (∀ t, (S t)ᵀ = S t ∧ (S t).trace = 0 ∧ (N t)ᵀ = -N t) ∧
      ∀ t, (S' t)ᵀ = S' t ∧ (S' t).trace = 0 ∧ (N' t)ᵀ = -N' t := by
  intro ι a r Z M₁ D₁₁ O E₁ h S N h' S' N'
  obtain ⟨cs, cn, ch, cd, -⟩ := self_ak_link_profiles hu e f 1
  simp only [one_smul] at cs cn ch cd
  obtain ⟨A, B, H, ha, hb, hh⟩ := self_ak_frame_maps
  refine ⟨continuousOn_const.sub ch, ?_, cs.sub continuousOn_const, cn, ?_, ?_, ?_, ?_⟩
  · unfold h'
    rw [← hh]
    exact (H.continuous.comp_continuousOn cd).neg
  · unfold S'
    rw [← ha]
    exact A.continuous.comp_continuousOn cd
  · unfold N'
    rw [← hb]
    exact B.continuous.comp_continuousOn cd
  · intro t
    obtain ⟨hs', ht', hn', -⟩ := self_ak_frame (O t)
    unfold S
    rw [transpose_sub, hs', hs, trace_sub, ht', ht, sub_zero]
    exact ⟨rfl, rfl, hn'⟩
  · intro t
    obtain ⟨hs', ht', hn', -⟩ := self_ak_frame (E₁ t)
    exact ⟨hs', ht', hn'⟩

end HarmonicMap
