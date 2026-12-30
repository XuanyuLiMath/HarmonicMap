module

public import HarmonicMap.Defs.ConformalField
public import HarmonicMap.Sphere.ProjectionParity
import HarmonicMap.Link.ColumnForms
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Antipodal splitting of a scalar link coordinate

III.4E.3, `main.tex` lines 15336–15350. Differentiating the antipodal
pullback reverses the sign of the axial derivative. The round harmonic
projections of the two parts select the corresponding degree parities.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1

/-- Smoothness, axial derivatives and round projections of the two parity parts. -/
theorem self_cyl_parity {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (w a : 𝔼) :
    let y := fun ξ => (⟪u ξ, w⟫ : ℝ)
    let E := fun ξ => (y ξ + y (-ξ)) / 2
    let O := fun ξ => (y ξ - y (-ξ)) / 2
    ContDiffOn ℝ ∞ (homExt E) {0}ᶜ ∧ ContDiffOn ℝ ∞ (homExt O) {0}ᶜ ∧
      (∀ ξ ∈ sphere (0 : 𝔼) 1,
        fderiv ℝ (homExt E) ξ a =
          (⟪conformalField u a ξ, w⟫ - ⟪conformalField u a (-ξ), w⟫) / 2 ∧
        fderiv ℝ (homExt O) ξ a =
          (⟪conformalField u a ξ, w⟫ + ⟪conformalField u a (-ξ), w⟫) / 2) ∧
      (∀ j, harmonicProj 6 j (fun ξ : 𝕊 => E ξ) =
        if Even j then harmonicProj 6 j (fun ξ : 𝕊 => y ξ) else 0) ∧
      (∀ j, harmonicProj 6 j (fun ξ : 𝕊 => O ξ) =
        if Even j then 0 else harmonicProj 6 j (fun ξ : 𝕊 => y ξ)) := by
  intro y E O
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have hn := contDiffOn_homExt_comp_neg hy
  have he : E = fun x => 1 / 2 * (y x + y (-x)) := by funext x; unfold E; ring
  have ho : O = fun x => 1 / 2 * (y x - y (-x)) := by funext x; unfold O; ring
  rw [he, ho]
  refine ⟨(hy.add hn).const_smul (1 / 2 : ℝ), (hy.sub hn).const_smul (1 / 2 : ℝ),
    ?_, harmonicProj_evenPart hy, ?_⟩
  · intro ξ hξ
    have hξ' : -ξ ∈ sphere (0 : 𝔼) 1 := by
      simpa [mem_sphere_zero_iff_norm] using hξ
    have dy (x : 𝔼) (hx : x ∈ sphere (0 : 𝔼) 1) :
        fderiv ℝ (homExt y) x a = ⟪conformalField u a x, w⟫ := by
      have h₁ := hasFDerivAt_homExt_sphere hu.contDiffOn hx
      refine (congrArg (fun L => L a) (h₁.inner ℝ (hasFDerivAt_const w x)).fderiv).trans ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, zero_apply, inner_zero_right, zero_add]
      rfl
    have h₁ := hasFDerivAt_homExt_sphere hy hξ
    have h₂ := hasFDerivAt_homExt_sphere hy hξ'
    have dn : HasFDerivAt (homExt fun x => y (-x)) (-(fderiv ℝ (homExt y) (-ξ))) ξ := by
      have hN : HasFDerivAt (fun x : 𝔼 => -x) (-(ContinuousLinearMap.id ℝ 𝔼)) ξ :=
        (hasFDerivAt_id (𝕜 := ℝ) ξ).neg
      have hD : -(fderiv ℝ (homExt y) (-ξ)) =
          (fderiv ℝ (homExt y) (-ξ)).comp (-(ContinuousLinearMap.id ℝ 𝔼)) := by
        ext v
        simp
      rw [show (homExt fun x => y (-x)) = homExt y ∘ (fun x : 𝔼 => -x)
        from funext (homExt_comp_neg y), hD]
      exact h₂.comp ξ hN
    constructor
    · refine (congrArg (fun L => L a) ((h₁.add dn).const_smul (1 / 2 : ℝ)).fderiv).trans ?_
      rw [smul_apply, smul_eq_mul, add_apply, neg_apply, dy _ hξ, dy _ hξ']
      ring
    · refine (congrArg (fun L => L a) ((h₁.sub dn).const_smul (1 / 2 : ℝ)).fderiv).trans ?_
      rw [smul_apply, smul_eq_mul, sub_apply, neg_apply, dy _ hξ, dy _ hξ']
      ring
  · intro j
    have h₁ := memLp_sphere_of_continuousOn_homExt 6 y hy.continuousOn
    have h₂ := memLp_sphere_of_continuousOn_homExt 6 (fun ξ => y (-ξ)) hn.continuousOn
    have e : (fun ξ : 𝕊 => 1 / 2 * (y ξ - y (-ξ))) =
        fun ξ : 𝕊 => 1 / 2 * y ξ + -(1 / 2) * y (-ξ) := by funext ξ; ring
    rw [e, harmonicProj_linear_combo (1 / 2) (-(1 / 2)) h₁.coeFn_toLp.symm h₂.coeFn_toLp.symm,
      harmonicProj_neg hy j, smul_smul, ← add_smul]
    split_ifs with hj
    · rw [hj.neg_one_pow]; norm_num
    · rw [(Nat.not_even_iff_odd.mp hj).neg_one_pow]; norm_num

end HarmonicMap
