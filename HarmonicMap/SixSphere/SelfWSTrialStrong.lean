module

public import HarmonicMap.SixSphere.SelfAWFourProfiles
public import HarmonicMap.Defs.CurrentOperator
public import HarmonicMap.Defs.SelfWRWeight
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.SixSphere.SelfAWFourTangent
import HarmonicMap.Link.ColumnForms
import Mathlib.Tactic.FunProp

/-!
# Continuity of the strong part of (W7)

III.4G.4 of `main.tex`. Differentiate the projected angular displacement
before forming the gradient norm and the angular current.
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
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

private theorem ws_trial_current (q : ℝ → 𝔽 → 𝔽)
    (hs : ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffOn ℝ ∞ (homExt (q t)) {0}ᶜ)
    (hd : ∀ v : 𝔽, ContinuousOn (fun x : ℝ × 𝕋 => fderiv ℝ (homExt (q x.1)) x.2 v) 𝕂) :
    ContinuousOn (fun x : ℝ × 𝕋 => currentOperator (q x.1) x.2) 𝕂 := by
  have hc (j : Fin 6) : ContinuousOn (fun x : ℝ × 𝕋 => (x.2 : 𝔽) j) 𝕂 :=
    (EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ).continuous.comp_continuousOn
      (continuous_subtype_val.comp continuous_snd).continuousOn
  have hD (k : Fin 6) (v : 𝔽) : ContinuousOn
      (fun x : ℝ × 𝕋 => fderiv ℝ (homExt fun w => q x.1 w k) x.2 v) 𝕂 := by
    let P := (EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ)
    refine (P.continuous.comp_continuousOn (hd v)).congr fun x hx => ?_
    have h := hasFDerivAt_homExt_sphere (d := 5) (hs x.1 hx.1) x.2.2
    exact congrArg (fun L : 𝔽 →L[ℝ] ℝ => L v) (P.hasFDerivAt.comp (x.2 : 𝔽) h).fderiv
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℝ)).comp_continuousOn
    (f := fun x : ℝ × 𝕋 => fun i => currentOperator (q x.1) x.2 i) ?_
  refine continuousOn_pi.mpr fun a => ?_
  change ContinuousOn (fun x : ℝ × 𝕋 => ∑ k, angularDeriv a k (fun w => q x.1 w k) x.2) 𝕂
  exact continuousOn_finsetSum _ fun k _ => ((hc a).mul (hD k _)).sub ((hc k).mul (hD k _))

private theorem ws_trial_differential (U : ℝ → 𝔽 → 𝔼) (L : 𝔼 →L[ℝ] 𝔽)
    (hU : ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffOn ℝ ∞ (homExt (U t)) {0}ᶜ)
    (cd : ∀ w : 𝔽, ContinuousOn (fun x : ℝ × 𝕋 => fderiv ℝ (homExt (U x.1)) x.2 w) 𝕂) :
    let q := fun z η => L (U z η) - η
    ContinuousOn (fun x : ℝ × 𝕋 => gradNormSq (homExt (q x.1)) x.2) 𝕂 ∧
      ContinuousOn (fun x : ℝ × 𝕋 => currentOperator (q x.1) x.2) 𝕂 := by
  intro q
  have hs (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ContDiffOn ℝ ∞ (homExt (q t)) {0}ᶜ := by
    exact (self_aw_four_smooth (hU t ht) 0 L).2
  have cw : ContinuousOn (fun x : ℝ × 𝕋 => (x.2 : 𝔽)) 𝕂 :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have hd (w : 𝔽) : ContinuousOn (fun x : ℝ × 𝕋 => fderiv ℝ (homExt (q x.1)) x.2 w) 𝕂 := by
    let id' := ContinuousLinearMap.id ℝ 𝔽
    have ci : ContinuousOn (fun x : ℝ × 𝕋 => fderiv ℝ (homExt id') x.2 w) 𝕂 := by
      refine ((continuousOn_const (c := w)).sub ((cw.inner (𝕜 := ℝ)
        (continuousOn_const (c := w))).smul cw)).congr fun x _ => ?_
      exact conformalField_clm id' w x.2.2
    refine ((L.continuous.comp_continuousOn (cd w)).sub ci).congr
      fun x hx => ?_
    have h₁ := L.hasFDerivAt.comp (x.2 : 𝔽) (hasFDerivAt_homExt_sphere (hU x.1 hx.1) x.2.2)
    have h₂ := hasFDerivAt_homExt_sphere (contDiffOn_homExt_clm (d := 5) id') x.2.2
    exact congrArg (fun M : 𝔽 →L[ℝ] 𝔽 => M w) (h₁.sub h₂).fderiv
  have cg : ContinuousOn (fun x : ℝ × 𝕋 => gradNormSq (homExt (q x.1)) x.2) 𝕂 :=
    continuousOn_finsetSum _ fun i _ => (hd (stdOrthonormalBasis ℝ 𝔽 i)).norm.pow 2
  exact ⟨cg, ws_trial_current q hs hd⟩

/-- The strong bracket of (W7) extends continuously to both poles of the cylinder. -/
theorem self_ws_trial_strong {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let n := e (Fin.last 6)
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let s := fun z : ℝ => 1 - z ^ 2
    let r := fun z => Real.sqrt (s z)
    let X := fun (z : ℝ) (η : 𝔽) => G (r z • η) + z • n
    let U := fun z η => u (X z η)
    let P := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
    let p := fun z η => P (U z η)
    let q := fun z η => p z η - η
    let g := fun z η => (⟪η, p z η⟫ : ℝ)
    let v := fun z η => p z η - g z η • η
    let κ := fun z : ℝ => 1 + 0.10 * z ^ 2
    let J := fun z => s z * (5.25 * κ z ^ 2 - 4 * 0.10 * z ^ 2 * κ z + 4 * 0.10 ^ 2 * z ^ 2 * s z)
    let A := fun z : ℝ =>
      5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) + 1.14 * (1 - 7 * z ^ 2)
    let B := fun z => selfWRBc + 1.14 * s z
    let D₀ := fun z => r z * (39.6812 - 9.8865 * z ^ 2)
    let lam := fun z => 5.1 * κ z ^ 2 - 4.5 * 0.68 * κ z
    let F := conformalField u n
    let S := fun z (η : 𝕋) => B z * ‖P (F (X z η))‖ ^ 2 +
      A z * (gradNormSq (homExt (q z)) η - 5 * ‖q z η‖ ^ 2) +
      lam z * ⟪q z η, currentOperator (q z) η - (5 : ℝ) • q z η⟫ -
      D₀ z * ‖q z η‖ ^ 2 + 5.1 * J z * ‖v z η‖ ^ 2
    ContinuousOn S.uncurry 𝕂 := by
  intro n G s r X U P p q g v κ J A B D₀ lam F S
  obtain ⟨I, hI, hi, -⟩ := self_angular_frame e
  obtain ⟨C, -, -, hC⟩ := self_strong_basis f
  let L := C.toContinuousLinearMap.adjoint
  have hL : ⇑L = P := hC
  have cP : Continuous P := by rw [← hL]; exact L.continuous
  obtain ⟨-, cf, cd⟩ := self_adjacent_continuous hu I n hi (e.norm_eq_one _)
  rw [show ⇑I = G from funext hI] at cf cd
  have hU (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ContDiffOn ℝ ∞ (homExt (U t)) {0}ᶜ :=
    (self_aw_four_profiles hu e f).2.2.2 t ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht))
  have hdiff : ContinuousOn (fun x : ℝ × 𝕋 => gradNormSq (homExt (q x.1)) x.2) 𝕂 ∧
      ContinuousOn (fun x : ℝ × 𝕋 => currentOperator (q x.1) x.2) 𝕂 := by
    unfold q p
    rw [← hL]
    exact ws_trial_differential U L hU (fun w => cd (fun _ => w) continuousOn_const)
  obtain ⟨cg, ct⟩ := hdiff
  have cw : ContinuousOn (fun x : ℝ × 𝕋 => (x.2 : 𝔽)) 𝕂 :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have cp : ContinuousOn (fun x : ℝ × 𝕋 => p x.1 x.2) 𝕂 := (self_aw_coordinates hu e f).2
  have cq : ContinuousOn (fun x : ℝ × 𝕋 => q x.1 x.2) 𝕂 := cp.sub cw
  have cv : ContinuousOn (fun x : ℝ × 𝕋 => v x.1 x.2) 𝕂 :=
    cp.sub ((cw.inner (𝕜 := ℝ) cp).smul cw)
  have cF : ContinuousOn (fun x : ℝ × 𝕋 => P (F (X x.1 x.2))) 𝕂 := cP.comp_continuousOn cf
  have cb : Continuous B := by unfold B s; fun_prop
  have ca : Continuous A := by unfold A; fun_prop
  have cl : Continuous lam := by unfold lam κ; fun_prop
  have cj : Continuous J := by unfold J κ s; fun_prop
  have cD : Continuous D₀ := by unfold D₀ r s; fun_prop
  have c {h : ℝ → ℝ} (ch : Continuous h) :
      ContinuousOn (fun x : ℝ × 𝕋 => h x.1) 𝕂 := (ch.comp continuous_fst).continuousOn
  exact (((((c cb).mul (cF.norm.pow 2)).add
    ((c ca).mul (cg.sub ((continuousOn_const (c := (5 : ℝ))).mul (cq.norm.pow 2))))).add
    ((c cl).mul (cq.inner (𝕜 := ℝ) (ct.sub ((continuousOn_const (c := (5 : ℝ))).smul cq))))).sub
    ((c cD).mul (cq.norm.pow 2))).add
      (((continuousOn_const (c := (5.1 : ℝ))).mul (c cj)).mul (cv.norm.pow 2))

end HarmonicMap
