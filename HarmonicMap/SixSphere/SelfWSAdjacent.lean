module

public import HarmonicMap.Defs.SelfComparison
public import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfAdjacentProfile
import HarmonicMap.SixSphere.SelfAngularAffine
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.Calculus.LinearHomExt
import HarmonicMap.Link.ColumnForms
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The strong part of the adjacent correction

III.4G.4 of `main.tex`. Separate the weak square in (2B.2) while
keeping the two angular averages used in the weak estimate.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

private theorem ws_adjacent_trace (U : ℝ → 𝔽 → 𝔼) (P : 𝔼 →L[ℝ] 𝔽)
    (hs : ∀ z : ℝ, z ^ 2 ≤ 1 → ContDiffOn ℝ ∞ (homExt (U z)) {0}ᶜ)
    (hd : ∀ v : ℝ × 𝕋 → 𝔽, ContinuousOn v 𝕂 →
      ContinuousOn (fun q : ℝ × 𝕋 => fderiv ℝ (homExt (U q.1)) q.2 (v q)) 𝕂) :
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    ContinuousOn (fun q : ℝ × 𝕋 => ∑ i,
      (⟪fderiv ℝ (homExt fun x => P (U q.1 x) - x) q.2 (e i), e i⟫ : ℝ)) 𝕂 := by
  intro e
  have hi : ContDiffOn ℝ ∞ (homExt (fun x : 𝔽 => x)) {0}ᶜ :=
    contDiffOn_homExt_clm (d := 5) (ContinuousLinearMap.id ℝ 𝔽)
  have cw : ContinuousOn (fun q : ℝ × 𝕋 => (q.2 : 𝔽)) 𝕂 :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have ci := (hi.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).comp cw
    (fun q _ => ne_of_mem_sphere q.2.2 one_ne_zero)
  refine continuousOn_finsetSum _ fun i _ => ?_
  have cd := P.continuous.comp_continuousOn (hd (fun _ => e i) continuousOn_const)
  refine ((cd.sub (ci.clm_apply (continuousOn_const (c := e i)))).inner
    (𝕜 := ℝ) (continuousOn_const (c := e i))).congr fun q hq => ?_
  have hu := hasFDerivAt_homExt_sphere (d := 5)
    (hs q.1 ((sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr hq.1))) q.2.2
  have he : fderiv ℝ (homExt fun x => P (U q.1 x) - x) q.2 =
      P.comp (fderiv ℝ (homExt (U q.1)) q.2) - fderiv ℝ (homExt (fun x : 𝔽 => x)) q.2 :=
    ((P.hasFDerivAt.comp _ hu).sub (hasFDerivAt_homExt_sphere (d := 5) hi q.2.2)).fderiv
  rw [he]
  rfl

private theorem ws_adjacent_split (a : 𝔼) (ha : ‖a‖ = 1) (S H K T : ℝ × 𝕋 → ℝ)
    (hs : ContinuousOn S 𝕂) (hh : ContinuousOn H 𝕂) (hk : ContinuousOn K 𝕂)
    (h : ∀ q, T q = S q + (H q - K q)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => ∫ η, S (t, η) ∂σ) ν ∧
      (∫ t, ∫ η, T (t, η) ∂σ ∂ν) = (∫ t, ∫ η, S (t, η) ∂σ ∂ν) +
        ((∫ t, ∫ η, H (t, η) ∂σ ∂ν) - ∫ t, ∫ η, K (t, η) ∂σ ∂ν) := by
  intro ν
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  have iS := self_adjacent_integrable a ha hs
  have iH := self_adjacent_integrable a ha hh
  have iK := self_adjacent_integrable a ha hk
  have iD : Integrable (fun q => H q - K q) (ν.prod σ) := iH.sub iK
  have iT : Integrable T (ν.prod σ) := (iS.add iD).congr (ae_of_all _ fun q => (h q).symm)
  refine ⟨iS.integral_prod_left, ?_⟩
  rw [← integral_prod _ iT, ← integral_prod _ iS, ← integral_prod _ iH, ← integral_prod _ iK,
    ← integral_sub iH iK, ← integral_add iS iD]
  exact integral_congr_ae (ae_of_all _ h)

/-- Remove the weak square from the adjacent integrand and retain its signed contribution. -/
theorem self_ws_adjacent {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let P₀ := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
    let C := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let b := P₀ ((14 : ℝ) • (∫ ξ : 𝕊, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let m := P₀ (sphereAverage u)
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let x := fun t : ℝ => t ^ 2
    let s := fun t => 1 - x t
    let q := fun t => x t - 1 / 7
    let Pq := fun t => m + (21 / 8 * q t) • b
    let W := fun t => (30.15375 - 3.2385 * s t - 0.14025 * (s t) ^ 2) •
      (s t • m + (1 - 1.25 * s t) • b)
    let E := fun t => (2 : ℝ) • W t + (62.4 : ℝ) • Pq t +
      (45 * (-1 + 9.4 * x t - 7.2 * x t ^ 2)) • b
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    let p₀ := fun t w => P₀ (U t w)
    let g₀ := fun t w => (⟪w, p₀ t w⟫ : ℝ)
    let G₀ := fun t w => (⟪conformalField u a (F t w), C w⟫ : ℝ)
    let e' := EuclideanSpace.basisFun (Fin 6) ℝ
    let Tr := fun t w => ∑ i, (⟪fderiv ℝ (homExt fun x => p₀ t x - x) w (e' i), e' i⟫ : ℝ)
    let y := fun t w => (⟪U t w, a'⟫ : ℝ)
    let Q := fun t w => p₀ t w - w
    let N := fun t w => ‖Q t w‖ ^ 2 + y t w ^ 2
    let M := fun t => 63.75 * (1 + 0.10 * t ^ 2) * r t
    let L := fun t : ℝ => (29.71 - 18.175 * t ^ 2) * (1 - t ^ 2)
    let d := fun t : ℝ => (8 + 1.5 * t ^ 2) • b + (8 : ℝ) • v
    let D := fun t : ℝ => (13 + 6 * t ^ 2) • b + (16 : ℝ) • v
    let P := fun t : ℝ => (11 + 77.5 * t ^ 2 + 54 * (t ^ 2) ^ 2) • b + (8 + 112 * t ^ 2) • v
    let J := fun t => E t - (10 : ℝ) • d t + P t - M t • j + L t • j
    let AdjStrong := fun t w => 1 / 2 * ⟪w, J t⟫ * ‖Q t w‖ ^ 2 +
      ⟪Q t w, M t • j + P t - (8 : ℝ) • d t⟫ * (g₀ t w - 1) +
      2 * ⟪Q t w, d t⟫ * Tr t w - 2 * t * ⟪Q t w, D t⟫ * G₀ t w
    let Wj := fun z (η : 𝕋) => (⟪(η : 𝔽), J z⟫ : ℝ)
    let Hj := fun z => ∫ η, 1 / 2 * Wj z η * N z η ∂σ
    let Sj := fun z => ∫ η, 1 / 2 * Wj z η * ‖Q z η‖ ^ 2 ∂σ
    Integrable (fun t => ∫ η : 𝕋, AdjStrong t η ∂σ) ν ∧
      (selfStrongTerms u e f).2 = (∫ t, ∫ η : 𝕋, AdjStrong t η ∂σ ∂ν) +
        ((∫ z, Hj z ∂ν) - ∫ z, Sj z ∂ν) := by
  intro B a a' P₀ C b m v j x s q Pq W E ν r F U p₀ g₀ G₀ e' Tr y Q N M L d D P J
    AdjStrong Wj Hj Sj
  let Adj := fun t w => 1 / 2 * ⟪w, J t⟫ * N t w +
    ⟪Q t w, M t • j + P t - (8 : ℝ) • d t⟫ * (g₀ t w - 1) +
    2 * ⟪Q t w, d t⟫ * Tr t w - 2 * t * ⟪Q t w, D t⟫ * G₀ t w
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨B', hB, h, -⟩ := self_angular_frame e
  obtain ⟨C', hC, -, hadj⟩ := self_strong_basis f
  obtain ⟨-, cv, cd⟩ := self_adjacent_continuous hu B' a h ha
  rw [show ⇑B' = B from funext hB] at cv cd
  have cTr : ContinuousOn (fun q : ℝ × 𝕋 => Tr q.1 q.2) 𝕂 := by
    have ht := ws_adjacent_trace U C'.toContinuousLinearMap.adjoint
      (self_aw_four_profiles hu e f).2.2.2 cd
    rw [show ⇑C'.toContinuousLinearMap.adjoint = P₀ from hadj] at ht
    exact ht
  obtain ⟨cy, cp⟩ := self_aw_coordinates hu e f
  have cw : ContinuousOn (fun q : ℝ × 𝕋 => (q.2 : 𝔽)) 𝕂 :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have cC : Continuous C := by
    rw [← show ⇑C' = C from funext hC]
    exact C'.continuous
  have cG := cv.inner (𝕜 := ℝ) (cC.comp_continuousOn cw)
  have cQ := cp.sub cw
  have cg := cw.inner (𝕜 := ℝ) cp
  have cE : Continuous E := (self_adjacent_profile m b).1
  have cJ : Continuous J := by unfold J d P M L r; fun_prop
  have cW := cw.inner (𝕜 := ℝ) (cJ.comp continuous_fst).continuousOn
  have cV : Continuous (fun t => M t • j + P t - (8 : ℝ) • d t) := by
    unfold M P d r
    fun_prop
  have cD : Continuous D := by unfold D; fun_prop
  have cd' : Continuous d := by unfold d; fun_prop
  have cK : ContinuousOn (fun q : ℝ × 𝕋 => 1 / 2 * Wj q.1 q.2 * ‖Q q.1 q.2‖ ^ 2) 𝕂 :=
    (continuousOn_const.mul cW).mul (cQ.norm.pow 2)
  refine ws_adjacent_split a ha (fun q => AdjStrong q.1 q.2)
    (fun q => 1 / 2 * Wj q.1 q.2 * N q.1 q.2)
    (fun q => 1 / 2 * Wj q.1 q.2 * ‖Q q.1 q.2‖ ^ 2)
    (fun q => Adj q.1 q.2) ?_ ?_ cK ?_
  · exact ((cK.add ((cQ.inner (𝕜 := ℝ) (cV.comp continuous_fst).continuousOn).mul
      (cg.sub continuousOn_const))).add ((continuousOn_const.mul (cQ.inner (𝕜 := ℝ)
        (cd'.comp continuous_fst).continuousOn)).mul cTr)).sub
      (((continuousOn_const.mul continuous_fst.continuousOn).mul
        (cQ.inner (𝕜 := ℝ) (cD.comp continuous_fst).continuousOn)).mul cG)
  · exact (continuousOn_const.mul cW).mul ((cQ.norm.pow 2).add (cy.pow 2))
  · intro q
    unfold Adj AdjStrong Wj
    ring

end HarmonicMap
