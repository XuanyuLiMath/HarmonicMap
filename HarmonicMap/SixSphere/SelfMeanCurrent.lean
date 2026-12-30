module

public import HarmonicMap.SixSphere.SelfTargetContinuous
import HarmonicMap.SixSphere.SelfTargetProduct
import HarmonicMap.Sphere.FirstMoment
import Mathlib.Tactic.Ring

/-!
# Elimination of the mean correction current

III.2B.1, `main.tex` lines 10918–10934. Use the product derivative
and apply (2A.2) directly to N_w, the linear combination of the two
profiles in the paper.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem mean_current_algebra (z b₀ h K c τ y Y R L : ℝ) :
    let x := z ^ 2
    let s := 1 - x
    let k := 1 + b₀ * x
    let w := h + (x - 1 / 7) * K
    let N := (5 - 2.25 * c + 5 * b₀) / 3 - b₀ * s
    let J := τ * Y - y * R
    let W := (21.25 * x - 31.25 / 7) * k + 20 * b₀ * x * s
    let G := z * k * (τ * Y + y * R) + ((1 - 8 * x) * k + s * z * (2 * b₀ * z)) * τ * y
    let P := (s * (2 * b₀ * z) - 3 * z * N) * J + N * L
    5 * (k * τ) * (14 * (x - 1 / 7) * K * y + 6.25 * (w * y) - 2 * (2 * z * K * Y)) +
      (c * (2 * 2.25 * K)) * (z * J) =
      ((31.25 * k * h + W * K) * τ * y - 2 * K * (N * L)) -
        (10 * K) * G + (2 * K) * P := by
  intro x s k w N J W G P
  unfold G P W J N w k s x
  ring

/-- The product and rotation identities give the mixed density of (AE). -/
theorem self_mean_current {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (a b : 𝔼) (ha : ‖a‖ = 1) (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0)
    (b₀ h K c : ℝ) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let x := fun ξ => z ξ ^ 2
    let s := fun ξ => 1 - x ξ
    let k := fun ξ => 1 + b₀ * x ξ
    let w := fun ξ => h + (x ξ - 1 / 7) * K
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let Y := fun ξ => (⟪conformalField u a ξ, b⟫ : ℝ)
    let J := fun ξ => τ ξ * Y ξ - y ξ * ⟪conformalField u a ξ, T ξ⟫
    let L := fun ξ => 2 * s ξ * ⟪conformalField u (T.adjoint (u ξ)) ξ, b⟫ +
      2 * z ξ * τ ξ * Y ξ - 5 * τ ξ * y ξ
    let N := fun ξ => (5 - 2.25 * c + 5 * b₀) / 3 - b₀ * s ξ
    let W := fun ξ => (21.25 * x ξ - 31.25 / 7) * k ξ + 20 * b₀ * x ξ * s ξ
    let M := fun ξ => (31.25 * k ξ * h + W ξ * K) * τ ξ * y ξ - 2 * K * (N ξ * L ξ)
    let A := fun ξ => 5 * (k ξ * τ ξ) * (14 * (x ξ - 1 / 7) * K * y ξ +
      6.25 * (w ξ * y ξ) - 2 * (2 * z ξ * K * Y ξ))
    Integrable (fun ξ : 𝕊 => M ξ) μ ∧
      (∫ ξ : 𝕊, A ξ ∂μ) + c * (2 * 2.25 * K * ∫ ξ : 𝕊, z ξ * J ξ ∂μ) =
        ∫ ξ : 𝕊, M ξ ∂μ := by
  intro z x s k w τ y Y J L N W M A
  let φ := fun t : ℝ => 1 + b₀ * t ^ 2
  let ψ := fun t : ℝ => (5 - 2.25 * c + 5 * b₀) / 3 - b₀ * (1 - t ^ 2)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  have hψ : ContDiff ℝ ∞ ψ :=
    contDiff_const.sub (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))
  have dφ (t : ℝ) : deriv φ t = 2 * b₀ * t := by
    have hd := (hasDerivAt_const t (1 : ℝ)).add
      ((hasDerivAt_const t b₀).mul ((hasDerivAt_id' t).pow 2))
    rw [show deriv φ t = _ from hd.deriv]
    norm_num
    ring
  have dψ (t : ℝ) : deriv ψ t = 2 * b₀ * t := by
    have hd := (hasDerivAt_const t ((5 - 2.25 * c + 5 * b₀) / 3)).sub
      ((hasDerivAt_const t b₀).mul
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2)))
    rw [show deriv ψ t = _ from hd.deriv]
    norm_num
    ring
  let g := fun ξ => z ξ * k ξ * τ ξ * y ξ
  let G := fun ξ => fderiv ℝ (homExt g) ξ a - 6 * (z ξ * g ξ)
  let P := fun ξ => (s ξ * deriv ψ (z ξ) - 3 * z ξ * N ξ) * J ξ + N ξ * L ξ
  have hz : ContDiffOn ℝ ∞ (homExt z) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have ht : ContDiffOn ℝ ∞ (homExt τ) {0}ᶜ := hu.contDiffOn.inner ℝ (contDiffOn_homExt_clm T)
  have hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ :=
    ((hz.mul (hφ.comp_contDiffOn hz)).mul ht).mul hy
  have cz := continuous_sphere_restrict hz.continuousOn
  have cx : Continuous (fun ξ : 𝕊 => x ξ) := cz.pow 2
  have cs : Continuous (fun ξ : 𝕊 => s ξ) := continuous_const.sub cx
  have ck : Continuous (fun ξ : 𝕊 => k ξ) := hφ.continuous.comp cz
  have cn : Continuous (fun ξ : 𝕊 => N ξ) := hψ.continuous.comp cz
  have cw : Continuous (fun ξ : 𝕊 => W ξ) :=
    (((continuous_const.mul cx).sub continuous_const).mul ck).add
      ((continuous_const.mul cx).mul cs)
  obtain ⟨cj, cl⟩ := self_target_continuous hu a b T
  have cm : Continuous (fun ξ : 𝕊 => 31.25 * k ξ * h + W ξ * K) :=
    ((continuous_const.mul ck).mul continuous_const).add (cw.mul continuous_const)
  have cy := continuous_sphere_restrict hy.continuousOn
  have ct := continuous_sphere_restrict ht.continuousOn
  have iM : Integrable (fun ξ : 𝕊 => M ξ) μ :=
    integrable_sphere_of_continuous 6 _
      (((cm.mul ct).mul cy).sub (continuous_const.mul (cn.mul cl)))
  have iJ : Integrable (fun ξ : 𝕊 => z ξ * J ξ) μ :=
    integrable_sphere_of_continuous 6 _ (cz.mul cj)
  have cd := (hψ.continuous_deriv (by simp)).comp cz
  have iP : Integrable (fun ξ : 𝕊 => P ξ) μ :=
    integrable_sphere_of_continuous 6 _
      ((((cs.mul cd).sub ((continuous_const.mul cz).mul cn)).mul cj).add (cn.mul cl))
  have iD : Integrable (fun ξ : 𝕊 => fderiv ℝ (homExt g) ξ a) μ :=
    integrable_sphere_of_continuousOn 6 _
      ((hg.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply
        continuousOn_const)
  have ig : Integrable (fun ξ : 𝕊 => z ξ * g ξ) μ :=
    integrable_sphere_of_continuous 6 _ (cz.mul (continuous_sphere_restrict hg.continuousOn))
  have iG : Integrable (fun ξ : 𝕊 => G ξ) μ := iD.sub (ig.const_mul _)
  have hG : (∫ ξ : 𝕊, G ξ ∂μ) = 0 := by
    unfold G
    rw [integral_sub iD (ig.const_mul _), integral_const_mul]
    exact sub_eq_zero.mpr (by
      simpa only [Nat.cast_ofNat, z] using sphere_integral_fderiv_homExt_apply (d := 6) hg a)
  have hP : (∫ ξ : 𝕊, P ξ ∂μ) = 0 := self_target_profile hu hharm a b ha T hT ψ hψ
  have i₁ : Integrable (fun ξ : 𝕊 => M ξ - 10 * K * G ξ) μ := iM.sub (iG.const_mul _)
  have i₂ : Integrable (fun ξ : 𝕊 => M ξ - 10 * K * G ξ + 2 * K * P ξ) μ :=
    i₁.add (iP.const_mul _)
  have he (ξ : 𝕊) : A ξ = M ξ - 10 * K * G ξ + 2 * K * P ξ -
      c * (2 * 2.25 * K) * (z ξ * J ξ) := by
    apply eq_sub_iff_add_eq.mpr
    have hg' := self_target_product hu a b ha T hT φ hφ ξ.property
    dsimp only at hg'
    rw [dφ] at hg'
    have he' : G ξ = z ξ * k ξ * (τ ξ * Y ξ + y ξ * ⟪conformalField u a ξ, T ξ⟫) +
        ((1 - 8 * x ξ) * k ξ + s ξ * z ξ * (2 * b₀ * z ξ)) * τ ξ * y ξ := by
      unfold G
      rw [← mul_assoc]
      exact hg'
    unfold P
    rw [he', dψ]
    exact mean_current_algebra (z ξ) b₀ h K c (τ ξ) (y ξ) (Y ξ)
      ⟪conformalField u a ξ, T ξ⟫ (L ξ)
  refine ⟨iM, ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall he),
    integral_sub i₂ (iJ.const_mul _), integral_add i₁ (iP.const_mul _),
    integral_sub iM (iG.const_mul _), integral_const_mul (10 * K),
    integral_const_mul (2 * K), integral_const_mul, hG, hP]
  ring

end HarmonicMap
