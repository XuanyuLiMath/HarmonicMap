module

public import HarmonicMap.SixSphere.SelfOSPairLink
public import HarmonicMap.SixSphere.SelfOSPairMass
public import HarmonicMap.SixSphere.SelfOSPairTail
public import HarmonicMap.SixSphere.SelfOSPayments
public import HarmonicMap.SixSphere.SelfWSRotation
public import HarmonicMap.SixSphere.SelfAKLinkFamily
public import HarmonicMap.SixSphere.SelfECProfile
import HarmonicMap.SixSphere.SelfAKNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The signed interaction on the whole link

III.4G.4 of `main.tex`. The angular tail of (4G.1) costs 2.13
on each parity by III.5B.1. Keep the signed pairings at degrees
one and two for (FI25) and (HB).
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Split (4G.1), charging each degree at least three once in each parity. -/
theorem self_os_pair_integral {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {α m : ℝ} (hd : |α * m| ≤ 2.13) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let p := fun t w => P (u (Z t w))
    let q := fun t w => p t w - w
    let Ω := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let F := fun z => ∫ η : 𝕋, ⟪u (Z z η), Ω (η : 𝔽)⟫ ∂σ
    let Fs := fun z => ∫ η : 𝕋, p z η ∂σ
    let R' := fun z (η : 𝕋) => p z η - F z • (η : 𝔽) - Fs z
    let S' := fun z => ∫ η, ⟪(1 / 2 : ℝ) • (R' z η + R' (-z) η),
      (1 / 2 : ℝ) • (R' z η - R' (-z) η)⟫ ∂σ
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let A := fun t => (1 / 2 : ℝ) • (A₀ t + A₀ (-t))
    let H := fun t => (selfAKSym (O t) * (selfAKSym (A t))ᵀ).trace +
      (selfAKSkew (O t) * (selfAKSkew (A t))ᵀ).trace
    let b := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
    let c := fun t w => (1 / 2 : ℝ) • (q t w + (1 : ℝ) • q (-t) w)
    let B := fun n t k => harmonicProj 5 n (fun η : 𝕋 => b t η k)
    let X := fun n t k => harmonicProj 5 n (fun η : 𝕋 => c t η k)
    let J := fun n t => ∑ i, ⟪B n t i, X n t i⟫
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let δ := α * m
    let I := fun t => 2 * δ * t * H t
    let L := fun t => 2 * δ * t * J 2 t
    let Y := fun t => ∑' i : ℕ, ∑ k, ‖B (i + 3) t k‖ ^ 2
    let W := fun t => ∑' i : ℕ, ∑ k, ‖X (i + 3) t k‖ ^ 2
    Integrable I ν ∧ Integrable L ν ∧ Integrable Y ν ∧ Integrable W ν ∧
      |2 * α * (∫ t, t * m * S' t ∂ν) - (∫ t, I t ∂ν) - (∫ t, L t ∂ν)| ≤
        2.13 * ((∫ t, Y t ∂ν) + ∫ t, W t ∂ν) := by
  intro ι a r Z P p q Ω F Fs R' S' A₀ O A H b c B X J ν δ I L Y W
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have iS : Integrable (fun t => t * m * S' t) ν := (self_ws_rotation hu e f m).1
  have iY : Integrable Y ν :=
    self_pair_integrable a ha (self_os_pair_mass hu e f (-1) 3)
  have iW : Integrable W ν :=
    self_pair_integrable a ha (self_os_pair_mass hu e f 1 3)
  have iI : Integrable I ν := by
    obtain ⟨cs, cn, -⟩ := self_ak_link_profiles hu e f (-1)
    obtain ⟨ca, cd, -⟩ := self_ak_link_profiles hu e f 1
    simp only [neg_one_smul, ← sub_eq_add_neg] at cs cn
    simp only [one_smul] at ca cd
    exact self_pair_integrable a ha ((continuousOn_const.mul continuousOn_id).mul
      ((self_ak_trace_continuous cs ca).add (self_ak_trace_continuous cn cd)))
  have iL : Integrable L ν := by
    have cb : ContinuousOn (B 2) (Icc (-1) 1) := (self_ec_profile hu e f (-1) 2).1
    have cx : ContinuousOn (X 2) (Icc (-1) 1) := (self_ec_profile hu e f 1 2).1
    have cj : ContinuousOn (J 2) (Icc (-1) 1) := by
      refine continuousOn_finsetSum _ fun k _ => ?_
      exact ((continuous_apply k).comp_continuousOn cb).inner
        ((continuous_apply k).comp_continuousOn cx)
    exact self_pair_integrable a ha ((continuousOn_const.mul continuousOn_id).mul cj)
  have ik : Integrable (fun t => 2 * α * (t * m * S' t) - I t) ν :=
    (iS.const_mul _).sub iI
  refine ⟨iI, iL, iY, iW, ?_⟩
  rw [← integral_const_mul, ← integral_sub (iS.const_mul _) iI, ← integral_sub ik iL,
    ← integral_add iY iW, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (ik.sub iL).abs ((iY.add iW).const_mul _) ?_)
  filter_upwards [(self_angular_poles a ha).1] with t ht
  have ht' : |t| ≤ 1 := (sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht).le
  have h : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp ht'
  have hs := (hasSum_nat_add_iff' 1).mpr (self_os_pair_link hu e f t h)
  rw [Finset.sum_range_one] at hs
  have hj : (∑' i : ℕ, J (i + 3) t) = S' t - H t - J 2 t := hs.tsum_eq
  have hc : |2 * δ * t * (∑' i : ℕ, J (i + 3) t)| ≤ 2.13 * (Y t + W t) :=
    self_os_pair_tail (b := b t) (c := c t) ((self_ak_link_family hu e f (-1)).1 t h)
      ((self_ak_link_family hu e f 1).1 t h) hd ht'
  rw [hj] at hc
  refine le_trans (le_of_eq ?_) hc
  change |2 * α * (t * m * S' t) - I t - L t| = _
  unfold I L δ
  congr 1
  ring

end HarmonicMap
