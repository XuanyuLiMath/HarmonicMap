module

public import HarmonicMap.SixSphere.SelfHDOne
public import HarmonicMap.SixSphere.SelfHDSpread
public import HarmonicMap.SixSphere.SelfHDMean
public import HarmonicMap.SixSphere.SelfHDIntegrable
public import HarmonicMap.SixSphere.SelfAKLowerProfile
public import HarmonicMap.SixSphere.SelfAKLowerSlice
public import HarmonicMap.SixSphere.SelfAKMatched
public import HarmonicMap.Defs.SelfHDLow
import HarmonicMap.SixSphere.SelfAngularL2
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAKLinkFamily
import Mathlib.Tactic.Choose

/-!
# Integrability of the retained angular terms

III.5B of `main.tex`. The cubic projection varies continuously in height. Use
its orthogonality to identify the even integrand, including the linear term.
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

private theorem hd_low_sum {ν : Measure ℝ} {F D : ℝ → 𝔽 → 𝔽} {b v : 𝔽}
    {p : ℝ} {T : 𝕄} {odd : Bool}
    (h₀ : Integrable (fun t => selfHDMean (F t) (D t) t) ν)
    (h₁ : Integrable (fun t => selfHDOne (F t) (D t) t T odd) ν)
    (h₂ : Integrable (fun t => selfHDTwo (F t) (D t) t p) ν)
    (hm : Integrable (fun t => selfHDMixed (F t) t T) ν)
    (hp : ∀ i, Integrable (fun t => selfHDPair (F t) (D t) t b v i) ν) :
    Integrable (fun t => selfHDLow (F t) (D t) t b v p T odd) ν :=
  (((h₀.add h₁).add h₂).add hm).add (((hp 0).add (hp 1)).add (hp 2))

/-- Integrability for the two height parities, with the matched multiplier in (AX5). -/
theorem self_hd_low {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let p := fun t w => P (u (Z t w))
    let q := fun t w => p t w - w
    let d := fun t w => P (conformalField u a (Z t w))
    let b := P ((14 : ℝ) • (∫ ξ : 𝕊, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let m := P (sphereAverage u)
    let v := m + (0.2 : ℝ) • b
    let F := fun (c : ℝ) t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun (c : ℝ) t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
    let p₀ := 52 * ‖S₀‖ / 6.85
    let T := (54 : ℝ) • S₀
    Integrable (fun t => selfHDLow (F 1 t) (D 1 t) t b v p₀ T true) ν ∧
    Integrable (fun t => selfHDLow (F (-1) t) (D (-1) t) t b v p₀ T false) ν := by
  intro B a r Z P p q d b m v F D ν M₀ ρ₀ S₀ p₀ T
  obtain ⟨hs, ht, -⟩ := self_ak_matched_scale α
  change S₀ᵀ = S₀ at hs
  change S₀.trace = 0 at ht
  have hT : Tᵀ = T := by unfold T; rw [transpose_smul, hs]
  have ht' : T.trace = 0 := by unfold T; rw [trace_smul, ht, smul_zero]
  have hi : ∀ᵐ t ∂ν, t ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t h
    exact abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp h).le)
  constructor
  · obtain ⟨im, ix, -⟩ := self_hd_mean_even hu e f T
    obtain ⟨i₂, ip, -⟩ := self_hd_integrable hu e f 1 b v p₀
    refine hd_low_sum im ?_ i₂ ix ip
    obtain ⟨hf, cf⟩ := self_ak_link_family hu e f 1
    have hex (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ∃ X : 𝕄, Xᵀ = X ∧ X.trace = 0 ∧
        ∀ Y : 𝕄, Yᵀ = Y → Y.trace = 0 →
          (∫ η : 𝕋, ⟪degreePart 5 3 (F 1 t) η - selfAKLower X η, selfAKLower Y η⟫ ∂σ) = 0 := by
      obtain ⟨X, hx, hx₀, -, -, -, he⟩ := self_ak_lower_slice (F 1 t) (hf t ht)
      exact ⟨X, hx, hx₀, he⟩
    choose! X hx using hex
    have cx : ContinuousOn X (Icc (-1) 1) := self_ak_lower_profile (F := F 1) hf
      (self_angular_l2_projection (F := F 1) cf 3).1 (fun t ht => (hx t ht).1)
      (fun t ht => (hx t ht).2.1) (fun t ht => (hx t ht).2.2)
    obtain ⟨iv, hv⟩ := self_hd_one_even hu e f T hT ht' X cx hx
    refine (iv.sub (self_hd_spread hu e f α).1).congr ?_
    filter_upwards [hi] with t ht
    exact sub_eq_of_eq_add (hv t ht).symm
  · obtain ⟨im, ix, -⟩ := self_hd_mean_odd hu e f T
    obtain ⟨i₂, ip, -⟩ := self_hd_integrable hu e f (-1) b v p₀
    refine hd_low_sum im ?_ i₂ ix ip
    obtain ⟨iv, hv⟩ := self_hd_one_odd hu e f T hT ht'
    exact iv.congr (hi.mono fun t ht => (hv t ht).symm)

end HarmonicMap
