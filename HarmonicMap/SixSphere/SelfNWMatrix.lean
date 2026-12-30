module

public import HarmonicMap.SixSphere.SelfNGSigned
public import HarmonicMap.SixSphere.SelfNMLow
public import HarmonicMap.SixSphere.SelfNMRYB
public import HarmonicMap.SixSphere.SelfNMRYV
public import HarmonicMap.SixSphere.SelfNMRAB
public import HarmonicMap.SixSphere.SelfNMRAV
public import HarmonicMap.SixSphere.SelfNMRNB
public import HarmonicMap.SixSphere.SelfNMRNV
public import HarmonicMap.SixSphere.SelfNMNYB
public import HarmonicMap.SixSphere.SelfNMNYV
public import HarmonicMap.SixSphere.SelfNMNNB
public import HarmonicMap.SixSphere.SelfNMNNV
public import HarmonicMap.SixSphere.SelfNWThree
public import HarmonicMap.SixSphere.SelfNWFive
public import HarmonicMap.SixSphere.SelfNWSeven
public import HarmonicMap.SixSphere.SelfNWProjR
public import HarmonicMap.SixSphere.SelfNWProjN
public import HarmonicMap.SixSphere.SelfNWEntryR
public import HarmonicMap.SixSphere.SelfNWEntryN
public import HarmonicMap.SixSphere.SelfNUClose
public import HarmonicMap.SixSphere.SelfNUQuartic
import Mathlib.Tactic.Positivity

/-!
# The two projected matrix sources

III.7B.7–8 of `main.tex`. Restore the matrices of (FL2)
from the signed coefficients. The symmetric profile includes
the correction for the constant shift.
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
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- The matrix enclosures (FI15–16) and the two squared tails (FI17). -/
theorem self_nw_matrix (a : 𝔼) (ha : ‖a‖ = 1) (b v m : 𝔽) (hm : v = m + (0.2 : ℝ) • b)
    (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 0.0203) (u : ℝ)
    {g c : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) (hc : 0 ≤ c) (hc' : c ≤ 3) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := 52 * ‖S‖ / 6.85
    let δ := 0.05 + 0.19 * p ^ 2
    let F := selfMSForm ν p g δ c h u b v m S
    p ≤ 1 → selfNWData ν S b v (fun t => selfMRSym F t + (2 * u) • S) (selfMRSkew F) := by
  intro ν p δ F hp
  have hp₀ : 0 ≤ p := by dsimp only [p]; positivity
  obtain ⟨u₁, u₂, v₁, v₂, j₁, j₂, k₁, k₂, hr, hA, hD⟩ :=
    self_ng_signed a ha b v hh hh' S hp₀ hp hg hg' hc hc'
  obtain ⟨x, hx, hX⟩ := self_nm_rbb a ha
  obtain ⟨y, hy, hY⟩ := self_nm_rbv a ha
  obtain ⟨z, hz, hZ⟩ := self_nm_rvv a ha
  obtain ⟨w, hw, hW⟩ := self_nm_nbv a ha
  obtain ⟨r₁₃, r₁₅, r₁₇, hr₁₃, hr₁₅, hr₁₇, hr₁⟩ := self_nm_ryb a ha
  obtain ⟨r₂₃, r₂₅, r₂₇, hr₂₃, hr₂₅, hr₂₇, hr₂⟩ := self_nm_ryv a ha
  obtain ⟨a₁₃, a₁₅, a₁₇, ha₁₃, ha₁₅, ha₁₇, ha₁⟩ := self_nm_rab a ha
  obtain ⟨a₂₃, a₂₅, a₂₇, ha₂₃, ha₂₅, ha₂₇, ha₂⟩ := self_nm_rav a ha
  obtain ⟨b₁₃, b₁₅, b₁₇, hb₁₃, hb₁₅, hb₁₇, hb₁⟩ := self_nm_rnb a ha
  obtain ⟨b₂₃, b₂₅, b₂₇, hb₂₃, hb₂₅, hb₂₇, hb₂⟩ := self_nm_rnv a ha
  obtain ⟨n₁₃, n₁₅, n₁₇, hn₁₃, hn₁₅, hn₁₇, hn₁⟩ := self_nm_nyb a ha
  obtain ⟨n₂₃, n₂₅, n₂₇, hn₂₃, hn₂₅, hn₂₇, hn₂⟩ := self_nm_nyv a ha
  obtain ⟨d₁₃, d₁₅, d₁₇, hd₁₃, hd₁₅, hd₁₇, hd₁⟩ := self_nm_nnb a ha
  obtain ⟨d₂₃, d₂₅, d₂₇, hd₂₃, hd₂₅, hd₂₇, hd₂⟩ := self_nm_nnv a ha
  have h₃ := self_nw_three S b v (x := (x.1, y.1, z.1)) hr
    hr₁₃ hr₂₃ ha₁₃ ha₂₃ hb₁₃ hb₂₃ hn₁₃ hn₂₃ hd₁₃ hd₂₃
    ⟨hx.1, hy.1, hz.1⟩ hw.1
  have h₅ := self_nw_five S b v (x := (x.2.1, y.2.1, z.2.1)) hr
    hr₁₅ hr₂₅ ha₁₅ ha₂₅ hb₁₅ hb₂₅ hn₁₅ hn₂₅ hd₁₅ hd₂₅
    ⟨hx.2.1, hy.2.1, hz.2.1⟩ hw.2.1
  obtain ⟨hR₇, hN₇⟩ := self_nw_seven S b v hs ht hp (x := (x.2.2, y.2.2, z.2.2)) hr
    hr₁₇ hr₂₇ ha₁₇ ha₂₇ hb₁₇ hb₂₇ hn₁₇ hn₂₇ hd₁₇ hd₂₇
    ⟨hx.2.2, hy.2.2, hz.2.2⟩ hw.2.2
  have hR := self_nw_proj_r a ha S hs ht hp b v hr hX hY hZ hr₁ hr₂ ha₁ ha₂ hb₁ hb₂
  have hN := self_nw_proj_n a ha S hs ht hp b v hr hW hn₁ hn₂ hd₁ hd₂
  have eR := self_nw_entry_r ν p g δ c h u b v m hm S hs ht u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ hA hD
  have eN := self_nw_entry_n ν p g δ c h u b v m hm S hs ht u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ hA hD
  obtain ⟨qr, qn⟩ := self_nu_quartic ‖b‖ ‖v‖ (norm_nonneg _) (norm_nonneg _)
  refine ⟨_, _, _, _, h₃, h₅, ?_, ?_⟩
  · exact self_nu_close a ha (G := fun t => selfMRSym F t + (2 * u) • S) eR hR₇ qr hR
  · exact self_nu_close a ha (G := selfMRSkew F) eN hN₇ qn hN

end HarmonicMap
