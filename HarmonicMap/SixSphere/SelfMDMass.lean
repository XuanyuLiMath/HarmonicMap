module

public import HarmonicMap.Defs.SelfMD
public import HarmonicMap.SixSphere.SelfMDPrice
public import HarmonicMap.SixSphere.SelfMCRows
public import HarmonicMap.SixSphere.SelfMCCongr
public import HarmonicMap.SixSphere.SelfMCMass
public import HarmonicMap.SixSphere.SelfLVContinuous
public import HarmonicMap.SixSphere.SelfLZMassTrace
public import HarmonicMap.SixSphere.SelfMDMassLower
public import HarmonicMap.SixSphere.SelfMDMassUpper
public import HarmonicMap.SixSphere.SelfMDMassSkew

/-!
# All four full norm estimates in (EV7)

III.6B.3 of `main.tex`. The four estimates are applied
to entries from the same pair of angular columns.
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

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- Bound the integrated price with arbitrary nonnegative weights. -/
theorem self_md_mass (a : 𝔼) (ha : ‖a‖ = 1)
    {h h' : ℝ → ℝ} {S N S' N' : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hs : ContinuousOn S (Icc (-1) 1))
    (hn : ContinuousOn N (Icc (-1) 1)) (hh' : ContinuousOn h' (Icc (-1) 1))
    (hs' : ContinuousOn S' (Icc (-1) 1)) (hn' : ContinuousOn N' (Icc (-1) 1))
    (ce : ∀ t, h (-t) = h t ∧ S (-t) = S t ∧ N (-t) = N t)
    (cd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt h (h' t / (1 - t ^ 2)) t ∧
      (∀ i j, HasDerivAt (fun z => S z i j) (S' t i j / (1 - t ^ 2)) t) ∧
      ∀ i j, HasDerivAt (fun z => N z i j) (N' t i j / (1 - t ^ 2)) t)
    {w y z n : ℝ} (hw : 1 < w) (hy : 0 ≤ y) (hz : 0 ≤ z) (hn₀ : 0 ≤ n) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let X := fun B V t => selfLVColumn B V t (h t) (S t) (N t) (h' t) (S' t) (N' t)
    (∫ t, Real.sqrt (1 - t ^ 2) * h t ∂ν) = 0 →
    (∀ i j, (∫ t, Real.sqrt (1 - t ^ 2) * S t i j ∂ν) = 0) →
    (∀ i j, (∫ t, Real.sqrt (1 - t ^ 2) * N t i j ∂ν) = 0) →
    (∫ t, selfLUPair w y z n (X 1 0 t) (X 0 1 t) ∂ν) ≤
      selfMDFull ν w y z n h S N h' S' N' := by
  intro ν X mh ms mn
  have h₁ := self_lv_continuous 1 0 hh hs hn hh' hs' hn'
  have h₂ := self_lv_continuous 0 1 hh hs hn hh' hs' hn'
  rw [← self_mc_mass a ha w y z n X h₁ h₂]
  rw [self_mc_rows (selfLZMass ν) (self_mc_congr a ha).2 w y z n h h' S N S' N']
  exact self_md_price hw hy hz hn₀
    (self_lz_mass_trace a ha hh hh' (fun t ht => (cd t ht).1) (fun t _ => (ce t).1) mh)
    (self_md_mass_lower a ha hs hs' (fun t ht => (cd t ht).2.1) (fun t _ => (ce t).2.1) ms)
    (self_md_mass_upper a ha hs hs' (fun t ht => (cd t ht).2.1) (fun t _ => (ce t).2.1) ms)
    (self_md_mass_skew a ha hn hn' (fun t ht => (cd t ht).2.2) (fun t _ => (ce t).2.2) mn)

end HarmonicMap
