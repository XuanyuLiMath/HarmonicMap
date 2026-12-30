module

public import HarmonicMap.SixSphere.SelfLSAngular
public import HarmonicMap.SixSphere.SelfLSProfiles
public import HarmonicMap.SixSphere.SelfLMMaps

/-!
# Continuous angular sources on the closed interval

III.6B.3 of `main.tex`. The fixed and varying sources use
the same angular components as the quadratic. The formula
for the derivative row includes its factor of height.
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

/-- Continuity of the fixed source in (EV9). -/
theorem self_ls_fixed_continuous (b v : 𝔽) (h₀ : ℝ) (S₀ : 𝕄) :
    ContinuousOn (selfLSFixed b v h₀ S₀) (Icc (-1) 1) := by
  obtain ⟨hw, hd, ha, hn, -⟩ := self_ls_profiles b v h₀
  obtain ⟨L, hL⟩ := self_ls_line
  have hs := continuousOn_const (s := Icc (-1 : ℝ) 1) (c := S₀)
  unfold selfLSFixed
  simp_rw [← hL]
  exact (L.continuous.comp_continuousOn (hw.add (self_ls_angular hs hd).1)).prodMk
    ((self_ls_angular hs ha).2.1.prodMk (self_ls_angular hs hn).2.2)

/-- Continuity of the source in (6A.3), including the terms in the weighted derivative. -/
theorem self_ls_source_continuous (b v : 𝔽) {h h' : ℝ → ℝ} {S N S' N' : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hs : ContinuousOn S (Icc (-1) 1))
    (hn : ContinuousOn N (Icc (-1) 1)) (hh' : ContinuousOn h' (Icc (-1) 1))
    (hs' : ContinuousOn S' (Icc (-1) 1)) (hn' : ContinuousOn N' (Icc (-1) 1)) :
    ContinuousOn (fun t => selfLSSource b v (h t) (S t) (N t) (h' t) (S' t) (N' t) t)
      (Icc (-1) 1) := by
  obtain ⟨-, -, -, -, hu, hm, ht, ha, hc, hd⟩ := self_ls_profiles b v 0
  have ht' : ContinuousOn (fun t => (2 : ℝ) • selfPairD b v t) (Icc (-1) 1) :=
    (continuousOn_const (c := (2 : ℝ))).smul hd
  have ha' : ContinuousOn (fun t => (-2 * selfLCNu t) • selfPairD b v t) (Icc (-1) 1) :=
    ((continuousOn_const (c := (-2 : ℝ))).mul hc).smul hd
  exact (self_ls_continuous hh hs hn hu hm ht ha hc).add (continuousOn_id.smul
    (self_ls_continuous hh' hs' hn' (continuousOn_const (c := 0))
      (continuousOn_const (c := 0)) ht' ha' hc))

/-- The same changes of angular coordinates preserve continuity of the quadratic. -/
theorem self_ls_components {B : ℝ → 𝓑} (hb : ContinuousOn B (Icc (-1) 1)) :
    ContinuousOn (fun t => selfLSComponents (B t)) (Icc (-1) 1) := by
  obtain ⟨Y, A, N, hY, hA, hN⟩ := self_lm_maps
  unfold selfLSComponents
  refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ (continuousOn_pi.mpr fun i => ?_))
  · simp_rw [← hY]
    exact Y.continuous.comp_continuousOn hb
  · simp_rw [← hA]
    exact A.continuous.comp_continuousOn hb
  · simp_rw [← hN]
    exact (N i).continuous.comp_continuousOn hb

end HarmonicMap
