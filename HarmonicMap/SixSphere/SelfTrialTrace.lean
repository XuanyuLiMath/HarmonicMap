module

public import HarmonicMap.Link.Array
import Mathlib.Tactic.Ring

/-!
# The unscaled part of the trial trace

III.2A.3–4, `main.tex` lines 10604–10629 and 10753–10818. Expand the full
array before adjusting the seventh column. The two rotation profiles
remain arbitrary smooth fields.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

/-- All ten pairings of the two rotations, six-axis derivative and projection. -/
theorem self_trial_trace {u v w : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ)
    (T : 𝔼 →L[ℝ] 𝔼) (h a d α : ℝ) :
    let H := reducedTrace (d := 6) 6 h u
    let B := reducedBilin (d := 6) 6 h u
    H (fun ξ => v ξ + (-d) • u ξ + α • w ξ) (a • T) =
      H v 0 + a ^ 2 * H 0 T + d ^ 2 * H u 0 + α ^ 2 * H w 0 +
      2 * a * B v 0 0 T - 2 * d * (B v 0 u 0 + a * B 0 T u 0) +
      2 * α * (B v 0 w 0 + a * B 0 T w 0 - d * B u 0 w 0) := by
  intro H B
  have hU := hu.contDiffOn
  let Z : 𝔼 → 𝔼 := 0
  have hz : ContDiffOn ℝ ∞ (homExt Z) {0}ᶜ := contDiffOn_const
  have h₀ : ContDiffOn ℝ ∞ (homExt fun ξ => v ξ + (-d) • u ξ) {0}ᶜ :=
    hv.add (hU.const_smul (-d))
  have e₁ := reducedTrace_add_smul hU 6 h α h₀ hw (a • T) 0
  have e₂ := reducedTrace_add_smul hU 6 h (-d) hv hU (a • T) 0
  have e₃ := reducedTrace_add_smul hU 6 h a hv hz 0 T
  have e₄ := reducedBilin_add_smul_left hU 6 h (-d) hv hU hw (a • T) 0 0
  have e₅ := reducedBilin_add_smul_left hU 6 h a hv hz hw 0 T 0
  have e₆ := reducedBilin_add_smul_left hU 6 h a hv hz hU 0 T 0
  simp only [Z, Pi.zero_apply, smul_zero, zero_add, add_zero] at e₁ e₂ e₃ e₄ e₅ e₆
  unfold H B
  rw [e₁, e₂, e₃, e₄, e₅, e₆]
  ring

end HarmonicMap
