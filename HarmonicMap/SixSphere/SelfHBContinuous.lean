module

public import HarmonicMap.Defs.SelfHBForm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp

/-!
# Continuity of the angular degree-two forms

III.5D.1 and III.5H.1 of `main.tex`. The contractions in (HB) are
finite sums of continuous linear images. Their squared norms and
the angular terms of (W7) extend to both poles.
-/

open MeasureTheory Set

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

/-- Continuity of the scaled degree step at an arbitrary output degree. -/
theorem self_hb_step_continuous (n : ℕ) (v : ℝ) {b : ℝ → 𝓑}
    (cb : ContinuousOn b (Icc (-1) 1)) :
    ContinuousOn (fun z => v • (∑ k, degreeStep 5 n k (b z k))) (Icc (-1) 1) := by
  have h : ContinuousOn (fun z => ∑ k, degreeStep 5 n k (b z k)) (Icc (-1) 1) :=
    continuousOn_finsetSum _ fun k _ =>
      (degreeStep 5 n k).continuous.comp_continuousOn (continuousOn_pi.mp cb k)
  exact h.const_smul v

/-- Continuity of the sum of squared coordinate norms. -/
theorem self_hb_mass_continuous {b : ℝ → 𝓑} (cb : ContinuousOn b (Icc (-1) 1)) :
    ContinuousOn (fun z => ∑ k, ‖b z k‖ ^ 2) (Icc (-1) 1) :=
  continuousOn_finsetSum _ fun k _ => (continuousOn_pi.mp cb k).norm.pow 2

private theorem hb_choice (odd : Bool) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc (-1) 1)) (hv : ContinuousOn v (Icc (-1) 1)) :
    ContinuousOn (fun z => if odd then u z else v z) (Icc (-1) 1) := by
  cases odd
  · exact hv
  · exact hu

/-- Both parity choices in (HB) give continuous costs on the full height interval. -/
theorem self_hb_continuous (odd : Bool) (p : ℝ) {b T : ℝ → 𝓑}
    (cb : ContinuousOn b (Icc (-1) 1)) (ct : ContinuousOn T (Icc (-1) 1)) :
    ContinuousOn (fun z => selfHBForm odd p (Real.sqrt (1 - z ^ 2)) (b z) (T z))
      (Icc (-1) 1) := by
  let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
  let s := fun z => r z ^ 2
  have cr : ContinuousOn r (Icc (-1) 1) := (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt
  have cs : ContinuousOn s (Icc (-1) 1) := cr.pow 2
  have cY : ContinuousOn (fun z => selfHBY p (r z)) (Icc (-1) 1) := by
    unfold selfHBY
    fun_prop
  have cZ : ContinuousOn (fun z => selfHBZ p (r z)) (Icc (-1) 1) := by
    unfold selfHBZ
    fun_prop
  have cC := hb_choice odd ((continuousOn_const (c := (32.37 : ℝ))).add
    ((continuousOn_const (c := (24.07 : ℝ))).mul cs)) (continuousOn_const (c := (0 : ℝ)))
  have cA := hb_choice odd ((continuousOn_const (c := (21.37 : ℝ))).add
    ((continuousOn_const (c := (18.79 : ℝ))).mul cs)) (continuousOn_const (c := (0 : ℝ)))
  have cD := (self_hb_step_continuous 1 (selfModeV 2)⁻¹ ct).norm.pow 2
  have cE := hb_choice odd (continuousOn_const (c := (0 : ℝ)))
    ((continuousOn_const (c := (5.5 : ℝ))).mul cD)
  have cp := (self_hb_step_continuous 3 (selfModeU 2)⁻¹ cb).norm.pow 2
  have cy := (self_hb_step_continuous 1 (selfModeV 2)⁻¹ cb).norm.pow 2
  have cm := self_hb_mass_continuous cb
  have cN : ContinuousOn (fun z => 6.12 + 12.67 * s z) (Icc (-1) 1) := by fun_prop
  have cB : ContinuousOn (fun z => 6.3536 + 1.14 * s z) (Icc (-1) 1) := by fun_prop
  have ch := ((cY.add cC).mul cy).add ((cZ.add cA).mul (cm.sub cy))
  exact ((ch.add (cN.mul ((cm.sub cp).sub cy))).add (cB.mul (self_hb_mass_continuous ct))).sub cE

/-- The angular cost also varies continuously with the degree-four lowering profile. -/
theorem self_hb_angular_continuous (p : ℝ) {C : ℝ → ℝ} {b : ℝ → 𝓑} {L : ℝ → 𝓛}
    (cc : ContinuousOn C (Icc (-1) 1)) (cb : ContinuousOn b (Icc (-1) 1))
    (cl : ContinuousOn L (Icc (-1) 1)) :
    ContinuousOn (fun z => selfHBAngular p (Real.sqrt (1 - z ^ 2)) (C z) (b z) (L z))
      (Icc (-1) 1) := by
  let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
  let s := fun z => r z ^ 2
  let x := fun z => 1 - s z
  let κ := fun z => 1 + 0.10 * x z
  have cr : ContinuousOn r (Icc (-1) 1) := (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt
  have cs : ContinuousOn s (Icc (-1) 1) := cr.pow 2
  have cx : ContinuousOn x (Icc (-1) 1) := continuousOn_const.sub cs
  have ck : ContinuousOn κ (Icc (-1) 1) := continuousOn_const.add (continuousOn_const.mul cx)
  have ca : ContinuousOn (fun z => 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * x z)) (Icc (-1) 1) := by fun_prop
  have ch : ContinuousOn (fun z => 5.1 * κ z ^ 2 - 4.5 * 0.68 * κ z) (Icc (-1) 1) :=
    (continuousOn_const.mul (ck.pow 2)).sub (continuousOn_const.mul ck)
  have cv : ContinuousOn (fun z => 30.15375 * s z - 3.2385 * s z ^ 2 - 0.14025 * s z ^ 3)
      (Icc (-1) 1) := by fun_prop
  have cd : ContinuousOn (fun z => r z * (39.6812 - 9.8865 * x z)) (Icc (-1) 1) := by fun_prop
  have cp := self_hb_step_continuous 3 (selfModeU 2)⁻¹ cb
  have cy := (self_hb_step_continuous 1 (selfModeV 2)⁻¹ cb).norm.pow 2
  have cm := self_hb_mass_continuous cb
  have cn := (cm.sub (cp.norm.pow 2)).sub cy
  have cS := ((cp.const_smul (selfModeV 4)).sub (cl.const_smul (selfModeU 2))).norm.pow 2
  have c₁ := ca.mul ((continuousOn_const (c := (7 : ℝ))).mul cm)
  have c₂ := ch.mul (cc.sub ((continuousOn_const (c := (5 : ℝ))).mul cm))
  have c₃ := cv.mul (((cy.div_const 6).add cn).add cS)
  have c₄ := ((continuousOn_const (c := (12 : ℝ))).mul ch).mul (cl.norm.pow 2)
  have c₅ := ((continuousOn_const (c := 11.5 * p)).mul cr).mul cm
  have c₆ := (continuousOn_const (c := (2 : ℝ))).mul cm
  have c₇ := ((continuousOn_const (c := (4.42 : ℝ))).mul cr).mul (cp.norm.pow 2)
  exact ((((((c₁.add c₂).sub (cd.mul cm)).add c₃).add c₄).sub c₅).sub c₆).sub c₇

end HarmonicMap
