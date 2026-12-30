module

public import HarmonicMap.SixSphere.SelfWHLowPoint
public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.Defs.Harmonics
import Mathlib.Tactic.FunProp

/-!
# Integrability of the low angular terms

III.4F.3 of `main.tex`. The reflected contractions are continuous
on the closed height interval. No inverse radial weights are needed.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- All five integrals in the signed estimate for (WH10) exist. -/
theorem self_wh_low_integrable (a : 𝔼) (ha : ‖a‖ = 1) (b Y α : ℝ)
    {D Z V W E O : ℝ → 𝓗} (hd : ContinuousOn D (Icc (-1) 1))
    (hz : ContinuousOn Z (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1))
    (hw : ContinuousOn W (Icc (-1) 1)) (he : ContinuousOn E (Icc (-1) 1))
    (ho : ContinuousOn O (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun z : ℝ => z ^ 2
    let s := fun z => 1 - x z
    let r := fun z => Real.sqrt (s z)
    let C := fun i z => selfAWC i b Y (x z) - α * z * selfAWU i (x z)
    let R := selfWRSixR b Y
    let f := fun z => Real.sqrt 6 • ((2 : ℝ)⁻¹ • (D z + D (-z)) - W z)
    let g := fun z => Real.sqrt 6 • ((2 : ℝ)⁻¹ • (D z - D (-z)))
    let U := fun z => (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z z + Z (-z)) + W z)
    let T := fun z => (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z z - Z (-z)))
    let J := fun z => (10 * s z + 2) * ‖f z‖ ^ 2 + (6 * s z + 1) * ‖g z‖ ^ 2 +
      12 * ‖U z‖ ^ 2 + 15 * ‖T z‖ ^ 2
    let M := fun z => 2 * r z * (C 0 z * ⟪D z, V z⟫ + C 6 z * ⟪Z z, V z⟫)
    let N := fun z => selfWRSixD b Y (x z) * (‖E z‖ ^ 2 + ‖O z‖ ^ 2) -
      2 * (α * z) * selfWRFourC b Y (x z) * ⟪E z, O z⟫
    let L := fun z => 2 * (α * z) * r z * (selfAWU 6 (x z) - selfAWU 0 (x z)) * ⟪E z, W z⟫ +
      2 * r z * (selfAWC 0 b Y (x z) - selfAWC 6 b Y (x z)) * ⟪O z, W z⟫
    let K := fun z => selfWHTenD false (x z) R (α ^ 2) * ‖E z‖ ^ 2 +
      selfWHTenD true (x z) R (α ^ 2) * ‖O z‖ ^ 2 +
      2 * selfWHTenK (x z) R (α ^ 2) * ‖E z‖ * ‖O z‖
    Integrable J ν ∧ Integrable M ν ∧ Integrable N ν ∧ Integrable L ν ∧ Integrable K ν := by
  intro ν x s r C R f g U T J M N L K
  have hn : MapsTo (fun z : ℝ => -z) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hd' : ContinuousOn (fun z => D (-z)) (Icc (-1) 1) :=
    hd.comp continuous_neg.continuousOn hn
  have hz' : ContinuousOn (fun z => Z (-z)) (Icc (-1) 1) :=
    hz.comp continuous_neg.continuousOn hn
  have cx : Continuous x := by unfold x; fun_prop
  have cs : Continuous s := by unfold s; fun_prop
  have cr : Continuous r := cs.sqrt
  have cp (i : ℝ) : Continuous (fun z => selfAWC i b Y (x z)) := by
    unfold selfAWC selfWRSixA
    fun_prop
  have ca (i : ℝ) : Continuous (fun z => selfAWU i (x z)) := by
    unfold selfAWU selfWRU
    fun_prop
  have cc (i) : Continuous (C i) :=
    (cp i).sub ((continuous_const.mul continuous_id').mul (ca i))
  have cf : ContinuousOn f (Icc (-1) 1) :=
    (((hd.add hd').const_smul (2 : ℝ)⁻¹).sub hw).const_smul (Real.sqrt 6)
  have cg : ContinuousOn g (Icc (-1) 1) :=
    ((hd.sub hd').const_smul (2 : ℝ)⁻¹).const_smul (Real.sqrt 6)
  have cu : ContinuousOn U (Icc (-1) 1) :=
    (((hz.add hz').const_smul (2 : ℝ)⁻¹).add hw).const_smul (Real.sqrt 6 / Real.sqrt 5)
  have ct : ContinuousOn T (Icc (-1) 1) :=
    ((hz.sub hz').const_smul (2 : ℝ)⁻¹).const_smul (Real.sqrt 6 / Real.sqrt 5)
  refine ⟨self_pair_integrable a ha ?_, self_pair_integrable a ha ?_,
    self_pair_integrable a ha ?_, self_pair_integrable a ha ?_, self_pair_integrable a ha ?_⟩
  · unfold J
    fun_prop
  · unfold M
    have c₀ := cc 0
    have c₆ := cc 6
    fun_prop
  · unfold N selfWRSixD selfWRFourC selfWRFourB
    fun_prop
  · unfold L selfAWU selfWRU selfAWC selfWRSixA
    fun_prop
  · unfold K selfWHTenD selfWHTenK
    simp only [Bool.false_eq_true, ite_false, ite_true]
    fun_prop

end HarmonicMap
