module

public import HarmonicMap.SixSphere.SelfWHHighContinuous
import HarmonicMap.SixSphere.SelfWHStrongTail
import HarmonicMap.SixSphere.SelfAWFourMatched
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp

/-!
# Integrating the strong costs and mixed series

III.4E.2, (AW3) of `main.tex` lines 15225–15244. The strong costs and
individual mixed terms are continuous on the closed height interval.
For the full series, use the integrated identity (4C.4).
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

/-- The cost of the strong displacement and the mixed series are integrable in height. -/
theorem self_wh_strong_integral {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (β Y α : ℝ) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (B (r z • w) + z • a)
    let p := fun z w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U z w, f i.castSucc⟫ : ℝ))
    let g := fun z i (η : 𝕋) => p z η i - (η : 𝔽) i
    let D := fun n i z => harmonicProj 5 n (g z i)
    let V := fun n z => harmonicProj 5 n (fun η : 𝕋 => ⟪U z η, f (Fin.last 6)⟫)
    let Z := fun n j z => ∑ k, degreeStep 5 (n + 1) k (D j k z)
    let A := fun n z => (selfModeU n)⁻¹ • Z n n z
    let C := fun i (z : ℝ) => selfAWC i β Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let T := fun (n : ℕ) z => C (-(n : ℝ)) z * ⟪Z n n z, V (n + 1) z⟫ +
      C ((n : ℝ) + 6) z * ⟪Z n (n + 2) z, V (n + 1) z⟫
    let M := fun n z => ∑ i : Fin 6, ‖D n i z‖ ^ 2
    let S := fun z => 4.42 * r z * ‖A 2 z‖ ^ 2 + 5.6 * ‖A 3 z‖ ^ 2 +
      2 * M 2 z + 2 * M 3 z + 15.3 * (∑' i, M (i + 4) z)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable S ν ∧ (∀ n, Integrable (fun z => 2 * r z * T n z) ν) ∧
      Integrable (fun z => 2 * r z * ∑' n, T n z) ν := by
  intro B a r U p g D V Z A C T M S ν
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cr : ContinuousOn r (Icc (-1) 1) := by unfold r; fun_prop
  obtain ⟨hd, hm, ht⟩ := self_wh_strong_tail hu e f
  have hc (n) : ContinuousOn (A n) (Icc (-1) 1) ∧ ContinuousOn (T n) (Icc (-1) 1) :=
    self_wh_high_continuous hu e f β Y α hd n
  refine ⟨self_pair_integrable a ha ?_, fun n => self_pair_integrable a ha ?_, ?_⟩
  · have h₂ := ((continuousOn_const (c := (4.42 : ℝ))).mul cr).mul ((hc 2).1.norm.pow 2)
    have h₃ := (continuousOn_const (c := (5.6 : ℝ))).mul ((hc 3).1.norm.pow 2)
    have hM (n) := (continuousOn_const (c := (2 : ℝ))).mul (hm n)
    exact (((h₂.add h₃).add (hM 2)).add (hM 3)).add
      ((continuousOn_const (c := (15.3 : ℝ))).mul ht)
  · exact ((continuousOn_const (c := (2 : ℝ))).mul cr).mul (hc n).2
  · exact (self_aw_four_matched hu e f β Y α).2.2.2.1

end HarmonicMap
