module

public import HarmonicMap.Defs.ConformalField
public import HarmonicMap.SixSphere.SelfPairProjection
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.SixSphere.SelfJCMeridian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Radial parity of the projected link

III.5D.2 and 5G.1 of `main.tex`. Reflect before angular projection to
match the cubic square. Differentiating reverses the reflection sign.
-/

open Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "𝕂" => (Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋))

private theorem reflected (i : ℕ) (c : ℝ) (g D : ℝ → 𝕋 → ℝ)
    (hg : ContinuousOn g.uncurry 𝕂) (hD : ContinuousOn D.uncurry 𝕂)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ η, HasDerivAt (fun z => g z η) (D t η / (1 - t ^ 2)) t) :
    let x := fun t => harmonicProj 5 i (fun η => 1 / 2 * (g t η + c * g (-t) η))
    let X := fun t => harmonicProj 5 i (fun η => 1 / 2 * (D t η - c * D (-t) η))
    ContinuousOn x (Icc (-1) 1) ∧ ContinuousOn X (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t := by
  have hr : MapsTo (fun x : ℝ × 𝕋 => (-x.1, x.2)) 𝕂 𝕂 :=
    fun _ hx => ⟨⟨neg_le_neg hx.1.2, neg_le.mp hx.1.1⟩, hx.2⟩
  have cr := (continuous_fst.neg.prodMk continuous_snd :
    Continuous (fun x : ℝ × 𝕋 => (-x.1, x.2))).continuousOn (s := 𝕂)
  refine self_pair_projection i (f := fun t η => 1 / 2 * (g t η + c * g (-t) η))
    (D := fun t η => 1 / 2 * (D t η - c * D (-t) η))
    (continuousOn_const.mul (hg.add (continuousOn_const.mul (hg.comp cr hr))))
    (continuousOn_const.mul (hD.sub (continuousOn_const.mul (hD.comp cr hr)))) ?_
  intro t ht η
  have hn : -t ∈ Ioo (-1 : ℝ) 1 := ⟨neg_lt_neg ht.2, neg_lt.mp ht.1⟩
  have hh := (hd (-t) hn η).comp t (hasDerivAt_id' t).neg
  have he := ((hd t ht η).add (hh.const_mul c)).const_mul (1 / 2 : ℝ)
  simp only [Function.comp_def, neg_sq] at he
  rw [show 1 / 2 * (D t η - c * D (-t) η) / (1 - t ^ 2) =
    1 / 2 * (D t η / (1 - t ^ 2) + c * (D (-t) η / (1 - t ^ 2) * -1)) by ring]
  exact he

/-- Negative and positive signs select odd and even latitude dependence respectively. -/
theorem self_ec_profile {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : ℝ) (i : ℕ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun t k => harmonicProj 5 i (fun η : 𝕋 => F t η k)
    let X := fun t k => harmonicProj 5 i (fun η : 𝕋 => D t η k)
    ContinuousOn x (Icc (-1) 1) ∧ ContinuousOn X (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t := by
  intro B a r Z q d F D x X
  obtain ⟨B', hB, h, -⟩ := self_angular_frame e
  have h₀ : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨cU, cD, -⟩ := self_adjacent_continuous hu B' a h h₀
  rw [show ⇑B' = B from funext hB] at cU cD
  have hp (k : Fin 6) : ContinuousOn (fun t => x t k) (Icc (-1) 1) ∧
      ContinuousOn (fun t => X t k) (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun z => x z k) ((1 - t ^ 2)⁻¹ • X t k) t := by
    have cη : ContinuousOn (fun p : ℝ × 𝕋 => (p.2 : 𝔽) k) 𝕂 :=
      ((EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).continuousOn
    refine reflected i c (fun t η => q t η k) (fun t η => d t η k)
      ((cU.inner (𝕜 := ℝ) (continuousOn_const (c := f k.castSucc))).sub cη)
      (cD.inner (𝕜 := ℝ) (continuousOn_const (c := f k.castSucc))) ?_
    intro t ht η
    have hj := (self_jc_meridian hu B' a h h₀ (f k.castSucc) η).2.2 t ht
    rw [show ⇑B' = B from funext hB] at hj
    exact hj.sub_const ((η : 𝔽) k)
  exact ⟨continuousOn_pi.mpr (fun k => (hp k).1), continuousOn_pi.mpr (fun k => (hp k).2.1),
    fun t ht => hasDerivAt_pi.mpr fun k => (hp k).2.2 t ht⟩

end HarmonicMap
