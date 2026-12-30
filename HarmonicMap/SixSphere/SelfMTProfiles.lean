module

public import HarmonicMap.SixSphere.SelfAKFrame
public import HarmonicMap.SixSphere.SelfAKLinkMatrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import HarmonicMap.SixSphere.SelfAKEvenMeridian
import HarmonicMap.SixSphere.SelfAngularFrame
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The joint derivative of the three centered profiles

III.6B.4 of `main.tex`. Differentiate the same matrix as
in (EV1) without choosing individual matrix entries.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The derivative in the product space for the three linear profiles of a smooth link. -/
theorem self_mt_profiles {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (h₀ : ℝ) (S₀ : 𝕄) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let Z := fun z (w : 𝔽) => ι (r z • w) + z • a
    let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₁₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
    let E₁ := fun z => (1 / 2 : ℝ) • (D₁₁ z - D₁₁ (-z))
    let h := fun t => h₀ - selfAKTrace (O t)
    let S := fun t => selfAKSym (O t) - S₀
    let N := fun t => selfAKSkew (O t)
    let h' := fun t => -selfAKTrace (E₁ t)
    let S' := fun t => selfAKSym (E₁ t)
    let N' := fun t => selfAKSkew (E₁ t)
    let W := fun t => (h t, S t, N t)
    let D := fun t => (h' t, S' t, N' t)
    ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt W ((1 - t ^ 2)⁻¹ • D t) t := by
  intro ι a r Z M₁ D₁₁ O E₁ h S N h' S' N' W D t ht
  obtain ⟨B, hB, hb, -⟩ := self_angular_frame e
  have hm := self_ak_link_matrix hu B a hb (e.norm_eq_one _) (fun i => f i.castSucc)
  rw [show ⇑B = ι from funext hB] at hm
  obtain ⟨cM, cD, hd⟩ := hm
  obtain ⟨-, -, -, hO⟩ := self_ak_even_meridian cM cD hd
  change ∀ t ∈ Ioo (-1) 1, HasDerivAt O ((1 - t ^ 2)⁻¹ • E₁ t) t at hO
  obtain ⟨A, J, C, hA, hJ, hC⟩ := self_ak_frame_maps
  let k := (1 - t ^ 2)⁻¹
  have hs : HasDerivAt S (k • S' t) t := by
    unfold S S'
    rw [← hA, ← A.map_smul]
    exact (A.hasFDerivAt.comp_hasDerivAt t (hO t ht)).sub_const S₀
  have hn : HasDerivAt N (k • N' t) t := by
    unfold N N'
    rw [← hJ, ← J.map_smul]
    exact J.hasFDerivAt.comp_hasDerivAt t (hO t ht)
  have hh : HasDerivAt h (k • h' t) t := by
    unfold h h'
    rw [← hC, smul_neg, ← C.map_smul]
    exact (C.hasFDerivAt.comp_hasDerivAt t (hO t ht)).const_sub h₀
  exact hh.prodMk (hs.prodMk hn)

end HarmonicMap
