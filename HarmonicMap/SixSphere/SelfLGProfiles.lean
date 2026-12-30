module

public import HarmonicMap.SixSphere.SelfAKFrame
public import HarmonicMap.SixSphere.SelfAKLinkMatrix
import HarmonicMap.SixSphere.SelfAKApply
import HarmonicMap.SixSphere.SelfAKEvenMeridian
import HarmonicMap.SixSphere.SelfAngularFrame
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Even profiles and their weighted derivatives

III.6B.1 of `main.tex`, (EV1)–(EV2). Reflect the first matrix moment
before taking its trace, symmetric and skew parts. The constant shifts
preserve parity and disappear from the derivatives.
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

/-- Parity and scalar derivative laws for the three linear profiles of a smooth link. -/
theorem self_lg_profiles {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    (∀ t : ℝ, h (-t) = h t ∧ S (-t) = S t ∧ N (-t) = N t) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt h (h' t / (1 - t ^ 2)) t ∧
        (∀ i j, HasDerivAt (fun z => S z i j) (S' t i j / (1 - t ^ 2)) t) ∧
        ∀ i j, HasDerivAt (fun z => N z i j) (N' t i j / (1 - t ^ 2)) t := by
  intro ι a r Z M₁ D₁₁ O E₁ h S N h' S' N'
  obtain ⟨B, hB, hb, -⟩ := self_angular_frame e
  have hm := self_ak_link_matrix hu B a hb (e.norm_eq_one _) (fun i => f i.castSucc)
  rw [show ⇑B = ι from funext hB] at hm
  obtain ⟨cM, cD, hd⟩ := hm
  obtain ⟨-, -, he, hO⟩ := self_ak_even_meridian cM cD hd
  change ∀ t, O (-t) = O t at he
  change ∀ t ∈ Ioo (-1) 1, HasDerivAt O ((1 - t ^ 2)⁻¹ • E₁ t) t at hO
  refine ⟨fun t => ?_, fun t ht => ?_⟩
  · simp only [h, S, N, he, and_self]
  obtain ⟨A, J, C, hA, hJ, hC⟩ := self_ak_frame_maps
  refine ⟨?_, fun i j => ?_, fun i j => ?_⟩
  · have hc := C.hasFDerivAt.comp_hasDerivAt t (hO t ht)
    have eq : C ((1 - t ^ 2)⁻¹ • E₁ t) = (1 - t ^ 2)⁻¹ * C (E₁ t) :=
      C.map_smul _ _
    unfold h h'
    rw [← hC, neg_div, div_eq_inv_mul, ← eq]
    exact hc.const_sub h₀
  · unfold S S'
    rw [← hA]
    exact (self_ak_entry_derivative A hO i j t ht).sub_const (S₀ i j)
  · unfold N N'
    rw [← hJ]
    exact self_ak_entry_derivative J hO i j t ht

end HarmonicMap
