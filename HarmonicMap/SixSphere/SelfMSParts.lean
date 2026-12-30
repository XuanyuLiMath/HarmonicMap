module

public import HarmonicMap.SixSphere.SelfAdjacentRadial
public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.SixSphere.SelfAKPair
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Moving the weighted derivative in both source terms

III.6B.4 of `main.tex`. The same identity applies to the low mean and to
the full angular shift. The test need not be a scalar function.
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

local notation "𝓦" => (ℝ × 𝕄 × 𝕄)

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Weighted derivative of a column with two varying inputs. -/
theorem self_ms_column (L : 𝓦 →L[ℝ] E →L[ℝ] G) {W : ℝ → 𝓦} {d : ℝ → E}
    {D : 𝓦} {e : E} {r t : ℝ} (hw : HasDerivAt W (r • D) t)
    (hd : HasDerivAt d (r • e) t) :
    HasDerivAt (fun z => L (W z) (d z)) (r • (L D (d t) + L (W t) e)) t := by
  have h := L.hasFDerivAt.comp_hasDerivAt t hw
  refine (h.clm_apply hd).congr_deriv ?_
  have e₁ : L (r • D) (d t) = r • L D (d t) :=
    congrArg (fun M : E →L[ℝ] G => M (d t)) (L.map_smul r D)
  have e₂ : L (W t) (r • e) = r • L (W t) e := (L (W t)).map_smul r e
  exact (congrArg₂ (· + ·) e₁ e₂).trans (smul_add r _ _).symm

/-- The adjoint placement with the variable coefficient differentiated as in (6A.2). -/
theorem self_ms_parts (a : 𝔼) (ha : ‖a‖ = 1)
    (L : 𝓦 →L[ℝ] E →L[ℝ] G) (B : G → H → ℝ)
    (hl : ∀ (x y : G) (q : H) (s : ℝ), B (x + s • y) q = B x q + s * B y q)
    (hc : ∀ {x : ℝ → G} {y : ℝ → H}, ContinuousOn x (Icc (-1) 1) →
      ContinuousOn y (Icc (-1) 1) → ContinuousOn (fun z => B (x z) (y z)) (Icc (-1) 1))
    (hb : ∀ {X : ℝ → G} {Y : ℝ → H} {x : G} {y : H} {r t : ℝ},
      HasDerivAt X (r • x) t → HasDerivAt Y (r • y) t →
      HasDerivAt (fun z => B (X z) (Y z)) (r * (B x (Y t) + B (X t) y)) t)
    {W D : ℝ → 𝓦} {d e c C : ℝ → E} {Q R : ℝ → H} {J : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ContinuousOn d (Icc (-1) 1)) (he : ContinuousOn e (Icc (-1) 1))
    (hc₀ : ContinuousOn c (Icc (-1) 1)) (hc₁ : ContinuousOn C (Icc (-1) 1))
    (hq : ContinuousOn Q (Icc (-1) 1)) (hr : ContinuousOn R (Icc (-1) 1))
    (hj : ContinuousOn J (Icc (-1) 1))
    (dw : ∀ t ∈ Ioo (-1) 1, HasDerivAt W ((1 - t ^ 2)⁻¹ • D t) t)
    (dd : ∀ t ∈ Ioo (-1) 1, HasDerivAt d ((1 - t ^ 2)⁻¹ • e t) t)
    (dq : ∀ t ∈ Ioo (-1) 1, HasDerivAt Q ((1 - t ^ 2)⁻¹ • R t) t)
    (h : ∀ t, c t = C t + (1 - 7 * t ^ 2) • d t + t • e t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun t => J t + B (L (W t) (c t)) (Q t) + t * B (L (D t) (d t)) (Q t)
    let T := fun t => J t + B (L (W t) (C t)) (Q t) - t * B (L (W t) (d t)) (R t)
    Integrable P ν ∧ Integrable T ν ∧ (∫ t, P t ∂ν) = ∫ t, T t ∂ν := by
  intro ν P T
  let f := fun t => B (L (W t) (d t)) (Q t)
  let g := fun t => B (L (D t) (d t) + L (W t) (e t)) (Q t) + B (L (W t) (d t)) (R t)
  have cl {X : ℝ → 𝓦} {Y : ℝ → E} (hx : ContinuousOn X (Icc (-1) 1))
      (hy : ContinuousOn Y (Icc (-1) 1)) :
      ContinuousOn (fun t => L (X t) (Y t)) (Icc (-1) 1) := by fun_prop
  have cf : ContinuousOn f (Icc (-1) 1) := hc (cl hw hd) hq
  have cg : ContinuousOn g (Icc (-1) 1) :=
    (hc ((cl hD hd).add (cl hw he)) hq).add (hc (cl hw hd) hr)
  have df (t : ℝ) (ht : t ∈ Ioo (-1) 1) : HasDerivAt f (g t / (1 - t ^ 2)) t := by
    rw [div_eq_inv_mul]
    exact hb (self_ms_column L (dw t ht) (dd t ht)) (dq t ht)
  have iP : Integrable P ν := self_pair_integrable a ha
    ((hj.add (hc (cl hw hc₀) hq)).add (continuousOn_id.mul (hc (cl hD hd) hq)))
  have iT : Integrable T ν := self_pair_integrable a ha
    ((hj.add (hc (cl hw hc₁) hq)).sub (continuousOn_id.mul (hc (cl hw hd) hr)))
  refine ⟨iP, iT, sub_eq_zero.mp ?_⟩
  rw [← integral_sub iP iT]
  refine Eq.trans ?_ (self_adjacent_radial a ha cf cg df 1 0).2
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [P, T, f, g]
  have h₁ (x y : G) (q : H) : B (x + y) q = B x q + B y q := by
    simpa only [one_smul, one_mul] using hl x y q 1
  rw [h t, map_add, map_add, map_smul, map_smul, hl, hl, h₁]
  ring

end HarmonicMap
