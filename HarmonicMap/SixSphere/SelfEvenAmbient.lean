module

public import HarmonicMap.Defs.SelfEven
public import HarmonicMap.Defs.QuadraticSplit
import HarmonicMap.SixSphere.WeightedMean
import HarmonicMap.Sphere.ProjectionParity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The ambient quadratic and its normalized matrix

III.3A.1 and III.3C.2, `main.tex` lines 11811–11816 and 12495–12514.
The fourth moment in the quadratic split fixes the conversion between
the ambient operator and the matrix used in (3C.2).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Squared matrix entries in the same source frame for both normalizations. -/
theorem self_even_ambient {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : Fin 7 → 𝔼 →L[ℝ] 𝔼} {h : Fin 7 → 𝔼 → ℝ}
    (hT : ∀ α, QuadraticSplit (fun ξ => evenPart u ξ α) (sphereAverage u α) (T α) (h α))
    (α i j : Fin 7) :
    selfEvenEntry e (componentClass 2 u α) i j ^ 2 = 2 / 63 * ⟪T α (e i), e j⟫ ^ 2 := by
  have he : ⇑(componentClass 2 u α) =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), T α ξ⟫ := by
    have hp := (hT α).harmonicProj_two (exists_quadraticSplit_evenPart hu α).1
    have hv := harmonicProj_evenPart (contDiffOn_homExt_coord hu α) 2
    have heven : (fun ξ : 𝕊 => evenPart u ξ α) =
        fun ξ : 𝕊 => 1 / 2 * (u ξ α + u (-ξ) α) := by
      funext ξ
      simp [evenPart, mul_add]
    rw [ite_eq_left even_two] at hv
    rw [heven, hv] at hp
    exact hp
  have hm : (∫ ξ, ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e j⟫ * componentClass 2 u α ξ ∂μ) =
      2 / 63 * ⟪T α (e i), e j⟫ := by
    refine Eq.trans (integral_congr_ae ?_) ((hT α).moment (e i) (e j))
    filter_upwards [he] with ξ hξ
    exact congrArg (⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e j⟫ * ·) hξ
  rw [selfEvenEntry, hm, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

end HarmonicMap
