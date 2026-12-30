module

public import HarmonicMap.SixSphere.SelfOSGlobal
public import HarmonicMap.SixSphere.SelfOSAngular
public import HarmonicMap.SixSphere.SelfOSVectorEntry
public import HarmonicMap.SixSphere.SelfOSVectorBound
public import HarmonicMap.SixSphere.SelfAKLinkMatrix
public import HarmonicMap.SixSphere.SelfAngularFrame
public import HarmonicMap.SixSphere.SelfWDMeridian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The symmetric projections in the matched frame

III.5F.3 of `main.tex`. Both bounds use the odd part
of the original unnormalized matrix, with the same
normalization in the two symmetric projections.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The total mass and its projection along height times radius use the same quadratic. -/
theorem self_os_projection {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let S := fun t => selfAKSym (O t)
    let m := fun j : Fin 6 => ∫ ξ : 𝕊, (⟪(ξ : 𝔼), e j.castSucc⟫ * ⟪(ξ : 𝔼), a⟫) • u ξ ∂μ
    let n₁ := ∑ j, 63 * ‖m j‖ ^ 2
    let W := ∑' j : ℕ, degreeMass u (2 * j + 4)
    let Y := ∑ i, ∑ j, 21 / 2 * (∫ t, t * r t * S t i j ∂ν) ^ 2
    (∫ t, ‖S t‖ ^ 2 ∂ν) ≤ n₁ + W ∧ Y ≤ n₁ := by
  intro ι a r Z A₀ O ν S m n₁ W Y
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨B', hB, hb, -⟩ := self_angular_frame e
  have hm := self_ak_link_matrix hu B' a hb ha (fun i => f i.castSucc)
  rw [show ⇑B' = ι from funext hB] at hm
  obtain ⟨ca, cd, da⟩ := hm
  obtain ⟨co, -⟩ := self_wd_meridian ca cd da
  refine ⟨(self_os_angular hu e f).2.trans (self_os_global hu e f), ?_⟩
  exact self_os_vector_bound a ha f m co (self_os_vector_entry hu e f)

end HarmonicMap
