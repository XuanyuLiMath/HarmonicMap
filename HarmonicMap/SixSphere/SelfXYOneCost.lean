module

public import HarmonicMap.SixSphere.SelfXYOneAmbient
public import HarmonicMap.SixSphere.SelfXYOneBracket
import HarmonicMap.Link.ColumnForms
import Mathlib.Tactic.Linarith

/-!
# The spherical bracket on a latitude

III.4C.1, `main.tex` lines 14569–14675. The displacement and
axial derivative have values in the full target space. Their
strong projections suffice to recover the bracket exactly.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- At a fixed height, both estimates on the bracket of (XY) use
the same displacement, angular energy and axial energy. -/
theorem self_xy_one_cost {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (B L : 𝔽 →ₗᵢ[ℝ] 𝔼) (P : 𝔼 →L[ℝ] 𝔽)
    (hB : ∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc)
    (h : ∀ y, ⟪B y, e (Fin.last 6)⟫ = (0 : ℝ))
    (ht : T (e (Fin.last 6)) = 0) (hl : ∀ y, T (B y) = L y)
    (hp : ∀ x y, ⟪P x, y⟫ = ⟪x, L y⟫) (hi : ∀ y, P (L y) = y)
    (hn : ∀ ξ, ‖P ξ‖ ≤ ‖ξ‖) (j : 𝔽) (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) :
    let a := e (Fin.last 6)
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + 0.1 * Z ξ ^ 2
    let v := fun ξ => k ξ • T ξ
    let dk := fun ξ => 6 - 2 * 0.1 + 24 * 0.1 * Z ξ ^ 2
    let W := fun ξ => 6.25 * k ξ * ⟪ξ, B j⟫ - ⟪ξ, B j⟫ *
      (3 * gradInner (homExt u) (homExt v) ξ - dk ξ * ⟪u ξ, T ξ⟫) -
        ⟪u ξ, conformalField v (B j) ξ⟫
    let F := fun y => B (r • y) + z • a
    let X := fun y => u (F y) - L y
    let L₀ := 6.25 * r * (1 + 0.1 * z ^ 2) - 9.2 - 5.7 * z ^ 2 - 2.7 * (z ^ 2) ^ 2
    let N := ∫ η : 𝕋, ‖X η‖ ^ 2 ∂σ
    let E := ∫ η : 𝕋, gradNormSq (homExt X) η ∂σ
    let G := ∫ η : 𝕋, ‖conformalField u a (F η)‖ ^ 2 ∂σ
    (∫ η : 𝕋, W (F η) ^ 2 ∂σ) ≤
        (3.13 * (L₀ ^ 2 / 6) + 50.2 * N + 54.45 * (E + 0.6 * G)) * ‖j‖ ^ 2 ∧
      (∫ η : 𝕋, W (F η) ∂σ) ^ 2 ≤ (9 * N + 8.76 * (E + 0.6 * G)) * ‖j‖ ^ 2 := by
  intro a Z k v dk W F X L₀ N E G
  obtain ⟨hU, hs⟩ := self_angular_smooth hu B a h (e.norm_eq_one _) r z hr
  have hX : ContDiffOn ℝ ∞ (homExt X) {0}ᶜ :=
    hU.sub (contDiffOn_homExt_clm (d := 5) L.toContinuousLinearMap)
  let V := fun y => conformalField u a (F y)
  have hv : Continuous fun η : 𝕋 => V η := by
    have hc := continuous_sphere_restrict
      (contDiffOn_homExt_conformalField hu.contDiffOn a).continuousOn
    have cf : Continuous fun η : 𝕋 => F η :=
      (B.continuous.comp ((continuous_const (y := r)).smul continuous_subtype_val)).add
        (continuous_const (y := z • a))
    exact hc.comp (cf.subtype_mk fun η => (hs η η.2).1)
  have hx : (fun y => P (X y)) = fun y => P (u (F y)) - y := by
    funext y
    rw [show X y = u (F y) - L y from rfl, map_sub, hi]
  have hc := self_xy_one_ambient hX hv P hn j L₀ z (by nlinarith [sq_nonneg r])
  dsimp only at hc
  rw [hx] at hc
  have hx' (y : 𝔽) : P (X y) = P (u (F y)) - y := congrFun hx y
  simp only [hx'] at hc
  let b := EuclideanSpace.basisFun (Fin 6) ℝ
  let Y := fun y => P (u (F y)) - y
  let A := fun η : 𝕋 => ∑ i, ⟪fderiv ℝ (homExt Y) η (b i), b i⟫
  have hw (η : 𝕋) : W (F η) =
      L₀ * ⟪(η : 𝔽), j⟫ - (1 + 0.1 * z ^ 2) * ⟪Y η, j⟫ +
        ⟪(η : 𝔽), j⟫ * ((6.8 + 2.7 * z ^ 2) * (1 - z ^ 2) * ⟪(η : 𝔽), Y η⟫ -
          3 * (1 + 0.1 * z ^ 2) * A η) +
        3 * z * (0.8 + 0.3 * z ^ 2) * ⟪(η : 𝔽), j⟫ * ⟪(η : 𝔽), P (V η)⟫ :=
    self_xy_one_bracket hu e T B L P hB h ht hl hp j r z hr η
  simp only [hw]
  exact hc

end HarmonicMap
