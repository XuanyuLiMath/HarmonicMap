module

public import HarmonicMap.Statement
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The smooth classification theorem, all cases together (proposal, not frozen)

`th_main_smooth` is the smooth version of `th:main` (`main.tex` lines 95–109; scope in `CLAUDE.md`)
for all dimensions `4 ≤ n ≤ 7`, in both directions. It is assembled from the statements in
`HarmonicMap/Statement.lean`. The only new fact is that the hypotheses do not see the value of the
map at the origin, which the converse needs.
-/

open Metric Matrix MeasureTheory Filter Topology
open scoped ContDiff

public section

namespace HarmonicMap

/-- The hypotheses of the classification do not depend on the value of the map at the origin. -/
theorem IsStableTangentMap.congr {n k : ℕ}
    {U V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (k + 1))}
    (hV : IsStableTangentMap n k V) (h : ∀ x, x ≠ 0 → U x = V x) : IsStableTangentMap n k U := by
  have he (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) : U =ᶠ[𝓝 x] V :=
    eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hx) fun y hy => h y hy
  have hg (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) : gradNormSq U x = gradNormSq V x := by
    unfold gradNormSq
    rw [(he x hx).fderiv_eq]
  refine ⟨⟨hV.contDiffOn.congr fun x hx => h x hx, fun x hx => h x hx ▸ hV.mapsTo_sphere x hx,
    fun c hc x => ?_⟩, ?_, fun Ψ hΨ => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [smul_zero]
    · rw [h x hx, h _ (smul_ne_zero hc.ne' hx), hV.homogeneous c hc x]
  · intro x hx
    have h₁ := hV.harmonic x hx
    rw [hg x hx, h x hx, (InnerProductSpace.laplacian_congr_nhds (he x hx)).eq_of_nhds]
    exact h₁
  · have h₀ : Ψ 0 = 0 := image_eq_zero_of_notMem_tsupport hΨ.2.2.1
    have ha : IsAdmissibleVariation V Ψ := by
      refine ⟨hΨ.1, hΨ.2.1, hΨ.2.2.1, fun x => ?_⟩
      rcases eq_or_ne x 0 with rfl | hx
      · rw [h₀, inner_zero_right]
      · rw [← h x hx]
        exact hΨ.2.2.2 x
    refine (hV.stable Ψ ha).trans_eq ?_
    unfold secondVariation
    congr 1
    funext x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [h₀, norm_zero]
      ring
    · rw [hg x hx]

/-- **Smooth `th:main`, all cases.** Let `4 ≤ n = k + 1 ≤ 7`, or `n = 7` and `k ≥ 7`. A map
`U : ℝⁿ \ {0} → S^k` is a nonconstant smooth stable harmonic map, homogeneous of degree zero, if and
only if `U x = O (x / |x|)` for all `x ≠ 0`, for some matrix `O` with `Oᵀ O = 1`. If `n = k + 1`,
then `O` is square, so it is an orthogonal matrix; if `n = 7`, it is an isometric embedding
`ℝ⁷ → ℝ^{k+1}`. -/
theorem th_main_smooth (n k : ℕ) (hnk : (4 ≤ n ∧ n ≤ 7 ∧ n = k + 1) ∨ (n = 7 ∧ 7 ≤ k))
    (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (k + 1))) :
    (IsStableTangentMap n k U ∧ ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ U x ≠ U y) ↔
      ∃ O : Matrix (Fin (k + 1)) (Fin n) ℝ, Oᵀ * O = 1 ∧
        ∀ x, x ≠ 0 → U x = toEuclideanLin O (‖x‖⁻¹ • x) := by
  constructor
  · rintro ⟨hU, hnc⟩
    rcases hnk with ⟨h₄, h₇, rfl⟩ | ⟨rfl, hk⟩
    · obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      · exact main_n4 U hU hnc
      · exact main_n5 U hU hnc
      · exact main_n6 U hU hnc
      · exact main_n7_self U hU hnc
    · exact main_n7_high k hk U hU hnc
  · rintro ⟨O, hO, hOU⟩
    have key : IsStableTangentMap n k (fun x => toEuclideanLin O (‖x‖⁻¹ • x)) ∧
        ∃ x y : EuclideanSpace ℝ (Fin n), x ≠ 0 ∧ y ≠ 0 ∧
          toEuclideanLin O (‖x‖⁻¹ • x) ≠ toEuclideanLin O (‖y‖⁻¹ • y) := by
      rcases hnk with ⟨h₄, h₇, rfl⟩ | ⟨rfl, hk⟩
      · exact radial_projection_satisfies_hypotheses k h₄ h₇ O hO
      · exact radial_isometry_satisfies_hypotheses k hk O hO
    obtain ⟨hV, x, y, hx, hy, hxy⟩ := key
    exact ⟨hV.congr hOU, x, y, hx, hy, by rw [hOU x hx, hOU y hy]; exact hxy⟩

end HarmonicMap
