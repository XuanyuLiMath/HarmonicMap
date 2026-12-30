module

public import HarmonicMap.SixSphere.SelfLSLine
public import HarmonicMap.SixSphere.SelfLAProductLinear

/-!
# Continuity of the angular coordinates

III.6B.3 of `main.tex`. Use continuous linear maps taking
values in the angular Hilbert space. This argument also
applies when both input profiles vary.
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

/-- The three angular maps of the source preserve continuity on the height interval. -/
theorem self_ls_angular {S : ℝ → 𝕄} {x : ℝ → 𝔽} (hs : ContinuousOn S (Icc (-1) 1))
    (hx : ContinuousOn x (Icc (-1) 1)) :
    let I := Icc (-1 : ℝ) 1
    ContinuousOn (fun t => toEuclideanLin (S t) (x t)) I ∧
      ContinuousOn (fun t => selfLARaise (S t) (x t)) I ∧
      ContinuousOn (fun t => selfLATangent (S t) (x t)) I := by
  intro I
  let L : 𝕄 →ₗ[ℝ] (𝔽 →L[ℝ] 𝔽) :=
    { toFun := fun X => (Matrix.toEuclideanLin X).toContinuousLinearMap
      map_add' := by
        intro X Y
        apply ContinuousLinearMap.ext
        intro w
        change Matrix.toEuclideanLin (X + Y) w =
          Matrix.toEuclideanLin X w + Matrix.toEuclideanLin Y w
        rw [map_add, LinearMap.add_apply]
      map_smul' := by
        intro a X
        apply ContinuousLinearMap.ext
        intro w
        change Matrix.toEuclideanLin (a • X) w = a • Matrix.toEuclideanLin X w
        rw [map_smul, LinearMap.smul_apply] }
  obtain ⟨A, B, -, -, hA, hB, -⟩ := self_la_product_linear
  simp_rw [← hA, ← hB]
  exact ⟨(L.continuous_of_finiteDimensional.comp_continuousOn hs).clm_apply hx,
    (A.continuous.comp_continuousOn hs).clm_apply hx,
    (B.continuous.comp_continuousOn hs).clm_apply hx⟩

private theorem ls_scale (a : ℝ) {U : ℝ → 𝔽} (hu : ContinuousOn U (Icc (-1) 1)) :
    ContinuousOn (fun t => a • U t) (Icc (-1) 1) :=
  (continuousOn_const (c := a)).smul hu

private theorem ls_args {c : ℝ → ℝ} {U M H A : ℝ → 𝔽}
    (hu : ContinuousOn U (Icc (-1) 1)) (hm : ContinuousOn M (Icc (-1) 1))
    (ht : ContinuousOn H (Icc (-1) 1)) (ha : ContinuousOn A (Icc (-1) 1))
    (hc : ContinuousOn c (Icc (-1) 1)) :
    let I := Icc (-1 : ℝ) 1
    ContinuousOn (fun t => (1 + c t) • U t + (12 : ℝ) • M t + (7 : ℝ) • H t + A t) I ∧
    ContinuousOn (fun t => U t + (4 : ℝ) • M t + (5 : ℝ) • H t) I ∧
    ContinuousOn (fun t => U t - H t + (c t / 45) • (U t + (20 : ℝ) • M t) +
      (1 / 5 : ℝ) • A t) I ∧
    ContinuousOn (fun t => U t - (3 : ℝ) • M t + (2 : ℝ) • H t -
      (c t / 9) • (U t + (5 : ℝ) • M t) - (2 / 3 : ℝ) • A t) I := by
  intro I
  exact ⟨(((((continuousOn_const (c := 1)).add hc).smul hu).add (ls_scale 12 hm)).add
    (ls_scale 7 ht)).add ha, (hu.add (ls_scale 4 hm)).add (ls_scale 5 ht),
    ((hu.sub ht).add ((hc.div_const 45).smul (hu.add (ls_scale 20 hm)))).add (ls_scale (1/5) ha),
    (((hu.sub (ls_scale 3 hm)).add (ls_scale 2 ht)).sub
      ((hc.div_const 9).smul (hu.add (ls_scale 5 hm)))).sub (ls_scale (2/3) ha)⟩

/-- Continuity for the six coefficients collected into their three columns. -/
theorem self_ls_continuous {h c : ℝ → ℝ} {S N : ℝ → 𝕄} {U M H A : ℝ → 𝔽}
    (hh : ContinuousOn h (Icc (-1) 1)) (hs : ContinuousOn S (Icc (-1) 1))
    (hn : ContinuousOn N (Icc (-1) 1)) (hu : ContinuousOn U (Icc (-1) 1))
    (hm : ContinuousOn M (Icc (-1) 1)) (ht : ContinuousOn H (Icc (-1) 1))
    (ha : ContinuousOn A (Icc (-1) 1)) (hc : ContinuousOn c (Icc (-1) 1)) :
    ContinuousOn (fun t => selfLSRows (h t) (S t) (N t) (U t) (M t) (H t) (A t) (c t))
      (Icc (-1) 1) := by
  obtain ⟨L, hL⟩ := self_ls_line
  dsimp only [selfLSRows]
  simp_rw [← hL]
  obtain ⟨hd, hn', hA, hZ⟩ := ls_args hu hm ht ha hc
  have hy := ((((hh.mul (continuousOn_const (c := Real.sqrt 5 / 6))).smul (hu.add ht)).add
    (ls_scale (Real.sqrt 120)⁻¹ (self_ls_angular hs hd).1)).sub
    (ls_scale (Real.sqrt 30)⁻¹ (self_ls_angular hn hn').1))
  exact (L.continuous.comp_continuousOn hy).prodMk
    ((self_ls_angular hs hA).2.1.prodMk ((self_ls_angular hs hZ).2.2.add
      (self_ls_angular hn (hu.sub hm)).2.2))

end HarmonicMap
