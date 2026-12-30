module

public import HarmonicMap.SixSphere.SelfHDAdjSeries
import HarmonicMap.SixSphere.SelfAWFourSteps
import HarmonicMap.SixSphere.SelfAWFourContinuous
import HarmonicMap.SixSphere.SelfXYTwoRotation
import HarmonicMap.SixSphere.SelfModeTrace
import HarmonicMap.SixSphere.SelfModeSelection
import HarmonicMap.SixSphere.SelfModeFormIntegral
import HarmonicMap.SixSphere.SelfPairAlgebra
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Ring

/-!
# The trace contribution to adjacent angular pairs

III.2B.3 and III.5B.2 of `main.tex`. Apply the rotation coefficients
to the two orientations of the trace term before recombining the series.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)

private theorem hd_adj_factors {F : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ)
    (d : 𝔽) (i : ℕ) :
    let q := fun n k => harmonicProj 5 n (fun η : 𝕋 => F η k)
    let c := fun n k => harmonicProj 5 n (fun η : 𝕋 => currentOperator F η k)
    selfPairI d (c i) (q (i + 1)) + selfPairI d (c (i + 1)) (q i) =
      -(i : ℝ) * selfPairI d (q i) (q (i + 1)) +
      ((i : ℝ) + 5) * selfPairI d (q (i + 1)) (q i) := by
  intro q c
  have hq (n : ℕ) (k : Fin 6) : q n k ∈ sphericalHarmonic 5 n := harmonicProj_mem _ _ _
  have hr : (∑ k, degreeStep 5 (i + 1) k (c i k)) =
      (-(i : ℝ)) • (∑ k, degreeStep 5 (i + 1) k (q i k)) :=
    (self_aw_four_steps i hf).1
  have hl : (∑ k, degreeStep 5 i k (c (i + 1) k)) =
      ((i : ℝ) + 5) • (∑ k, degreeStep 5 i k (q (i + 1) k)) :=
    (self_xy_two_rotation i hf).2
  simp only [selfPairI, self_mode_project_pair d (i + 1) (hq (i + 1)),
    self_mode_project_pair d i (hq i), hr, hl, real_inner_smul_left]

private theorem hd_adj_trace {F : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ)
    {x : 𝓑} (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun η => F η k) (d : 𝔽) :
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let q := fun i k => (sphericalHarmonic 5 i).starProjection (x k)
    HasSum (fun i : ℕ => -(i : ℝ) * selfPairI d (q i) (q (i + 1)) +
      ((i : ℝ) + 5) * selfPairI d (q (i + 1)) (q i))
      (∫ η : 𝕋, (∑ k, ⟪fderiv ℝ (homExt F) η (e k), e k⟫) * ⟪F η, d⟫ ∂σ) := by
  intro e q
  have hc (k : Fin 6) : MemLp (fun η : 𝕋 => currentOperator F η k) 2 σ :=
    memLp_of_continuous_sphere
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (self_aw_four_continuous hf))
  let c := fun k => (hc k).toLp _
  have hC (k : Fin 6) : ⇑(c k) =ᵐ[σ] fun η => currentOperator F η k := (hc k).coeFn_toLp
  have he : selfPairI d c x =
      ∫ η : 𝕋, (∑ k, ⟪fderiv ℝ (homExt F) η (e k), e k⟫) * ⟪F η, d⟫ ∂σ := by
    rw [selfPairI, self_mode_axis_pair (B := currentOperator F) (C := F) hC hx]
    exact integral_congr_ae (Filter.Eventually.of_forall fun η =>
      congrArg (· * ⟪F η, d⟫) (self_mode_trace hf η).symm)
  rw [← he]
  refine (self_hd_adj_axis d c x).congr_fun fun i => ?_
  have hq (n : ℕ) : (fun k => harmonicProj 5 n (fun η : 𝕋 => F η k)) = q n :=
    funext fun k => harmonicProj_of_ae_eq (hx k).symm
  have hc' (n : ℕ) : (fun k => harmonicProj 5 n (fun η : 𝕋 => currentOperator F η k)) =
      fun k => (sphericalHarmonic 5 n).starProjection (c k) :=
    funext fun k => harmonicProj_of_ae_eq (hC k).symm
  have h := hd_adj_factors hf d i
  dsimp only at h
  rw [hq, hq, hc', hc'] at h
  exact h.symm

private theorem hd_adj_collect (i : ℕ) (z : ℝ) (J M d D P : 𝔽) (x y X Y : 𝓑) :
    let a := M + P - (8 : ℝ) • d
    selfModeProduct J x y + (selfPairI a x y + selfPairI a y x) +
      2 * (-(i : ℝ) * selfPairI d x y + ((i : ℝ) + 5) * selfPairI d y x) -
      2 * z * (selfPairI D X y + selfPairI D Y x) =
      selfPairRaw i z J M d D P x y X Y := by
  simp only [selfPairRaw, self_pair_form, self_pair_sub, self_pair_add, self_pair_smul]
  ring

/-- The full angular expression is the sum of the raw adjacent pairs. -/
theorem self_hd_adj_series {F : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ)
    {x : 𝓑} (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun η => F η k) (X : 𝓑)
    (z : ℝ) (J M d D P : 𝔽) :
    let q := fun i k => (sphericalHarmonic 5 i).starProjection (x k)
    let Q := fun i k => (sphericalHarmonic 5 i).starProjection (X k)
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    HasSum (fun i => selfPairRaw i z J M d D P (q i) (q (i + 1)) (Q i) (Q (i + 1)))
      (1 / 2 * selfModeProduct J x x + selfPairI (M + P - (8 : ℝ) • d) x x +
        2 * (∫ η : 𝕋, (∑ k, ⟪fderiv ℝ (homExt F) η (e k), e k⟫) * ⟪F η, d⟫ ∂σ) -
        2 * z * selfPairI D X x) := by
  intro q Q e
  have h := (self_hd_adj_product J x).add (self_hd_adj_axis (M + P - (8 : ℝ) • d) x x)
  have ht := h.add ((hd_adj_trace hf hx d).mul_left 2)
  exact (ht.sub ((self_hd_adj_axis D X x).mul_left (2 * z))).congr_fun fun i =>
    (hd_adj_collect i z J M d D P (q i) (q (i + 1)) (Q i) (Q (i + 1))).symm

end HarmonicMap
