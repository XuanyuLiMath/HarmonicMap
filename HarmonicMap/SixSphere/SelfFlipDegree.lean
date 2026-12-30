module

public import HarmonicMap.SixSphere.SelfAxisFlip
import HarmonicMap.Analysis.BandOperator

/-!
# The harmonic projections commute with the frame reflection

III.1.26, `main.tex` lines 10158–10181. The first lowering norm
identity implies that the images of the raising operators span the
next harmonic space. Use this to propagate invariance by induction.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

variable {T : 𝓛 →ₗᵢ[ℝ] 𝓛}

private theorem flip_adjoint (hT : Function.Involutive T) (φ ψ : 𝓛) :
    ⟪T φ, ψ⟫ = ⟪φ, T ψ⟫ := by
  simpa only [hT ψ] using T.inner_map_map φ (T ψ)

private theorem flip_projection (hT : Function.Involutive T) {m : ℕ}
    (h : ∀ φ ∈ sphericalHarmonic 6 m, T φ ∈ sphericalHarmonic 6 m) (φ : 𝓛) :
    T ((sphericalHarmonic 6 m).starProjection φ) =
      (sphericalHarmonic 6 m).starProjection (T φ) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h _ (Submodule.starProjection_apply_mem _ _)) fun ψ hψ => ?_
  rw [← map_sub, flip_adjoint hT]
  exact Submodule.starProjection_inner_eq_zero _ _ (h ψ hψ)

private theorem flip_raised (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (hT : Function.Involutive T) (m : ℕ)
    (h : ∀ i φ, φ ∈ sphericalHarmonic 6 m →
      T (dirStep 6 (m + 1) (e i) φ) ∈ sphericalHarmonic 6 (m + 1)) :
    ∀ φ ∈ sphericalHarmonic 6 (m + 1), T φ ∈ sphericalHarmonic 6 (m + 1) := by
  intro φ hφ
  let K := sphericalHarmonic 6 (m + 1)
  suffices T φ ∈ Kᗮᗮ by rwa [Submodule.orthogonal_orthogonal] at this
  intro ψ hψ
  let v := K.starProjection (T ψ)
  have hv : v ∈ sphericalHarmonic 6 (m + 1) := Submodule.starProjection_apply_mem _ _
  have hd (i) : dirStep 6 m (e i) v = 0 := by
    let w := dirStep 6 m (e i) v
    have hw := dirStep_mem (d := 6) m (e i) v
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_dirStep_left _ _ _ hw, ← inner_starProjection_of_mem hv, real_inner_comm]
    change ⟪dirStep 6 (m + 1) (e i) w, K.starProjection (T ψ)⟫ = 0
    rw [inner_starProjection_of_mem (dirStep_mem (d := 6) (m + 1) (e i) w),
      ← flip_adjoint hT]
    exact hψ _ (h i w hw)
  have he := (sum_normSq_dirStep e m hv).1
  simp only [hd, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero] at he
  have hv' : v = 0 := by
    by_contra hne
    exact (ne_of_gt (by positivity : 0 < (↑m + 1) * ‖v‖ ^ 2)) he.symm
  rw [real_inner_comm, flip_adjoint hT, ← inner_starProjection_of_mem hφ]
  exact (congrArg (fun z : 𝓛 => ⟪φ, z⟫) hv').trans (inner_zero_right _)

/-- A sign change commuting up to sign with the coordinate multipliers
preserves every harmonic subspace and intertwines every directional step. -/
theorem self_flip_degree (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {σ : Fin 7 → ℝ}
    (hT : Function.Involutive T)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) = σ i • sphereMul 6 (e i) (T φ)) :
    ∀ j, (∀ φ ∈ sphericalHarmonic 6 j, T φ ∈ sphericalHarmonic 6 j) ∧
      (∀ φ, T ((sphericalHarmonic 6 j).starProjection φ) =
        (sphericalHarmonic 6 j).starProjection (T φ)) ∧
      ∀ i φ, T (dirStep 6 j (e i) φ) = σ i • dirStep 6 j (e i) (T φ) := by
  have step (j : ℕ) (h : ∀ φ ∈ sphericalHarmonic 6 j, T φ ∈ sphericalHarmonic 6 j)
      (i φ) : T (dirStep 6 j (e i) φ) = σ i • dirStep 6 j (e i) (T φ) := by
    simp only [dirStep, ContinuousLinearMap.comp_apply, flip_projection hT h, hm, map_smul]
  intro j
  suffices h : ∀ φ ∈ sphericalHarmonic 6 j, T φ ∈ sphericalHarmonic 6 j from
    ⟨h, flip_projection hT h, step j h⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      intro φ hφ
      rwa [h₀ φ hφ]
    | succ m =>
      refine flip_raised e hT m fun i φ hφ => ?_
      have hp := ih m (Nat.lt_succ_self _) φ hφ
      cases m with
      | zero =>
        rw [← (sphereMul_zero_dirStep (e i) (e i) hφ hφ).1, hm,
          (sphereMul_zero_dirStep (e i) (e i) hp hp).1]
        exact Submodule.smul_mem _ _ (dirStep_mem _ _ _)
      | succ n =>
        have hu := (sphereMul_eq_dirStep_add (e i) hφ).1
        have hl := step n (ih n (by omega)) i φ
        rw [eq_sub_iff_add_eq.mpr hu.symm, map_sub, hm, hl,
          (sphereMul_eq_dirStep_add (e i) hp).1, smul_add, add_sub_cancel_right]
        exact Submodule.smul_mem _ _ (dirStep_mem _ _ _)

end HarmonicMap
