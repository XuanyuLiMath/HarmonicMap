module

public import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.ParityParts

/-!
# Restoring the linear model in the degree-one interaction

III.4G.4 of `main.tex`, (4C.5). The strong field is the sum
of the angular displacement and the position vector. Projecting
this identity restores the linear term separated in (WH6).
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓗" => Lp ℝ 2 σ

private theorem wz_model_projection {p : 𝕋 → 𝔽} (hp : Continuous p) (j : 𝔽) :
    harmonicProj 5 1 (fun η => ⟪p η, j⟫) =
      ∑ i : Fin 6, j i • harmonicProj 5 1 (fun η => p η i) := by
  have hm (i : Fin 6) : MemLp (fun η => p η i) 2 σ :=
    memLp_of_continuous_sphere ((EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ).continuous.comp hp)
  let X := fun i : Fin 6 => j i • (hm i).toLp _
  have hx (i : Fin 6) : ⇑(X i) =ᵐ[σ] fun η => j i * p η i := by
    filter_upwards [Lp.coeFn_smul (j i) ((hm i).toLp _), (hm i).coeFn_toLp] with η h₁ h₂
    simp only [X, h₁, Pi.smul_apply, h₂, smul_eq_mul]
  have he : (fun η => (⟪p η, j⟫ : ℝ)) =ᵐ[σ] (∑ i, X i : 𝓗) := by
    filter_upwards [Lp.coeFn_fun_finsetSum univ X, ae_all_iff.mpr hx] with η hs hi
    rw [hs, PiLp.inner_apply]
    exact sum_congr rfl fun i _ => by simp only [hi, RCLike.inner_apply, conj_trivial]
  rw [harmonicProj_of_ae_eq he, map_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold X
  rw [map_smul, harmonicProj_of_ae_eq (hm i).coeFn_toLp.symm]

/-- Split the first angular pairing into the displacement and the linear model. -/
theorem self_wz_model (p : 𝕋 → 𝔽) (hp : Continuous p) (y : 𝕋 → ℝ) (j : 𝔽) :
    let B := fun i : Fin 6 => harmonicProj 5 1 (fun η : 𝕋 => p η i - (η : 𝔽) i)
    let V := harmonicProj 5 1 y
    ⟪V, harmonicProj 5 1 (fun η : 𝕋 => (⟪p η, j⟫ : ℝ))⟫ =
      ⟪V, ∑ i, (j i : ℝ) • B i⟫ +
      ⟪V, harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), j⟫ : ℝ))⟫ := by
  intro B V
  have hd : Continuous (fun η : 𝕋 => p η - (η : 𝔽)) := hp.sub continuous_subtype_val
  have hb : harmonicProj 5 1 (fun η => ⟪p η - (η : 𝔽), j⟫) = ∑ i, j i • B i :=
    wz_model_projection hd j
  have hm := memLp_of_continuous_sphere (hp.inner (𝕜 := ℝ) (continuous_const (y := j)))
  obtain ⟨v, -, hv, -⟩ := exists_linear_mem (d := 5) j
  have he := harmonicProj_linear_combo (j := 1) 1 (-1) hm.coeFn_toLp.symm hv.symm
  simp only [one_mul, neg_one_mul, one_smul, neg_one_smul, ← sub_eq_add_neg] at he
  rw [← hb, ← inner_add_right]
  simp only [inner_sub_left, he, sub_add_cancel]

/-- The same splitting for the projected coordinate sum in the high angular estimate. -/
theorem self_wz_model_sum (p : 𝕋 → 𝔽) (hp : Continuous p) (y : 𝕋 → ℝ) (j : 𝔽) :
    let B := fun i : Fin 6 => harmonicProj 5 1 (fun η : 𝕋 => p η i - (η : 𝔽) i)
    let V := harmonicProj 5 1 y
    ⟪V, ∑ i : Fin 6, (j i : ℝ) • harmonicProj 5 1 (fun η : 𝕋 => p η i)⟫ =
      ⟪V, ∑ i, (j i : ℝ) • B i⟫ +
      ⟪V, harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), j⟫ : ℝ))⟫ := by
  intro B V
  rw [← wz_model_projection hp j]
  exact self_wz_model p hp y j

end HarmonicMap
