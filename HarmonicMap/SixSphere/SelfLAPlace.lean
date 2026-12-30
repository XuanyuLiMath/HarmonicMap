module

public import HarmonicMap.SixSphere.SelfPairHTTwo
import HarmonicMap.Sphere.ParityParts
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Placing the derivative in the constant and varying linear terms

III.6A.3–4 of `main.tex`, (6A.2) and (EC6). Apply the two placements
of (HT2) to the height-independent linear field. Subtract its left
placement from the full one and keep its right placement separately.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓑" => (Fin 6 → Lp ℝ 2 σ)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Use the right placement on the constant matrix and the left on the remainder. -/
theorem self_la_place (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {J M : ℝ → 𝔽} {x y X Y : ℝ → 𝓑}
    (hJ : ContinuousOn J (Icc (-1) 1)) (hM : ContinuousOn M (Icc (-1) 1))
    (hx : ContinuousOn x (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (hX : ContinuousOn X (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hdx : ∀ t ∈ Ioo (-1) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t)
    (hdy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t) (O₀ : 𝕄) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let d := selfPairDOne b v
    let D := selfPairD b v
    let P := selfPairP b v
    let F := fun t => selfPairRaw 0 t (J t) (M t) (d t) (D t) (P t) (x t) (y t) (X t) (Y t)
    let L := fun t => selfPairLeft 0 t 0 (J t) (M t) (d t) (D t) (P t) (x t) (y t) (X t)
    let _R := fun t => selfPairRight 0 t 0 (J t) (M t) (d t) (D t) (P t) (x t) (y t) (Y t)
    let _A := fun t => selfPairAverage 0 t (J t) (M t) (d t) (D t) (x t) (y t) (X t) (Y t)
    ∃ y₀ : 𝓑,
      let L₀ := fun t => selfPairLeft 0 t 0 (J t) (M t) (d t) (D t) (P t) (x t) y₀ (X t)
      let R₀ := fun t => selfPairRight 0 t 0 (J t) (M t) (d t) (D t) (P t) (x t) y₀ 0
      (∀ k, ⇑(y₀ k) =ᵐ[σ] fun η => Matrix.toEuclideanLin O₀ (η : 𝔽) k) ∧
      Integrable F ν ∧ Integrable R₀ ν ∧ Integrable (fun t => L t - L₀ t) ν ∧
      (∫ t, F t ∂ν) = (∫ t, R₀ t ∂ν) + ∫ t, L t - L₀ t ∂ν := by
  intro ν d D P F L R A
  let g := fun (k : Fin 6) (η : 𝕋) => Matrix.toEuclideanLin O₀ (η : 𝔽) k
  have hg (k : Fin 6) : MemLp (g k) 2 σ :=
    memLp_of_continuous_sphere ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
      ((Matrix.toEuclideanLin O₀).continuous_of_finiteDimensional.comp continuous_subtype_val))
  let y₀ := fun k => (hg k).toLp (g k)
  refine ⟨y₀, ?_⟩
  intro L₀ R₀
  obtain ⟨iF, iL, -, -, hL, -⟩ := self_pair_ht_two a ha 0 0 b v hJ hM hx hy hX hY hdx hdy
  have h₀ (t : ℝ) (_ : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun _ : ℝ => y₀) ((1 - t ^ 2)⁻¹ • (0 : 𝓑)) t := by
    rw [smul_zero]
    exact hasDerivAt_const t y₀
  obtain ⟨-, iL₀, iR₀, -, hL₀, hR₀, -⟩ := self_pair_ht_two a ha 0 0 b v
    (y := fun _ => y₀) (Y := fun _ => 0) hJ hM hx continuousOn_const hX continuousOn_const hdx h₀
  refine ⟨fun k => (hg k).coeFn_toLp, iF, iR₀, iL.sub iL₀, ?_⟩
  have he : (∫ t, R₀ t ∂ν) = ∫ t, L₀ t ∂ν := hR₀.trans hL₀.symm
  have hf : (∫ t, L t ∂ν) = ∫ t, F t ∂ν := hL
  rw [integral_sub (show Integrable L ν from iL) (show Integrable L₀ ν from iL₀),
    he, hf, add_comm, sub_add_cancel]

end HarmonicMap
