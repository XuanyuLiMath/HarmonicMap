module

public import HarmonicMap.SixSphere.SelfModeCubicStep
import HarmonicMap.Sphere.ParityParts
import HarmonicMap.Sphere.TensorStep

/-!
# Pairing with the normalized degree-three lowering coordinate

III.2C.1, `main.tex` lines 11249–11275. Transfer the cubic projection
from the input field to the cubic test by self-adjointness.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem cubic_transfer (k : Fin 6) (c : ℝ) {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 2) {g : 𝕋 → ℝ} (hg : MemLp g 2 σ) :
    c * ⟪φ, degreeStep 5 2 k (harmonicProj 5 3 g)⟫ =
      ⟪c • degreeStep 5 3 k φ, hg.toLp _⟫ := by
  have hm : c • degreeStep 5 3 k φ ∈ sphericalHarmonic 5 3 :=
    Submodule.smul_mem _ _ (degreeStep_mem _ _ _)
  have h : ⟪c • degreeStep 5 3 k φ, harmonicProj 5 3 g⟫ =
      ⟪c • degreeStep 5 3 k φ, hg.toLp _⟫ := by
    rw [harmonicProj_of_ae_eq hg.coeFn_toLp.symm, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hm]
  rw [← h, real_inner_smul_left, real_inner_comm _ φ, inner_degreeStep_left _ _ hφ,
    inner_degreeStep_left _ _ (harmonicProj_mem 5 3 g), real_inner_comm _ (harmonicProj 5 3 g),
    sphereMul_symm]

/-- Testing the normalized scalar coordinate at vector degree three gives the cubic pairing. -/
theorem self_mode_cubic_pair {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η)
    (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 2)
    (he : ⇑φ =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫) :
    let L := Matrix.toEuclideanLin T
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
    let b₃ := fun k => harmonicProj 5 3 (fun η : 𝕋 => b η k)
    let q := ∑ k, degreeStep 5 2 k (b₃ k)
    let v := Real.sqrt 3 / 2
    ⟪φ, v⁻¹ • q⟫ = ∫ η : 𝕋, ⟪b η, H η⟫ ∂σ := by
  intro L H b₃ q v
  have hm (k : Fin 6) : MemLp (fun η : 𝕋 => b η k) 2 σ :=
    memLp_of_continuous_sphere ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hb)
  let β := fun k => (hm k).toLp _
  let Z := fun k => v⁻¹ • degreeStep 5 3 k φ
  have hz (k) : ⇑(Z k) =ᵐ[σ] fun η => H η k := self_mode_cubic_step T hs ht he k
  have h : (∫ η : 𝕋, ⟪b η, H η⟫ ∂σ) = ∑ k, ⟪Z k, β k⟫ := by
    have heq : (fun η : 𝕋 => (⟪b η, H η⟫ : ℝ)) =ᵐ[σ] fun η => ∑ k, Z k η * β k η := by
      filter_upwards [ae_all_iff.mpr hz, ae_all_iff.mpr fun k => (hm k).coeFn_toLp]
        with η h₁ h₂
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, h₁, β, h₂]
    rw [integral_congr_ae heq, integral_finsetSum _ fun k _ => integrable_coeFn_mul (Z k) (β k)]
    exact sum_congr rfl fun k _ =>
      (inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl).symm
  unfold q
  rw [h, real_inner_smul_right, inner_sum, mul_sum]
  exact sum_congr rfl fun k _ => cubic_transfer k v⁻¹ hφ (hm k)

end HarmonicMap
