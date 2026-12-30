module

public import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Ring

/-!
# Radial parity of the angular harmonics

III.2A.1, `main.tex` lines 10465–10496. Antipodal reflection changes
both height and angular direction. In degree `j` the angular reversal
contributes the sign `(-1)^j`, leaving the indicated radial parity.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem angular_slice_neg {g : 𝔽 → ℝ} (hg : MemLp (fun η : 𝕋 => g η) 2 σ) :
    MemLp (fun η : 𝕋 => g (-(η : 𝔽))) 2 σ := by
  classical
  let R := LinearIsometryEquiv.neg ℝ (E := 𝔽)
  let ρ : 𝕋 → 𝕋 := fun η => -η
  have hm : Measurable ρ := continuous_neg.measurable
  have hρ : MeasurePreserving ρ σ σ := by
    refine ⟨hm, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hm hs]
    let F : 𝔽 → ℝ := fun y => if hy : y ∈ sphere (0 : 𝔽) 1 then
      s.indicator (1 : 𝕋 → ℝ) ⟨y, hy⟩ else 0
    have hf (η : 𝕋) : F η = s.indicator (1 : 𝕋 → ℝ) η := by
      unfold F
      rw [dite_eq_left η.property]
    have he (η : 𝕋) : F (R η) = (ρ ⁻¹' s).indicator (1 : 𝕋 → ℝ) η := by
      rw [show R η = (ρ η : 𝔽) from rfl, hf]
      simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
    have h := sphere_integral_comp_isometry R F
    simp_rw [he, hf] at h
    rw [integral_indicator_one (hs.preimage hm), integral_indicator_one hs] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top σ _) (measure_ne_top σ _)).mp h
  exact hg.comp_measurePreserving hρ

private theorem angular_parity_pair (f g : 𝔽 → ℝ) (hf : MemLp (fun η : 𝕋 => f η) 2 σ)
    (hg : MemLp (fun η : 𝕋 => g η) 2 σ) (c : ℝ) (hc : ∀ y, f (-y) = c * g y) (j : ℕ) :
    harmonicProj 5 j (fun η => f η) =
      (c * (-1 : ℝ) ^ j) • harmonicProj 5 j (fun η => g η) := by
  let δ := harmonicProj 5 j (fun η => f η) -
    (c * (-1 : ℝ) ^ j) • harmonicProj 5 j (fun η => g η)
  have hδ : δ ∈ sphericalHarmonic 5 j :=
    Submodule.sub_mem _ (harmonicProj_mem 5 j _)
      (Submodule.smul_mem _ _ (harmonicProj_mem 5 j _))
  obtain ⟨P, hP, -, hp⟩ := exists_harmonicPoly_of_mem hδ
  let p := fun y : 𝔽 => MvPolynomial.eval (fun i => y i) P
  have hneg (y : 𝔽) : p (-y) = (-1 : ℝ) ^ j * p y := by
    have he : (fun i => (-y) i) = (-1 : ℝ) • (fun i => y i) := by funext i; simp
    unfold p
    rw [he, hP.eval_smul]
  have hi : (∫ η, p η * f η ∂σ) = c * (-1 : ℝ) ^ j * ∫ η, p η * g η ∂σ := by
    rw [← sphere_integral_comp_isometry (LinearIsometryEquiv.neg ℝ (E := 𝔽))
      (fun y => p y * f y), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    change p (-(η : 𝔽)) * f (-(η : 𝔽)) = c * (-1 : ℝ) ^ j * (p η * g η)
    rw [hneg, hc]
    ring
  apply sub_eq_zero.mp
  change δ = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪δ, harmonicProj 5 j (fun η => f η) -
    (c * (-1 : ℝ) ^ j) • harmonicProj 5 j (fun η => g η)⟫ = 0
  rw [inner_sub_right, real_inner_smul_right, inner_harmonicProj_eq_integral hδ hp hf,
    inner_harmonicProj_eq_integral hδ hp hg, sub_eq_zero]
  exact hi

/-- Angular projections of antipodally even and odd parts have opposite radial parity. -/
theorem self_angular_parity (U : ℝ → 𝔽 → ℝ) (hU : ∀ z, MemLp (fun η : 𝕋 => U z η) 2 σ)
    (j : ℕ) (z : ℝ) :
    let E := fun z y => (U z y + U (-z) (-y)) / 2
    let O := fun z y => (U z y - U (-z) (-y)) / 2
    harmonicProj 5 j (fun η => E (-z) η) = (-1 : ℝ) ^ j • harmonicProj 5 j (fun η => E z η) ∧
      harmonicProj 5 j (fun η => O (-z) η) =
        (-((-1 : ℝ) ^ j)) • harmonicProj 5 j (fun η => O z η) := by
  intro E O
  have he (t : ℝ) : MemLp (fun η : 𝕋 => E t η) 2 σ := by
    simp only [E, div_eq_mul_inv]
    exact ((hU t).add (angular_slice_neg (g := U (-t)) (hU (-t)))).mul_const _
  have ho (t : ℝ) : MemLp (fun η : 𝕋 => O t η) 2 σ := by
    simp only [O, div_eq_mul_inv]
    exact ((hU t).sub (angular_slice_neg (g := U (-t)) (hU (-t)))).mul_const _
  have he' (y : 𝔽) : E (-z) (-y) = 1 * E z y := by simp [E, add_comm]
  have ho' (y : 𝔽) : O (-z) (-y) = -1 * O z y := by
    simp only [O, neg_neg]
    ring
  constructor
  · simpa only [one_mul] using angular_parity_pair (E (-z)) (E z) (he (-z)) (he z) 1 he' j
  · simpa only [neg_one_mul] using
      angular_parity_pair (O (-z)) (O z) (ho (-z)) (ho z) (-1) ho' j

end HarmonicMap
