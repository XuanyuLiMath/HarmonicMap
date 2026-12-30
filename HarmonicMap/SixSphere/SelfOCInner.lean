module

public import HarmonicMap.SixSphere.SelfOCIsometry
public import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.Sphere.ParityParts
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic.NormNum

/-!
# Pairing a vector quadratic with a field

III.5D.3 of `main.tex`. Identify the inner product in the
finite-dimensional angular space with the original integral.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => Metric.sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓔" => PiLp 2 (fun _ : Fin 6 => (sphericalHarmonic 5 2 : Type))

/-- Test a quadratic field against another quadratic in the angular measure. -/
theorem self_oc_inner (P Q : 𝓔) {F G : 𝕋 → 𝔽}
    (hf : ∀ i, ⇑(↑(P i) : 𝓛) =ᵐ[σ] fun η => F η i)
    (hg : ∀ i, ⇑(↑(Q i) : 𝓛) =ᵐ[σ] fun η => G η i) :
    ⟪P, Q⟫ = ∫ η, ⟪F η, G η⟫ ∂σ := by
  have hi (i : Fin 6) : Integrable (fun η => F η i * G η i) σ :=
    ((Lp.memLp (↑(P i) : 𝓛)).ae_eq (hf i)).integrable_mul
      ((Lp.memLp (↑(Q i) : 𝓛)).ae_eq (hg i))
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial]
  rw [integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_congr rfl fun i _ =>
    inner_eq_integral_of_aeeq (↑(P i) : 𝓛) (↑(Q i) : 𝓛) (hf i) (hg i)

/-- A pure quadratic tests the degree-two projection and the whole field equally. -/
theorem self_oc_test (P : 𝓔) {F G : 𝕋 → 𝔽}
    (hf : ∀ i, ⇑(↑(P i) : 𝓛) =ᵐ[σ] fun η => F η i) (hg : Continuous G) :
    let Q : 𝓔 := WithLp.toLp 2 (fun i => ⟨harmonicProj 5 2 (fun η => G η i),
      harmonicProj_mem 5 2 _⟩)
    ⟪P, Q⟫ = ∫ η, ⟪F η, G η⟫ ∂σ := by
  intro Q
  have hG (i : Fin 6) : MemLp (fun η => G η i) 2 σ :=
    memLp_of_continuous_sphere ((EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ).continuous.comp hg)
  have hi (i : Fin 6) : Integrable (fun η => F η i * G η i) σ :=
    ((Lp.memLp (↑(P i) : 𝓛)).ae_eq (hf i)).integrable_mul (hG i)
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial]
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪(↑(P i) : 𝓛), harmonicProj 5 2 (fun η => G η i)⟫ = _
  rw [harmonicProj_of_ae_eq (hG i).coeFn_toLp.symm, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (P i).property]
  exact inner_eq_integral_of_aeeq _ _ (hf i) (hG i).coeFn_toLp

/-- Each angular quadratic has zero mean. -/
theorem self_oc_zero_mean (P : 𝓔) {F : 𝕋 → 𝔽}
    (hf : ∀ i, ⇑(↑(P i) : 𝓛) =ᵐ[σ] fun η => F η i) :
    (∫ η, F η ∂σ) = 0 := by
  have h : MemLp (fun _ : 𝕋 => (1 : ℝ)) 2 σ := memLp_const _
  have hm : h.toLp _ ∈ sphericalHarmonic 5 0 := by
    rw [sphericalHarmonic_zero_eq]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hi : MemLp F 2 σ := memLp_piLp_iff.mpr fun i =>
    (Lp.memLp (↑(P i) : 𝓛)).ae_eq (hf i)
  ext i
  have hz : ⟪h.toLp _, (↑(P i) : 𝓛)⟫ = 0 :=
    sphericalHarmonic_orthogonalFamily 5 (by decide : 0 ≠ 2) ⟨_, hm⟩ (P i)
  rw [inner_eq_integral_of_aeeq _ _ h.coeFn_toLp (hf i)] at hz
  rw [eval_integral_piLp (hi.integrable (by norm_num)).eval_piLp]
  simpa only [one_mul, PiLp.zero_apply, Pi.zero_apply] using hz

end HarmonicMap
