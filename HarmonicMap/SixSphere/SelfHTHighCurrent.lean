module

public import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.SixSphere.SelfAWFourContinuous
import HarmonicMap.Sphere.ParityParts

/-!
# Angular current of the high modes

III.5B.2 of `main.tex`, (HT). In the rotation pairing of III.2C.1,
vanishing of the first four input degrees removes the corresponding
terms of the scalar Parseval expansions.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem ht_high_pair {f g : 𝕋 → ℝ} (hf : MemLp f 2 σ) (hg : MemLp g 2 σ)
    (hz : ∀ n < 4, harmonicProj 5 n g = 0) :
    HasSum (fun n => ⟪harmonicProj 5 (n + 4) f, harmonicProj 5 (n + 4) g⟫)
      (∫ η, f η * g η ∂σ) := by
  have h := hasSum_inner_starProjection (hf.toLp _) (hg.toLp _)
  rw [inner_eq_integral_of_aeeq _ _ hf.coeFn_toLp hg.coeFn_toLp] at h
  simp only [← harmonicProj_of_ae_eq hf.coeFn_toLp.symm,
    ← harmonicProj_of_ae_eq hg.coeFn_toLp.symm] at h
  have h₀ : (∑ n ∈ range 4, ⟪harmonicProj 5 n f, harmonicProj 5 n g⟫) = 0 :=
    sum_eq_zero fun n hn => by rw [hz n (mem_range.mp hn), inner_zero_right]
  simpa only [h₀, sub_zero] using (hasSum_nat_add_iff' 4).mpr h

/-- Pair the angular current with a field supported in degrees at least four. -/
theorem self_ht_high_current {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hb : ∀ n < 4, ∀ k : Fin 6, harmonicProj 5 n (fun η => B η k) = 0) :
    HasSum (fun n => ∑ k : Fin 6, ⟪harmonicProj 5 (n + 4) (fun η => currentOperator B η k),
      harmonicProj 5 (n + 4) (fun η => B η k)⟫)
      (∫ η : 𝕋, ⟪B η, currentOperator B η⟫ ∂σ) := by
  have hc (k : Fin 6) : MemLp (fun η : 𝕋 => currentOperator B η k) 2 σ :=
    memLp_of_continuous_sphere
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (self_aw_four_continuous hB))
  have hm (k : Fin 6) : MemLp (fun η : 𝕋 => B η k) 2 σ :=
    memLp_of_continuous_sphere ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
      (continuous_sphere_restrict hB.continuousOn))
  have hi (k : Fin 6) : Integrable (fun η : 𝕋 => currentOperator B η k * B η k) σ :=
    (hc k).integrable_mul (hm k)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [integral_finsetSum univ fun k _ => hi k]
  exact hasSum_sum (s := univ) fun k _ => ht_high_pair (hc k) (hm k) (fun n hn => hb n hn k)

end HarmonicMap
