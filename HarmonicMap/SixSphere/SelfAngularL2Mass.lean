module

public import HarmonicMap.Defs.SelfAngularL2
import HarmonicMap.Analysis.L2Parseval
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Mass and pairings of angular fields

III.5A.1 of `main.tex`, (5A.2). At each height the angular inner
product is a sum of six scalar L² pairings. Their continuity does
not require a common exceptional set for the angular representatives.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Each angular slice belongs to the vector-valued L² space. -/
theorem self_angular_l2_mem {F : ℝ → 𝕋 → 𝔽} (hf : IsAngularL2Family F)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : MemLp (F t) 2 σ := by
  refine memLp_piLp_iff.mpr fun i => ?_
  obtain ⟨g, -, he⟩ := hf i
  exact (Lp.memLp (g t)).ae_eq (he t ht)

/-- The angle-integrated pairing of two L² families is continuous in height. -/
theorem self_angular_l2_inner {F G : ℝ → 𝕋 → 𝔽}
    (hf : IsAngularL2Family F) (hg : IsAngularL2Family G) :
    ContinuousOn (fun t => ∫ η, ⟪F t η, G t η⟫ ∂σ) (Icc (-1) 1) := by
  have hc (i : Fin 6) :
      ContinuousOn (fun t => ∫ η, F t η i * G t η i ∂σ) (Icc (-1) 1) := by
    obtain ⟨f, cf, ef⟩ := hf i
    obtain ⟨g, cg, eg⟩ := hg i
    refine (cf.inner (𝕜 := ℝ) cg).congr fun t ht => ?_
    exact (inner_eq_integral_of_aeeq (f t) (g t) (ef t ht) (eg t ht)).symm
  refine (continuousOn_finsetSum Finset.univ (fun i _ => hc i)).congr fun t ht => ?_
  have hF := memLp_piLp_iff.mp (self_angular_l2_mem hf ht)
  have hG := memLp_piLp_iff.mp (self_angular_l2_mem hg ht)
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial]
  exact integral_finsetSum _ fun i _ => (hF i).integrable_mul (hG i)

/-- The squared angular mass is continuous up to the poles. -/
theorem self_angular_l2_sq {F : ℝ → 𝕋 → 𝔽} (hf : IsAngularL2Family F) :
    ContinuousOn (fun t => ∫ η, ‖F t η‖ ^ 2 ∂σ) (Icc (-1) 1) := by
  simpa only [real_inner_self_eq_norm_sq] using self_angular_l2_inner hf hf

end HarmonicMap
