module

public import HarmonicMap.Defs.SelfMode
public import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The odd lowering coordinate in (WH9)

III.4F.3 and III.5D.1 of `main.tex`. Projecting the odd displacement
before contraction gives the odd part of the contracted quadratic.
The two normalizations agree because the lowering factor is √(5/6).
-/

open Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

private theorem hb_one_odd_projection {x y : 𝕋 → ℝ} (hx : Continuous x) (hy : Continuous y) :
    harmonicProj 5 2 (fun η => 1 / 2 * (x η + (-1) * y η)) =
      (2 : ℝ)⁻¹ • (harmonicProj 5 2 x - harmonicProj 5 2 y) := by
  have mx := memLp_of_continuous_sphere hx
  have my := memLp_of_continuous_sphere hy
  have h (η : 𝕋) : 1 / 2 * (x η + (-1) * y η) = 1 / 2 * x η + -(1 / 2) * y η := by
    ring
  simp_rw [h]
  rw [harmonicProj_linear_combo _ _ mx.coeFn_toLp.symm my.coeFn_toLp.symm,
    neg_smul, ← sub_eq_add_neg, ← smul_sub, one_div]

/-- The odd term charged with coefficient 15 in (WH9) is the lowering mode of (HB). -/
theorem self_hb_odd_lowering {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let n := e (Fin.last 6)
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
    let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
    let Z := fun i z => ∑ k : Fin 6, degreeStep 5 1 k (B i k z)
    let T₀ := fun z => (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z 2 z - Z 2 (-z)))
    let q₀ := fun t w => p₀ t w - w
    let F := fun t w => (1 / 2 : ℝ) • (q₀ t w + (-1 : ℝ) • q₀ (-t) w)
    let D₂ := fun z k => harmonicProj 5 2 (fun η : 𝕋 => F z η k)
    let U₂ := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (D₂ t k))
    ∀ t ∈ Icc (-1 : ℝ) 1, T₀ t = U₂ t := by
  intro n G r u₀ p₀ B Z T₀ q₀ F D₂ U₂ t ht
  have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have cq (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) (k : Fin 6) :
      Continuous fun η : 𝕋 => q₀ z η k :=
    (EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ).continuous.comp
      ((self_aw_slice (self_aw_coordinates hu e f).2 hz).sub continuous_subtype_val)
  have hd (k : Fin 6) : D₂ t k = (2 : ℝ)⁻¹ • (B 2 k t - B 2 k (-t)) :=
    hb_one_odd_projection (cq t ht k) (cq (-t) hn k)
  have hv : (selfModeV 2)⁻¹ = Real.sqrt 6 / Real.sqrt 5 := by
    rw [show selfModeV 2 = Real.sqrt (5 / 6) by norm_num [selfModeV],
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5), inv_div]
  simp only [T₀, U₂, Z, hd, hv, map_smul, map_sub, ← Finset.smul_sum, Finset.sum_sub_distrib]

end HarmonicMap
