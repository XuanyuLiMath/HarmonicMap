module

public import HarmonicMap.Defs.SelfHD
public import HarmonicMap.Defs.SelfWS
import HarmonicMap.SixSphere.SelfWHStrongIntegral
import HarmonicMap.SixSphere.SelfOSParseval
import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.ParityParts
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The strong high-mode costs in the two height parities

III.4G.4 and III.5B.4 of `main.tex`. Apply the parallelogram law to
the two raising terms and to each angular mass in (AW3). Reflection
preserves the height law, so the two costs recover the original integral.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem hd_high_parity (x y : 𝓗) :
    let v := fun c : ℝ => (1 / 2 : ℝ) • (x + c • y)
    2 * (‖v 1‖ ^ 2 + ‖v (-1)‖ ^ 2) = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  intro v
  simp only [v, one_smul, neg_one_smul, ← sub_eq_add_neg, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  linarith only [parallelogram_law_with_norm ℝ x y]

private theorem hd_high_point {b d : 𝔽 → 𝔽}
    (hb : Continuous fun η : 𝕋 => b η) (hd : Continuous fun η : 𝕋 => d η) (t : ℝ) :
    let F := fun (c : ℝ) w => (1 / 2 : ℝ) • (b w + c • d w)
    2 * (selfHDHigh (F 1) t + selfHDHigh (F (-1)) t) =
      selfHDHigh b t + selfHDHigh d (-t) := by
  intro F
  let X := fun (g : 𝔽 → 𝔽) n k => harmonicProj 5 n (fun η : 𝕋 => g η k)
  let A := fun g n => (selfModeU n)⁻¹ • ∑ k, degreeStep 5 (n + 1) k (X g n k)
  let M := fun g n => ∑ k, ‖X g n k‖ ^ 2
  let Y := fun g => ∑' i : ℕ, M g (i + 4)
  have hx (c : ℝ) (n : ℕ) (k : Fin 6) :
      X (F c) n k = (1 / 2 : ℝ) • (X b n k + c • X d n k) := by
    have ib := memLp_of_continuous_sphere ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hb)
    have id := memLp_of_continuous_sphere ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hd)
    change harmonicProj 5 n (fun η : 𝕋 => 1 / 2 * (b η k + c * d η k)) = _
    simp_rw [mul_add, ← mul_assoc]
    rw [smul_add, smul_smul]
    exact harmonicProj_linear_combo (j := n) (1 / 2) (1 / 2 * c)
      ib.coeFn_toLp.symm id.coeFn_toLp.symm
  have ha (n : ℕ) :
      2 * (‖A (F 1) n‖ ^ 2 + ‖A (F (-1)) n‖ ^ 2) = ‖A b n‖ ^ 2 + ‖A d n‖ ^ 2 := by
    have h (c : ℝ) : A (F c) n = (1 / 2 : ℝ) • (A b n + c • A d n) := by
      simp only [A, hx, map_smul, map_add, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [smul_comm, smul_add, smul_comm _ c]
    rw [h, h]
    exact hd_high_parity (A b n) (A d n)
  have hm (n : ℕ) :
      2 * (M (F 1) n + M (F (-1)) n) = M b n + M d n := by
    unfold M
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hx, hx]
    exact hd_high_parity (X b n k) (X d n k)
  have hs (g : 𝔽 → 𝔽) (hg : Continuous fun η : 𝕋 => g η) :
      Summable (fun i : ℕ => M g (i + 4)) := by
    simpa only [M, X, real_inner_self_eq_norm_sq] using
      (summable_nat_add_iff 3).mpr (self_os_parseval hg hg).summable
  have hf (c : ℝ) : Continuous fun η : 𝕋 => F c η :=
    (hb.add (hd.const_smul c)).const_smul (1 / 2 : ℝ)
  have hy : 2 * (Y (F 1) + Y (F (-1))) = Y b + Y d := by
    unfold Y
    rw [← (hs _ (hf 1)).tsum_add (hs _ (hf (-1))), ← tsum_mul_left,
      ← (hs _ hb).tsum_add (hs _ hd)]
    exact tsum_congr fun i => hm (i + 4)
  let H := fun (g : 𝔽 → 𝔽) (z : ℝ) =>
    4.42 * Real.sqrt (1 - z ^ 2) * ‖A g 2‖ ^ 2 + 5.6 * ‖A g 3‖ ^ 2 +
      2 * M g 2 + 2 * M g 3 + 15.3 * Y g
  change 2 * (H (F 1) t + H (F (-1)) t) = H b t + H d (-t)
  unfold H
  rw [neg_sq]
  linear_combination 4.42 * Real.sqrt (1 - t ^ 2) * ha 2 + 5.6 * ha 3 +
    2 * hm 2 + 2 * hm 3 + 15.3 * hy

/-- Both height parities together account for the strong high-mode cost of (AW3). -/
theorem self_hd_high {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let F := fun (c : ℝ) t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => selfHDHigh (F 1 t) t + selfHDHigh (F (-1) t) t) ν ∧
      selfWSHigh u e f = ∫ t, selfHDHigh (F 1 t) t + selfHDHigh (F (-1) t) t ∂ν := by
  intro B a r Z q F ν
  let S := fun t => selfHDHigh (q t) t
  let H := fun t => selfHDHigh (F 1 t) t + selfHDHigh (F (-1) t) t
  have is : Integrable S ν := (self_wh_strong_integral hu e f 0 0 0).1
  have hr := self_angular_reflect a
  have ineg : Integrable (fun t => S (-t)) ν := hr.integrable_comp_of_integrable is
  have he : (∫ t, S (-t) ∂ν) = ∫ t, S t ∂ν :=
    hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding S
  have hp : ∀ᵐ t ∂ν, 2 * H t = S t + S (-t) := by
    have cq (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : Continuous fun η : 𝕋 => q t η :=
      (self_aw_slice (self_aw_coordinates hu e f).2 ht).sub continuous_subtype_val
    filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t ht
    have ht' : t ∈ Icc (-1 : ℝ) 1 :=
      abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht).le)
    exact hd_high_point (b := q t) (d := q (-t)) (cq t ht')
      (cq (-t) ⟨neg_le_neg ht'.2, neg_le.mp ht'.1⟩) t
  obtain ⟨hi, h⟩ := self_pair_mean is ineg rfl he hp
  exact ⟨hi, h.symm⟩

end HarmonicMap
