module

public import HarmonicMap.SixSphere.SelfWDParityContinuous
public import HarmonicMap.SixSphere.SelfWDTailContinuous
import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.Sphere.ParityParts
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Parity of the integrated angular tail

III.4E.2, `main.tex` lines 15308–15335. In each angular degree the two
parity masses sum to the average at opposite heights. Summing from
degree four and reflecting the signed height preserves the integral.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem cyl_tail_summable {y : 𝕋 → ℝ} (hy : Continuous y) :
    Summable (fun j : ℕ => ‖harmonicProj 5 (j + 4) y‖ ^ 2) := by
  have h := memLp_of_continuous_sphere hy
  have hs : Summable (fun j : ℕ => ‖harmonicProj 5 (j + 1) y‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using (self_delta_pair h h).summable
  exact (summable_nat_add_iff 3).mpr hs

private theorem cyl_tail_split (n : ℕ) (v w : 𝓗) :
    2 * (‖(1 / 2 : ℝ) • (v + (-1 : ℝ) ^ n • w)‖ ^ 2 +
      ‖(1 / 2 : ℝ) • (v - (-1 : ℝ) ^ n • w)‖ ^ 2) = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℝ v ((-1 : ℝ) ^ n • w)
  rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith only [h]

private theorem cyl_tail_point {y g : 𝔽 → ℝ} (cy : Continuous fun η : 𝕋 => y η)
    (cn : Continuous fun η : 𝕋 => g η) :
    let E := fun i => harmonicProj 5 i (fun η : 𝕋 => (y η + g (-(η : 𝔽))) / 2)
    let O := fun i => harmonicProj 5 i (fun η : 𝕋 => (y η - g (-(η : 𝔽))) / 2)
    let V := fun i => harmonicProj 5 i (fun η : 𝕋 => y η)
    let W := fun i => harmonicProj 5 i (fun η : 𝕋 => g η)
    (∀ i, E i = (1 / 2 : ℝ) • (V i + (-1 : ℝ) ^ i • W i) ∧
      O i = (1 / 2 : ℝ) • (V i - (-1 : ℝ) ^ i • W i)) →
    2 * ((∑' j, ‖E (j + 4)‖ ^ 2) + ∑' j, ‖O (j + 4)‖ ^ 2) =
      (∑' j, ‖V (j + 4)‖ ^ 2) + ∑' j, ‖W (j + 4)‖ ^ 2 := by
  intro E O V W h
  have ca : Continuous (fun η : 𝕋 => g (-(η : 𝔽))) := cn.comp continuous_neg
  have se : Summable (fun j : ℕ => ‖E (j + 4)‖ ^ 2) :=
    cyl_tail_summable ((cy.add ca).div_const 2)
  have so : Summable (fun j : ℕ => ‖O (j + 4)‖ ^ 2) :=
    cyl_tail_summable ((cy.sub ca).div_const 2)
  have sv : Summable (fun j : ℕ => ‖V (j + 4)‖ ^ 2) := cyl_tail_summable cy
  have sw : Summable (fun j : ℕ => ‖W (j + 4)‖ ^ 2) := cyl_tail_summable cn
  rw [← se.tsum_add so, ← tsum_mul_left, ← sv.tsum_add sw]
  refine tsum_congr fun j => ?_
  rw [(h (j + 4)).1, (h (j + 4)).2]
  exact cyl_tail_split (j + 4) (V (j + 4)) (W (j + 4))

private theorem cyl_tail_mean {ν : Measure ℝ} (hn : MeasurePreserving (fun z : ℝ => -z) ν ν)
    {E O V : ℝ → ℝ} (he : Integrable E ν) (ho : Integrable O ν) (hi : Integrable V ν)
    (hp : ∀ᵐ z ∂ν, 2 * (E z + O z) = V z + V (-z)) :
    (∫ z, E z ∂ν) + (∫ z, O z ∂ν) = ∫ z, V z ∂ν := by
  have hr : Integrable (fun z => V (-z)) ν := hn.integrable_comp_of_integrable hi
  have hi' : (∫ z, V (-z) ∂ν) = ∫ z, V z ∂ν :=
    hn.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding V
  rw [← integral_add he ho]
  exact (self_pair_mean (H := fun z => E z + O z) hi hr rfl hi' hp).2

/-- The masses of the parity tails add to the full tail mass after height integration. -/
theorem self_cyl_tail_parity {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let E := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let V := fun n t => harmonicProj 5 n (fun η : 𝕋 => y t η)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := fun (P : ℕ → ℝ → 𝓗) z => ∑' j, ‖P (j + 4) z‖ ^ 2
    Integrable (H E) ν → Integrable (H O) ν → Integrable (H V) ν ∧
      (∫ z, H E z ∂ν) + (∫ z, H O z ∂ν) = ∫ z, H V z ∂ν := by
  intro I a a' ρ y E O V ν H he ho
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  let Y := fun z (η : 𝕋) => y z η
  have hy : ContinuousOn Y.uncurry ((Icc (-1 : ℝ) 1) ×ˢ (univ : Set 𝕋)) :=
    (self_aw_coordinates hu e f).1
  have hv (n : ℕ) : ContinuousOn (V n) (Icc (-1) 1) := (self_aw_projection hu e a' n).1
  have hc : ContinuousOn (H V) (Icc (-1) 1) := self_wd_tail_continuous (y := Y) hy hv 3
  have hi : Integrable (H V) ν := self_pair_integrable a ha hc
  refine ⟨hi, cyl_tail_mean (self_angular_reflect a) he ho hi ?_⟩
  filter_upwards [(self_angular_poles a ha).1] with z hz
  have h : z ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one z).mp (sub_pos.mp hz).le)
  have h' : -z ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg h.2, neg_le.mp h.1⟩
  have cy : Continuous (Y z) := self_aw_slice (g := Y) hy h
  have cn : Continuous (Y (-z)) := self_aw_slice (g := Y) hy h'
  have heo (n : ℕ) : E n z = (1 / 2 : ℝ) • (V n z + (-1 : ℝ) ^ n • V n (-z)) ∧
      O n z = (1 / 2 : ℝ) • (V n z - (-1 : ℝ) ^ n • V n (-z)) :=
    (self_wd_parity_continuous hu e f n).2.2 z h
  exact cyl_tail_point (y := y z) (g := y (-z)) cy cn heo

end HarmonicMap
