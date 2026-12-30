module

public import HarmonicMap.SixSphere.SelfAWCoordinates
public import HarmonicMap.SixSphere.SelfWDTailContinuous
import HarmonicMap.SixSphere.SelfAWProjection
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.Sphere.ParityParts

/-!
# Separating angular degrees three and four

III.4E.2 of `main.tex`, lines 15308–15335. The positive angular
tails are continuous in height. Splitting off the first summand
before integration isolates the two degrees in the last pairing.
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

private theorem cyl_tail_shift {m : ℕ → ℝ} (hm : Summable (fun i => m (i + 1))) (k : ℕ) :
    (∑' i, m (i + k)) = m k + ∑' i, m (i + (k + 1)) := by
  have hs : Summable m := (summable_nat_add_iff 1).mp hm
  have ht := (summable_nat_add_iff k).mpr hs
  have he (i : ℕ) : i + 1 + k = i + (k + 1) :=
    (Nat.add_right_comm i 1 k).trans (Nat.add_assoc i k 1)
  simpa only [Nat.zero_add, he] using ht.tsum_eq_zero_add

/-- Every positive angular tail is integrable, with exact splits at three and four. -/
theorem self_cyl_tail_four {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let V := fun n t => harmonicProj 5 n (fun η : 𝕋 => y t η)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let m := fun n z => ‖V n z‖ ^ 2
    let H := fun k z => ∑' i : ℕ, m (i + k) z
    (∀ k, Integrable (H (k + 1)) ν) ∧
      (∫ z, H 3 z ∂ν) = (∫ z, m 3 z ∂ν) + (∫ z, H 4 z ∂ν) ∧
      (∫ z, H 4 z ∂ν) = (∫ z, m 4 z ∂ν) + (∫ z, H 5 z ∂ν) := by
  intro I a a' ρ y V ν m H
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hy := (self_aw_coordinates hu e f).1
  have hv (n : ℕ) : ContinuousOn (V n) (Icc (-1) 1) := (self_aw_projection hu e a' n).1
  have hi (k : ℕ) : Integrable (H (k + 1)) ν :=
    self_pair_integrable a ha (self_wd_tail_continuous hy hv k)
  have he (k : ℕ) : (∫ z, H k z ∂ν) = (∫ z, m k z ∂ν) + (∫ z, H (k + 1) z ∂ν) := by
    have hm : Integrable (m k) ν := self_pair_integrable a ha ((hv k).norm.pow 2)
    rw [← integral_add hm (hi k)]
    apply integral_congr_ae
    filter_upwards [(self_angular_poles a ha).1] with z hz
    have ht : z ∈ Icc (-1 : ℝ) 1 := abs_le.mp ((sq_le_one_iff_abs_le_one z).mp (sub_pos.mp hz).le)
    have h := memLp_of_continuous_sphere (self_aw_slice hy ht)
    refine cyl_tail_shift (m := fun n => m n z) ?_ k
    simpa only [real_inner_self_eq_norm_sq] using (self_delta_pair h h).summable
  exact ⟨hi, he 3, he 4⟩

end HarmonicMap
