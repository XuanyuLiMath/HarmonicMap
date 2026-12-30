module

public import HarmonicMap.SixSphere.SelfWDParityContinuous
import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.Link.DegreeMass
import Mathlib.Tactic.Ring

/-!
# Even and odd parts of the angular mean

III.4A.2, III.4E.2 and III.4G.1 of `main.tex`. The constant
angular harmonic is unchanged by the antipodal map. Its two
parity projections therefore use only the reflection of height.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

private theorem cyl_mean_parity_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ v w E O : H} {x y : ℝ} (hφ : ⟪φ, φ⟫ = 1) (hv : v = x • φ) (hw : w = y • φ)
    (hr : E = (1 / 2 : ℝ) • (v + (-1 : ℝ) ^ (0 : ℕ) • w) ∧
      O = (1 / 2 : ℝ) • (v - (-1 : ℝ) ^ (0 : ℕ) • w)) :
    ‖E‖ ^ 2 = ((x + y) / 2) ^ 2 ∧ ‖O‖ ^ 2 = ((x - y) / 2) ^ 2 := by
  have hnorm (c : ℝ) : ‖c • φ‖ ^ 2 = c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, hφ,
      mul_one, sq]
  rw [hr.1, hr.2, hv, hw, pow_zero, one_smul, ← add_smul, ← sub_smul, smul_smul, smul_smul,
    hnorm, hnorm]
  constructor <;> ring

/-- Degree zero records the squared even and odd parts of the angular mean. -/
theorem self_cyl_mean_parity {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let E := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let F := fun z => ∫ η : 𝕋, y z η ∂σ
    let p := fun z => (F z + F (-z)) / 2
    let q := fun z => (F z - F (-z)) / 2
    (∀ z ∈ Icc (-1 : ℝ) 1, ‖E 0 z‖ ^ 2 = p z ^ 2 ∧ ‖O 0 z‖ ^ 2 = q z ^ 2) ∧
      (∫ z, ‖E 0 z‖ ^ 2 ∂ν) = ∫ z, p z ^ 2 ∂ν := by
  intro I a a' ρ y ν E O F p q
  obtain ⟨φ, hφ, hp⟩ := exists_harmonicProj_zero 5
  let V := fun z => harmonicProj 5 0 (fun η : 𝕋 => y z η)
  have hv (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : V z = F z • φ := by
    apply hp (y z)
    exact ((self_aw_four_profiles hu e f).2.2.2 z
      ((sq_le_one_iff_abs_le_one z).mpr (abs_le.mpr hz))).inner ℝ contDiffOn_const
  have h (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
      ‖E 0 z‖ ^ 2 = p z ^ 2 ∧ ‖O 0 z‖ ^ 2 = q z ^ 2 := by
    have hn : -z ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hz.2, neg_le.mp hz.1⟩
    exact cyl_mean_parity_sq (E := E 0 z) (O := O 0 z) hφ (hv z hz) (hv (-z) hn)
      ((self_wd_parity_continuous hu e f 0).2.2 z hz)
  refine ⟨h, integral_congr_ae ?_⟩
  filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with z hz
  exact (h z (abs_le.mp ((sq_le_one_iff_abs_le_one z).mp (sub_pos.mp hz).le))).1

end HarmonicMap
