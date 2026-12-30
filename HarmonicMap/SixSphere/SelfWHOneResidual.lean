module

public import HarmonicMap.Defs.SelfCyl
import HarmonicMap.SixSphere.SelfCylSplit
import HarmonicMap.SixSphere.SelfCylUnique
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.Analysis.BandOperator

/-!
# Low height moments after removing one round degree

III.4F.2, `main.tex` lines 15677–15763. Remove all round projections
through the given degree. In the first angular mode the lower terms
vanish, and the residual is orthogonal to every lifted test of total
degree at most the cutoff.
-/

open MeasureTheory Metric Set Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem wh_one_cut (φ : 𝓛) {j : ℕ} {ψ : 𝓛} (hψ : ψ ∈ selfCylRound j) :
    ⟪φ - ∑ k ∈ range (j + 1), (sphericalHarmonic 6 k).starProjection φ, ψ⟫ = 0 := by
  unfold selfCylRound at hψ
  induction hψ using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, hi, hw⟩ := hw
    have hi' : i ∈ range (j + 1) := mem_range.mpr (Nat.lt_succ_of_le hi)
    rw [real_inner_comm, inner_sub_right, inner_sum, sum_eq_single_of_mem i hi']
    · rw [inner_starProjection_of_mem hw, sub_self]
    · intro k _ hk
      exact sphericalHarmonic_orthogonalFamily 6 hk.symm ⟨w, hw⟩
        ⟨_, Submodule.starProjection_apply_mem _ φ⟩
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]

private theorem wh_one_sum_cut {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : X →L[ℝ] X) (U : ℝ → X) (W : ℕ → ℝ → X) (j : ℕ) (t : ℝ)
    (hz : ∀ k < j, P (W k t) = 0) :
    P ((U - ∑ k ∈ range (j + 1), W k) t) = P (U t) - P (W j t) := by
  have hzero : ∑ k ∈ range j, P (W k t) = 0 :=
    sum_eq_zero fun k hk => hz k (mem_range.mp hk)
  simp only [Pi.sub_apply, Finset.sum_apply, map_sub, map_sum]
  rw [sum_range_succ, hzero, zero_add]

private theorem wh_one_profile_cut {e : OrthonormalBasis (Fin 7) ℝ 𝔼}
    {p : ℕ → 𝓛} {W : ℕ → ℝ → 𝓗} {j : ℕ}
    (hp : ∀ k, selfCylProfile e (p k) (fun z => (sphericalHarmonic 5 1).starProjection (W k z)))
    (hz : ∀ k, k < j → p k = 0) (U : ℝ → 𝓗) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (sphericalHarmonic 5 1).starProjection ((U - ∑ k ∈ range (j + 1), W k) t) =
      (sphericalHarmonic 5 1).starProjection (U t) -
        (sphericalHarmonic 5 1).starProjection (W j t) := by
  refine wh_one_sum_cut (sphericalHarmonic 5 1).starProjection U W j t fun k hk => ?_
  have hk' := hp k
  rw [hz k hk] at hk'
  exact self_cyl_unique hk' (self_cyl_profile_zero e) t ht

/-- Subtracting the first surviving round degree kills all first-mode tests up to that degree. -/
theorem self_wh_one_residual {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛}
    {U V : ℝ → 𝓗} {j n : ℕ} (hj : n + 1 ≤ j) (h : selfCylProfile e φ U)
    (hv : ∀ t ∈ Icc (-1 : ℝ) 1, V t = (sphericalHarmonic 5 1).starProjection (U t))
    {p : ℕ → 𝓛} {W : ℕ → ℝ → 𝓗}
    (hW : ∀ k, selfCylProfile e ((sphericalHarmonic 6 k).starProjection φ) (W k))
    (hp : ∀ k, selfCylProfile e (p k) (fun z => (sphericalHarmonic 5 1).starProjection (W k z)))
    (hz : ∀ k, k < j → p k = 0) {v : 𝓗} (h₁ : v ∈ sphericalHarmonic 5 1) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, (t ^ n * Real.sqrt (1 - t ^ 2)) *
      ⟪V t - (sphericalHarmonic 5 1).starProjection (W j t), v⟫ ∂ν) = 0 := by
  intro a ν
  obtain ⟨ψ, hψ, hw⟩ := self_cyl_extend_atom e n h₁
  have ho := wh_one_cut φ (self_cyl_round_mono hj hψ)
  have hs := self_cyl_profile_sum (range (j + 1))
    (fun k => (sphericalHarmonic 6 k).starProjection φ) W (fun k _ => hW k)
  refine Eq.trans ?_ ((self_cyl_profile_inner (self_cyl_profile_sub h hs) hw).symm.trans ho)
  refine integral_congr_ae ?_
  filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t ht
  have ht' : t ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht).le)
  rw [selfCylAtom, ite_eq_left ht', pow_one, real_inner_smul_right, hv t ht',
    ← wh_one_profile_cut hp hz U ht',
    Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr h₁]

end HarmonicMap
