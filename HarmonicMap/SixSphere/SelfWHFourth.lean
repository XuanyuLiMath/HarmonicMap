module

public import HarmonicMap.SixSphere.SelfRotationEigen
import HarmonicMap.SixSphere.SelfMomentElevenAxial
import HarmonicMap.Analysis.LadderNorms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The transverse fourth harmonic in the height projection

III.4A.4, `main.tex` lines 13850–13864. Raising a transverse linear
coordinate three times gives the test in (4A.3). Polarization of the
ladder identity determines the two lower-degree terms to subtract.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem wh_fourth_step {a : 𝔼} (ha : ‖a‖ = 1) (j : ℕ) {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 (j + 1)) {c u : ℝ}
    (hc : dirStep 6 (j + 1) a (dirStep 6 j a φ) = c • φ)
    (hu : (2 * (j : ℝ) + 9) * u = 1 + (2 * (j : ℝ) + 5) * c) :
    dirStep 6 (j + 1) a (dirStep 6 (j + 2) a φ) = u • φ := by
  have hn {z : 𝓛} (hz : z ∈ sphericalHarmonic 6 (j + 1)) :=
    (sphere_harmonicLadder ha).identity6 hz (dirStep_mem (j + 2) a z)
      (dirStep_mem j a z) (sphereMul_eq_dirStep_add a hz).1
  have ht (ψ : 𝓛) (hψ : ψ ∈ sphericalHarmonic 6 (j + 1)) :
      ⟪dirStep 6 (j + 1) a (dirStep 6 (j + 2) a φ) - u • φ, ψ⟫ = (0 : ℝ) := by
    have h := hn (Submodule.add_mem _ hφ hψ)
    simp only [map_add, norm_add_sq_real] at h
    have hl := self_moment_eleven_adjoint a (dirStep_mem j a φ) hψ
    rw [hc, real_inner_smul_left] at hl
    rw [inner_sub_left, real_inner_smul_left, self_moment_eleven_adjoint a (dirStep_mem _ _ _) hψ]
    apply mul_left_cancel₀ (show 2 * (j : ℝ) + 9 ≠ 0 by positivity)
    rw [mul_zero, mul_sub, ← mul_assoc _ u, hu]
    linarith only [h, hn hφ, hn hψ, congrArg ((2 * (j : ℝ) + 5) * ·) hl]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (ht _ (Submodule.sub_mem _ (dirStep_mem _ _ _) (Submodule.smul_mem _ _ hφ))))

private theorem wh_fourth_ae {a b : 𝔼} {s p v Q : 𝓛}
    (es : ⇑s =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), b⟫)
    (ep : sphereMul 6 a s = p)
    (ev : sphereMul 6 a p = v + (1 / 9 : ℝ) • s)
    (eq : sphereMul 6 a v = Q + (16 / 99 : ℝ) • p) :
    ⇑Q =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), b⟫ * ⟪(ξ : 𝔼), a⟫ * (⟪(ξ : 𝔼), a⟫ ^ 2 - 3 / 11) := by
  have ep' : ⇑p =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), a⟫ * s ξ := by
    rw [← ep]
    exact coeFn_sphereMul 6 a s
  have ev' : ⇑v =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), a⟫ * p ξ - 1 / 9 * s ξ := by
    rw [eq_sub_of_add_eq ev.symm]
    filter_upwards [Lp.coeFn_sub (sphereMul 6 a p) ((1 / 9 : ℝ) • s),
      Lp.coeFn_smul (1 / 9 : ℝ) s, coeFn_sphereMul 6 a p] with ξ h h' hm
    rw [h, Pi.sub_apply, h', Pi.smul_apply, smul_eq_mul, hm]
  rw [eq_sub_of_add_eq eq.symm]
  filter_upwards [Lp.coeFn_sub (sphereMul 6 a v) ((16 / 99 : ℝ) • p),
    Lp.coeFn_smul (16 / 99 : ℝ) p, coeFn_sphereMul 6 a v, ev', ep', es]
    with ξ h h' hm hx hy hs'
  rw [h, Pi.sub_apply, h', Pi.smul_apply, smul_eq_mul, hm, hx, hy, hs']
  ring

/-- One transverse coordinate of the degree-four test in (4A.3). -/
theorem self_wh_fourth {a b : 𝔼} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = (0 : ℝ)) :
    ∃ Q : 𝓛, Q ∈ sphericalHarmonic 6 4 ∧
      ⇑Q =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), b⟫ * ⟪(ξ : 𝔼), a⟫ * (⟪(ξ : 𝔼), a⟫ ^ 2 - 3 / 11) := by
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕊 => (1 : ℝ))
  have hone : ⇑one =ᵐ[μ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have h₀ : one ∈ sphericalHarmonic 6 0 := by
    rw [sphericalHarmonic_zero_eq]
    exact Submodule.mem_span_singleton_self one
  let s := sphereMul 6 b one
  let p := dirStep 6 2 a s
  let v := dirStep 6 3 a p
  have hs : s ∈ sphericalHarmonic 6 1 := (sphereMul_mem_of_zero hb h₀).1
  have hp : p ∈ sphericalHarmonic 6 2 := dirStep_mem _ _ _
  have hv : v ∈ sphericalHarmonic 6 3 := dirStep_mem _ _ _
  have hz : dirStep 6 0 a s = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hq := dirStep_mem 0 a s
    rw [inner_dirStep_left _ _ _ hq]
    have h := (sphereMul_zero_dirStep b a h₀ hq).2
    rw [real_inner_comm a b, hab, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have h₁ : dirStep 6 1 a p = (1 / 9 : ℝ) • s :=
    wh_fourth_step ha 0 hs (c := 0) (by rw [hz, map_zero, zero_smul]) (by norm_num)
  have h₂ : dirStep 6 2 a v = (16 / 99 : ℝ) • p :=
    wh_fourth_step ha 1 hp (c := 1 / 9) (by rw [h₁, map_smul]) (by norm_num)
  have ep : sphereMul 6 a s = p := by
    rw [(sphereMul_eq_dirStep_add (l := 0) a hs).1, hz, add_zero]
  have ev : sphereMul 6 a p = v + (1 / 9 : ℝ) • s := by
    rw [(sphereMul_eq_dirStep_add (l := 1) a hp).1, h₁]
  have eq : sphereMul 6 a v = dirStep 6 4 a v + (16 / 99 : ℝ) • p := by
    rw [(sphereMul_eq_dirStep_add (l := 2) a hv).1, h₂]
  refine ⟨dirStep 6 4 a v, dirStep_mem _ _ _, ?_⟩
  have es : ⇑s =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), b⟫ := by
    filter_upwards [coeFn_sphereMul 6 b one, hone] with ξ h h'
    unfold s
    rw [h, h', mul_one]
  exact wh_fourth_ae es ep ev eq

end HarmonicMap
