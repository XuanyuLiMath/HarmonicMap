module

public import HarmonicMap.SixSphere.SelfEvenTest
import HarmonicMap.SixSphere.SelfG17Zonal
import HarmonicMap.Sphere.QuadraticClasses
import HarmonicMap.Sphere.Parseval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The normalized zonal quadratic in the source frame

III.3C.4, `main.tex` lines 12600–12639. The centered square in the
last direction represents the last diagonal entry on degree two.
Pairing it with the coordinate tests gives the matrix of the unit mode.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem even_zonal_pair (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (l : Fin 7)
    {β : 𝓛} (he : ⇑β =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e l⟫ ^ 2 - 1 / 7)
    {p : 𝓛} (hp : p ∈ sphericalHarmonic 6 2) :
    ⟪(Real.sqrt 147 / 2) • β, p⟫ * Real.sqrt 42 = 7 * selfEvenEntry e p l l := by
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕊 => (1 : ℝ))
  have hone : ⇑one =ᵐ[μ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have h₀ : one ∈ sphericalHarmonic 6 0 := by
    rw [sphericalHarmonic_zero_eq]
    exact Submodule.mem_span_singleton_self one
  have hz : ⟪one, p⟫ = 0 :=
    sphericalHarmonic_orthogonalFamily 6 (by decide : 0 ≠ 2) ⟨_, h₀⟩ ⟨_, hp⟩
  have hq : ⇑(β + (1 / 7 : ℝ) • one) =ᵐ[μ] fun ξ =>
      ⟪(ξ : 𝔼), e l⟫ * ⟪(ξ : 𝔼), e l⟫ := by
    filter_upwards [Lp.coeFn_add β ((1 / 7 : ℝ) • one), Lp.coeFn_smul (1 / 7 : ℝ) one,
      he, hone] with ξ h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃, h₄, mul_one, sub_add_cancel, sq]
  have hs : Real.sqrt 147 / 2 * Real.sqrt 42 = 7 * Real.sqrt (63 / 2) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold selfEvenEntry
  rw [← inner_eq_integral_of_aeeq _ p hq Filter.EventuallyEq.rfl, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, hz, mul_zero, add_zero, mul_right_comm, hs,
    mul_assoc]

/-- The unit zonal harmonic and its trace-free diagonal matrix in (RE10). -/
theorem self_even_zonal_entry (e : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let a := e (Fin.last 6)
    ∃ Z : 𝓛, Z ∈ sphericalHarmonic 6 2 ∧
      (⇑Z =ᵐ[μ] fun ξ => Real.sqrt 147 / 2 * (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7)) ∧
      ‖Z‖ ^ 2 = 1 ∧ ∀ i j, selfEvenEntry e Z i j =
        if i = j then (if i = Fin.last 6 then 6 else -1) / Real.sqrt 42 else 0 := by
  intro a
  let l := Fin.last 6
  obtain ⟨B, hB, hcoe, -⟩ := exists_quadratic_classes e
  let β := B l l
  have he : ⇑β =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e l⟫ ^ 2 - 1 / 7 := by
    filter_upwards [hcoe l l] with ξ h
    unfold β
    rw [h, ite_eq_left rfl, sq]
  let Z := (Real.sqrt 147 / 2) • β
  have hZ : Z ∈ sphericalHarmonic 6 2 := Submodule.smul_mem _ _ (hB l l)
  refine ⟨Z, hZ, ?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul (Real.sqrt 147 / 2) β, he] with ξ h₁ h₂
    unfold Z
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂]
  · have hn : ‖β‖ ^ 2 = 4 / 147 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ he he]
      exact self_zonal_norm (e l) (e.norm_eq_one l)
    unfold Z
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num), hn]
    norm_num
  · intro i j
    obtain ⟨p, hp, htest, hentry⟩ := self_even_test e i j
    rw [← htest Z hZ, real_inner_comm]
    apply mul_right_cancel₀ (by positivity : Real.sqrt 42 ≠ 0)
    rw [even_zonal_pair e l he hp, hentry]
    unfold l
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, div_mul_cancel₀ _ (by positivity)]
      by_cases hi : i = Fin.last 6
      · subst i
        norm_num
      · have hn : ¬ (Fin.last 6 = i ∧ Fin.last 6 = i) := fun h => hi h.1.symm
        rw [ite_eq_right hn, ite_eq_right hi]
        norm_num
    · have hne : ¬ (Fin.last 6 = i ∧ Fin.last 6 = j) := fun h => hij (h.1.symm.trans h.2)
      have hne' : ¬ (Fin.last 6 = j ∧ Fin.last 6 = i) := fun h => hne h.symm
      rw [ite_eq_right hne, ite_eq_right hne']
      simp [hij]

end HarmonicMap
