module

public import HarmonicMap.Defs.SelfEvenForm
public import HarmonicMap.SixSphere.SelfEvenEntryFlip
public import HarmonicMap.SixSphere.SelfEvenMiddle
import HarmonicMap.Analysis.L2Parseval
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The quadratic base form splits under reflection

III.3C.3, `main.tex` lines 12528–12538. The two reflection eigenspaces
are orthogonal and their matrices have disjoint supports. This splits
the full mass, the off-diagonal mass and each weighted row sum.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_base_entry_inner (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i j : Fin 7) :
    ∃ p : 𝓛, ∀ φ : 𝓛, selfEvenEntry e φ i j = ⟪p, φ⟫ := by
  let g := fun ξ : 𝕊 => (⟪(ξ : 𝔼), e i⟫ : ℝ) * ⟪(ξ : 𝔼), e j⟫
  have cg : Continuous g := by unfold g; fun_prop
  have hg := memLp_of_continuous_sphere cg
  refine ⟨Real.sqrt (63 / 2) • hg.toLp g, fun φ => ?_⟩
  rw [real_inner_smul_left]
  exact congrArg (Real.sqrt (63 / 2) * ·)
    (inner_eq_integral_of_aeeq _ φ hg.coeFn_toLp Filter.EventuallyEq.rfl).symm

/-- The entry functional is additive for arbitrary square-integrable rows. -/
theorem self_even_entry_add_lp (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (φ ψ : 𝓛) (i j : Fin 7) :
    selfEvenEntry e (φ + ψ) i j = selfEvenEntry e φ i j + selfEvenEntry e ψ i j := by
  obtain ⟨p, hp⟩ := even_base_entry_inner e i j
  rw [hp, hp, hp, inner_add_right]

/-- Scaling a square-integrable row scales every entry. -/
theorem self_even_entry_smul (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (t : ℝ) (φ : 𝓛) (i j : Fin 7) :
    selfEvenEntry e (t • φ) i j = t * selfEvenEntry e φ i j := by
  obtain ⟨p, hp⟩ := even_base_entry_inner e i j
  rw [hp, hp, real_inner_smul_right]

/-- The base contribution of (3C.1) splits into the even and odd reflection parts. -/
theorem self_even_base_flip (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (x : Fin 7 → ℝ) {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2)
    (he : T φ = φ) (ho : T ψ = -ψ) :
    selfEvenBase e x (φ + ψ) = selfEvenBase e x φ + selfEvenBase e x ψ := by
  have hcross : ⟪φ, ψ⟫ = (0 : ℝ) := by
    have h := T.inner_map_map φ ψ
    rw [he, ho, inner_neg_right] at h
    linarith only [h]
  have hs (i j) : selfEvenEntry e (φ + ψ) i j ^ 2 =
      selfEvenEntry e φ i j ^ 2 + selfEvenEntry e ψ i j ^ 2 := by
    rw [self_even_entry_add e hφ hψ]
    by_cases hij : i = Fin.last 6 ↔ j = Fin.last 6
    · rw [self_even_entry_odd e hT h₀ hm hψ ho i j hij]
      simp
    · rw [self_even_entry_even e hT h₀ hm hφ he i j hij]
      simp
  simp only [selfEvenBase, norm_add_sq_real, hcross, hs, sum_add_distrib, mul_add]
  ring

end HarmonicMap
