module

public import HarmonicMap.SixSphere.SelfMomentElevenMixed
public import HarmonicMap.SixSphere.SelfMomentElevenTrace
import HarmonicMap.Sphere.DirStepSums
import Mathlib.Tactic.Ring

/-!
# Gram identities for the transverse cubic products

III.3E.6, `main.tex` lines 13487–13507. Summing the products
over transverse coordinates removes exactly the axial contribution
computed by the recurrence. Symmetry gives the same inner product
against the trace.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- The trace contraction and the sum over transverse coordinates have the same Gram matrix. -/
theorem self_moment_eleven_gram (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {U : Fin 6 → 𝓛}
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (ho : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0) :
    let D := fun i j : Fin 6 => sphereMul 6 (e i.castSucc) (U j)
    let A := ∑ i, D i i
    let K : ℝ := 1 - 16 / 99 - 27 / 143
    ∀ i j, (∑ r, ⟪D i r, D j r⟫) = (if i = j then K else 0) ∧
      ⟪A, D i j⟫ = if i = j then K else 0 := by
  intro D A K i j
  have h : (∑ r, ⟪D r i, D r j⟫) = if i = j then K else 0 := by
    have hz := self_moment_eleven_axial_inner _ (e.norm_eq_one (Fin.last 6))
      (hU i) (hU j) (self_moment_eleven_mixed e i (hu i))
    have H := congrArg (fun φ : 𝓛 => ⟪φ, U j⟫) (sum_sphereMul_sphereMul_basis e (U i))
    simp only [sum_inner, fun r => sphereMul_symm 6 (e r) (sphereMul 6 (e r) (U i)) (U j)] at H
    rw [Fin.sum_univ_castSucc, hz, ho] at H
    unfold D K
    rw [eq_sub_of_add_eq H]
    split <;> ring
  have hs (k l : Fin 6) : D k l = D l k := self_moment_eleven_symmetric e hu k l
  constructor
  · refine Eq.trans (sum_congr rfl fun r _ => ?_) h
    rw [hs i r, hs j r]
  · unfold A
    rw [sum_inner]
    refine Eq.trans (sum_congr rfl fun r _ => ?_) h
    change ⟪sphereMul 6 (e r.castSucc) (U r), sphereMul 6 (e i.castSucc) (U j)⟫ = _
    rw [inner_sphereMul_comm, self_moment_eleven_symmetric e hu i r]

end HarmonicMap
