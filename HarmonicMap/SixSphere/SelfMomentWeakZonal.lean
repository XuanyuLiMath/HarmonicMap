module

public import HarmonicMap.SixSphere.SelfMomentSevenZonal
public import HarmonicMap.SixSphere.SelfEvenMoment
import HarmonicMap.SixSphere.SelfEvenMeanSplit
import HarmonicMap.SixSphere.SelfEvenMomentSplit
import HarmonicMap.SixSphere.SelfEvenEntryFlip
import HarmonicMap.SixSphere.SelfOddReflection

/-!
# Zonal decomposition in the weak target

III.3E.5, `main.tex` lines 13411–13432. Separate the zonal term
of the reflection-even weak quadratic. Its profile depends only on
the square of the last coordinate, so the remainder is also fixed
by reflection.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- The angular mass, support and reflection symmetry of the weak quadratic remainder. -/
theorem self_moment_weak_zonal {u : 𝔼 → 𝔼} (hu₀ : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (hT : Function.Involutive T)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let J := fun n r => harmonicProj 6 n (fun ξ => ⟪u ξ, f r⟫)
    let E := selfRadialEven T (J 2)
    let V := selfWeakTarget E
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let b₁ := fun r => ⟪b₀, f r⟫
    ∃ G : Fin 7 → 𝓛, (∀ r, G r ∈ sphericalHarmonic 6 2) ∧
      (∀ r : Fin 6, G r.castSucc = 0) ∧ (∀ r, T (G r) = G r) ∧
      selfOddMass G = selfEvenAngularMass e V ∧
      (⇑(V (Fin.last 6) - G (Fin.last 6)) =ᵐ[μ] fun ξ =>
        21 / 8 * b₁ (Fin.last 6) * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7)) := by
  intro J E V b₀ b₁
  have hJ (r) : J 2 r ∈ sphericalHarmonic 6 2 := harmonicProj_mem _ _ _
  obtain ⟨-, he, -, he', -⟩ := self_even_radial e hT h₀ hm hJ
  have hz (r) := self_even_entry_even e hT h₀ hm (he r) (he' r)
  have h := self_even_moment hu₀ e f hT h₀ hm
  obtain ⟨-, -, ha, hb⟩ := self_even_moment_split e (J 0) E
    (fun r => ⟪sphereAverage u, f r⟫) b₁ (fun r => (h r).1) (fun r => (h r).2)
  have hV := (self_even_target_mem 2 E he).2
  have hV' := (self_even_target_support e E hz).2
  obtain ⟨G, hg, -, -, hZ, hzero, hn, -⟩ :=
    self_moment_seven_zonal e V hV hV' hs (selfWeakTarget (J 0)) _ _ ha hb
  refine ⟨G, hg, ?_, ?_, hn, ?_⟩
  · intro r
    have hr := hzero r.castSucc (by simp only [selfWeakMoment, Fin.castSucc_ne_last, ite_false])
    exact (sub_eq_zero.mp hr).symm.trans (by simp only [V, selfWeakTarget,
      Fin.castSucc_ne_last, ite_false])
  · obtain ⟨R, -, hr, hR⟩ := self_odd_reflection e hT h₀ hm
    intro r
    have hv : T (V r) = V r := by
      unfold V selfWeakTarget
      split
      · exact he' r
      · exact map_zero _
    have hf : T (V r - G r) = V r - G r := by
      let g := fun ξ : 𝔼 =>
        21 / 8 * selfWeakMoment b₁ r * (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 7)
      have hp := Submodule.sub_mem _ (hV r) (hg r)
      refine Lp.ext ((hR 2 _ hp g (hZ r)).trans ?_)
      filter_upwards [hZ r] with ξ hξ
      simp only [g, hr, ite_true, neg_one_mul, neg_sq, hξ]
    calc
      T (G r) = T (V r - (V r - G r)) := by rw [sub_sub_cancel]
      _ = G r := by rw [map_sub, hv, hf, sub_sub_cancel]
  · simpa only [selfWeakMoment, ite_true] using hZ (Fin.last 6)

end HarmonicMap
