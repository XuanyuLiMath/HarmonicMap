module

public import HarmonicMap.SixSphere.SelfMomentWeakPrice
public import HarmonicMap.SixSphere.SelfMomentNineZonal
public import HarmonicMap.SixSphere.SelfMomentNineLinear
public import HarmonicMap.SixSphere.SelfMomentNineScalar
public import HarmonicMap.SixSphere.SelfMomentSevenDirection
import HarmonicMap.SixSphere.SelfMomentPairSplit
import Mathlib.Tactic.Linarith

/-!
# The four weak couplings

III.3E.5, `main.tex` lines 13411–13434. The weak quadratic
is split into the angular-one row H, angular-two row G and
zonal row Z. For the nonzonal bound pair G + H as a single field.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- Weak degree estimate after restriction of the first harmonic to the angular-one row. -/
theorem self_moment_weak_block (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (b v : Fin 6 → ℝ) (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1)
    {β m α y S : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ m) (hm' : m ≤ 0.232)
    (L G H Z W N : Fin 7 → 𝓛)
    (hG : ∀ r : Fin 6, G r.castSucc = 0) (hH : ∀ r : Fin 6, H r.castSucc = 0)
    (hZ : ∀ r : Fin 6, Z r.castSucc = 0) (hN : ∀ r : Fin 6, N r.castSucc = 0)
    (hL : ⇑(L (Fin.last 6)) =ᵐ[μ] fun ξ => α * ⟪(ξ : 𝔼), e (Fin.last 6)⟫)
    (hz : ⇑(Z (Fin.last 6)) =ᵐ[μ] fun ξ =>
      21 / 8 * y * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7))
    (h₂ : (G + H) (Fin.last 6) ∈ sphericalHarmonic 6 2)
    (h₃ : W (Fin.last 6) ∈ sphericalHarmonic 6 3)
    (h₄ : N (Fin.last 6) ∈ sphericalHarmonic 6 4)
    (U : Fin 6 → 𝓛)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (ho : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (hR : ‖(G + H) (Fin.last 6)‖ ^ 2 = ‖G (Fin.last 6)‖ ^ 2 + ‖H (Fin.last 6)‖ ^ 2)
    (hS : 2 * ‖G (Fin.last 6)‖ ^ 2 + 0.038 * y ^ 2 ≤ S) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let r := Fin.last 6
    (-(0.023 * α ^ 2)) ≤ β ^ 2 * (6.72 * ‖H r‖ ^ 2 + S) + 6 * (1 - m) * ‖W r‖ ^ 2 +
      (16.1 + 6 * m) * (β ^ 2 * ‖N r‖ ^ 2) -
        β * (selfMomentPair e 8 0 t d H L + selfMomentPair e (-10) 9 t d (G + H + Z) W +
          selfMomentPair e 12 20 t d N W) := by
  intro t d r
  obtain ⟨ht, -, hd, hd'⟩ := self_moment_seven_direction b v hn
  have hQ (i : Fin 6) : (G + H) i.castSucc = 0 := by rw [Pi.add_apply, hG, hH, zero_add]
  have ha := self_moment_nine_linear e t d hH hL ht
  have hb := self_moment_nine_scalar e (-10) 9 t d (.inl rfl) hQ h₂ h₃
  have hc := self_moment_nine_zonal e t d hZ hz h₃ U hu ho hd
  have he := self_moment_nine_scalar e 12 20 t d (.inr rfl) hN h₄ h₃
  rw [self_moment_pair_add_left e (-10) 9 t d (G + H) Z W,
    ← add_assoc (selfMomentPair e 8 0 t d H L)]
  rw [← sq_abs y] at hS
  refine self_moment_weak_price hβ hm' (sq_nonneg α) (by linarith only [hm]) hR hS
    ((le_abs_self _).trans ha) ((le_abs_self _).trans (hb.trans ?_))
    ((le_abs_self _).trans hc) ((le_abs_self _).trans (he.trans ?_))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd'.le (norm_nonneg _)) (norm_nonneg _)

end HarmonicMap
