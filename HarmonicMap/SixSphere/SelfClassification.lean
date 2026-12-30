module

public import HarmonicMap.SixSphere.SelfOGAlternative
public import HarmonicMap.Defs.SelfFinal
import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.SixSphere.SelfFinalExclusion
import HarmonicMap.SixSphere.SelfFinalLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-links of the six-sphere

The end of III.8 of `main.tex`: the second alternative contradicts the positivity of the final
quadratic form, so a nonconstant smooth stable link `S⁶ → S⁶` is the restriction of an orthogonal
map. This is `pr:self`.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "μ" => sphereMeasure 𝔼

/-- (8.2) from (G19): `B₁ ≤ 0`. The numbers `β`, `y₀` are the weak components of the two moments,
`w` is the variance of the strong axes, and `N` is the sum of the discarded masses. -/
private theorem self_final_budget {s w ℓ l p X V Y β y₀ N : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 0.10) (hl : l = s * ℓ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 0 ≤ w)
    (hm : (0.28064 - 0.0365 * p) * p ≤ Real.sqrt w) (hN : 0 ≤ N)
    (hM : 0 ≤ V ^ 2 - 0.4 * Y + X ^ 2 / 25)
    (h : 0.545 * s * w + 0.024 * (s * ℓ) + 6.45 * (V ^ 2 - 0.4 * Y + X ^ 2 / 25 + y₀ ^ 2) +
      (0.09375 + 0.406875 * ℓ) * (X ^ 2 + β ^ 2) + 0.80 * N < 0.03394 * s) :
    selfPB p ((0.15 * β ^ 2 + 6.5 * y₀ ^ 2) / 0.03857) (10 * l) X V Y ≤ 0 := by
  have hn : ((0.28064 - 0.0365 * p) * p) ^ 2 ≤ w := by
    have h₀ : 0 ≤ (0.28064 - 0.0365 * p) * p := mul_nonneg (by linarith only [hp']) hp
    exact (pow_le_pow_left₀ h₀ hm 2).trans_eq (Real.sq_sqrt hw)
  have hl₀ : 0 ≤ l := by rw [hl]; positivity
  have hlℓ : l ≤ ℓ := by rw [hl]; exact mul_le_of_le_one_left hℓ hs'
  have hA : 0 ≤ 6.45 * (V ^ 2 - 0.4 * Y + X ^ 2 / 25 + y₀ ^ 2) +
      (0.09375 + 0.406875 * ℓ) * (X ^ 2 + β ^ 2) := by positivity
  have hT : 0.545 * w + 0.024 * ℓ + (6.45 * (V ^ 2 - 0.4 * Y + X ^ 2 / 25 + y₀ ^ 2) +
      (0.09375 + 0.406875 * ℓ) * (X ^ 2 + β ^ 2)) ≤ 0.03394 := by
    refine le_of_mul_le_mul_left ?_ hs
    linarith only [h, hN, mul_le_mul_of_nonneg_right hs' hA]
  have hR : (0.15 * β ^ 2 + 6.5 * y₀ ^ 2) / 0.03857 = 3.8891 * β ^ 2 + 168.525 * y₀ ^ 2 -
      ((3.8891 - 0.15 / 0.03857) * β ^ 2 + (168.525 - 6.5 / 0.03857) * y₀ ^ 2) := by ring
  have hR' : (0.15 * β ^ 2 + 6.5 * y₀ ^ 2) / 0.03857 ≤ 3.8891 * β ^ 2 + 168.525 * y₀ ^ 2 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith only [sq_nonneg β, sq_nonneg y₀]
  have h₁ := mul_le_mul_of_nonneg_left hR' (show 0 ≤ 0.0241 + 0.0104 * (10 * l) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hlℓ (sq_nonneg X)
  have h₃ := mul_le_mul_of_nonneg_right hlℓ (sq_nonneg β)
  have h₄ := mul_le_mul_of_nonneg_right (hlℓ.trans hℓ') (sq_nonneg y₀)
  have h₅ := mul_nonneg hl₀ (sq_nonneg X)
  have h₆ := mul_nonneg hl₀ (sq_nonneg β)
  unfold selfPB
  linarith only [hT, hn, h₁, h₂, h₃, h₄, h₅, h₆, hlℓ, sq_nonneg β, sq_nonneg y₀, sq_nonneg X]

/-- **`pr:self`, matrix form.** A nonconstant smooth stable link `S⁶ → S⁶` is the restriction of an
orthogonal map. -/
theorem isometry_of_stable_self {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : 𝔼) 1, ∃ η ∈ sphere (0 : 𝔼) 1, u ξ ≠ u η) :
    ∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : 𝔼) 1, u ξ = toEuclideanLin A ξ := by
  rcases isometry_or_og_self hu hnc with h |
    ⟨e, f, α, x, hF, -, hα₀, -, -, hsq, hO, hb, hI, hg, hD⟩
  · exact h
  exfalso
  obtain ⟨hx, -, -, -, -, -, -, -, -, -, -, hs, -, -, -, hl, -, h₆, hv, hv', hz, -, -,
    hε, hn, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, hε₀⟩, -, hn₁, hn₂, -, -, -, -, hG⟩ := hD
  have hu' := hu.toIsSmoothLink
  have hs₀ : 0 < firstHarmonicMass u := lt_trans (by norm_num : (0 : ℝ) < 0.938) hs
  obtain ⟨hfull, -, -, h₁, hNN⟩ := degreeMass_sums hu'
  have hs₁ : firstHarmonicMass u ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hNN j)
  have hnec := self_final_necessary hu' hF hs₀ hs₁ hα₀ hsq h₆.le (hx _) hl hv hv' hz.le hO
    hε₀ hε hn hb hI
  refine self_final_exclusion ?_ hnec
  obtain ⟨hp, hp', hl₀, hl₁, hR, -, -, hg', hm, -⟩ := hI
  obtain ⟨-, -, hrg, -, -, -, -, hrR, -⟩ := hb
  refine ⟨hp, hp'.le, norm_nonneg _, norm_nonneg _, abs_real_inner_le_norm _ _, rfl, hg'.le, hR,
    mul_nonneg (by norm_num) hl₀, by linarith only [hl₁], by linarith only [hrg, hrR], ?_⟩
  -- the two moments in the frame
  let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
  have hP (ξ : 𝔼) : ‖ξ‖ ^ 2 = ‖P ξ‖ ^ 2 + ⟪ξ, f (Fin.last 6)⟫ ^ 2 := by
    obtain ⟨_, Q, _, _, hQ, _, _, _, hq⟩ := self_angular_coordinates f
    have he : Q ξ = P ξ := PiLp.ext (hQ ξ)
    exact he ▸ hq ξ
  let b := P ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
  let z := P (sphereAverage u)
  have hZ : ‖z‖ ^ 2 = ‖z + (0.2 : ℝ) • b‖ ^ 2 - 0.4 * ⟪b, z + (0.2 : ℝ) • b⟫ + ‖b‖ ^ 2 / 25 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm b z]
    ring
  have hW₄ : 0 ≤ ∑' i : ℕ, degreeMass u (2 * i + 4) := tsum_nonneg fun i => hNN (2 * i + 4)
  refine self_final_budget hs₀ hs₁ (hx _) hl.le (hsq _) hp hp'.le hv hm
    (add_nonneg (add_nonneg hn₁ hn₂) hW₄)
    (hZ ▸ sq_nonneg ‖z‖) ?_
  change 0.545 * _ * _ + 0.024 * _ + 6.45 * (‖z + (0.2 : ℝ) • b‖ ^ 2 -
    0.4 * ⟪b, z + (0.2 : ℝ) • b⟫ + ‖b‖ ^ 2 / 25 + _) + _ * (‖b‖ ^ 2 + _) + _ < _
  rw [← hZ, ← hP (sphereAverage u), ← hP ((14 : ℝ) • _)]
  exact hG

end HarmonicMap
