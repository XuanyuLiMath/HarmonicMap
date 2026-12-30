module

public import HarmonicMap.Defs.SelfFinal
public import HarmonicMap.Defs.SelfOG
public import HarmonicMap.Defs.SelfMHBalance
public import HarmonicMap.Defs.SelfMIParameters
public import HarmonicMap.SixSphere.SelfOFTwentySix
import HarmonicMap.SixSphere.SelfAngularBudget
import HarmonicMap.SixSphere.SelfFinalBranch
import HarmonicMap.SixSphere.SelfFinalCollect
import HarmonicMap.SixSphere.SelfFinalConst
import HarmonicMap.SixSphere.SelfFinalMean
import HarmonicMap.SixSphere.SelfFinalTrace
import HarmonicMap.SixSphere.SelfMNTraceRange
import HarmonicMap.SixSphere.SelfOEWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The necessary inequality for the link

III.7D.4 and III.8.4 of `main.tex`: the comparison on the singular frame gives (8.11) for the
lengths and the inner product of the two strong moments.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "μ" => sphereMeasure 𝔼

/-- The sum of the comparison and the lower bound for the mean terms. -/
private theorem final_join {A D M O F W : ℝ} (h : A - (W + D + O) + F ≤ 0) (hM : M ≤ F - W) :
    A - D + M - O ≤ 0 := by linarith only [h, hM]

/-- The geometric mean of `R` and `L` is at most half their sum. -/
private theorem final_root {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) : 2 * Real.sqrt (R * L) ≤ R + L := by
  have h : Real.sqrt (R * L) ≤ (R + L) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith only [sq_nonneg (R - L)]
  linarith only [h]

/-- (8.11) for the link, in the coordinates of the singular frame. The parameters `X`, `V` and `Y`
are the lengths and the inner product of the two strong moments, and `L = 10 l`. -/
theorem self_final_necessary {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (hs₁ : firstHarmonicMass u ≤ 1)
    (hα : ∀ i, 0 ≤ α i) (hα₂ : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (h₆ : 0.563 ≤ x 5) (hℓ₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) < 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044)
    (hO : selfOGBalance u e f α x) :
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
    let p := 52 * ‖S₀‖ / 6.85
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let b := π₀ b₀
    let v := π₀ (sphereAverage u) + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let β := (⟪b₀, f (Fin.last 6)⟫ : ℝ)
    let y₀ := (⟪sphereAverage u, f (Fin.last 6)⟫ : ℝ)
    let R := (0.15 * β ^ 2 + 6.5 * y₀ ^ 2) / 0.03857
    let l := α (Fin.last 6) ^ 2
    let w := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
    0 ≤ ε → ε < 0.01465 + 0.040 * x (Fin.last 6) →
    ‖S₀‖ ^ 2 = 6 / (7 * M₀ ^ 2) * ((∑ j : Fin 6, (α j.castSucc - ρ₀) ^ 2) / 7) →
    selfMHBounds f b₀ (sphereAverage u) p l →
    selfMIParameters p l R g (Real.sqrt w) →
    selfPNecessary p g R (10 * l) ‖b‖ ‖v‖ ⟪b, v⟫ := by
  intro M₀ ρ₀ S₀ p b₀ π₀ b v g β y₀ R l w ε hε hε' hn hB hI c d c₁ c₂ hc
  obtain ⟨J, B, htr, hbal⟩ := hO
  obtain ⟨hp, hp', hl₀, hl₁, hR, hRL, hg, hg', hm, hm', hm₀, ht, ht', ht₂, -⟩ := hI
  obtain ⟨-, hr, hrg, -, -, -, -, hrR, -, -, hd₀, hχ, -⟩ := hB
  -- the parameters of III.8.1
  let X := ‖b‖
  let V := ‖v‖
  let Y := (⟪b, v⟫ : ℝ)
  let m := Real.sqrt w
  let L := 10 * l
  let A := selfPA p g R L
  let t := A / (1 - m)
  let ℓ := x (Fin.last 6)
  let k := selfNYK 0.885 (selfNYZ t) t
  let W := selfOFWeight t
  let ρ := g / (24 * t)
  let s := (6.85 / 52 : ℝ) ^ 2 * p ^ 2
  let q := min g 0.70
  let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
  let U := min (min (1 + 0.60 * g)
    (488.28125 * ‖j‖ ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R) ^ 2))
    (1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l)) + 0.494 * p ^ 2 * Real.sqrt g
  let K₀ := selfHRK x (firstHarmonicMass u)
  let H := ‖selfMOCubic (selfHRSource x (firstHarmonicMass u))‖
  let κ := min 0.130 (0.039 + 0.017 * p + 0.153 * p ^ 2)
  let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (1 - 1.63 * l - R))
  let C := 28 * g + 1 + 3.60 * p ^ 2 + 2.4 * (R + L)
  have hY : |Y| ≤ X * V := abs_real_inner_le_norm b v
  have hL₀ : 0 ≤ L := mul_nonneg (by norm_num) hl₀
  have hL₁ : L ≤ 1 := by unfold L; linarith only [hl₁]
  have hp₁ : p ≤ 1 := hp'.le
  have hp₂ : p ^ 2 ≤ 1 := by nlinarith only [hp, hp₁]
  have hrR' : R ≤ 0.954 - 0.228 * p ^ 2 - 0.241 * L := (le_add_of_nonneg_left hr).trans hrR
  have hR₁ : R ≤ 0.954 := by linarith only [hrR', hL₀, sq_nonneg p]
  -- the scale `t`
  have hA₀ : g + 0.05 + 0.19 * p ^ 2 ≤ A := by
    unfold A selfPA; linarith only [hR, hL₀]
  have hA₁ : 0 < A := by linarith only [hA₀, hg, sq_nonneg p]
  have ht₀ : selfPS p g R L ≤ t := ht
  have ht₁ : t ≤ (1 + 0.43 * min p 0.75) * A := ht'
  have hAs : A ≤ selfPS p g R L :=
    le_mul_of_one_le_left hA₁.le (by linarith only [hp, sq_nonneg p])
  have hAt : A ≤ t := hAs.trans ht₀
  have ht₃ : 0.05 ≤ t := by linarith only [hA₀, hAt, hg, sq_nonneg p]
  have ht₄ : 0 < t := by linarith only [ht₃]
  have hc₀ : 0 ≤ 1 + 0.28 * p + 0.04 * p ^ 2 := by positivity
  have hle {z : ℝ} (hz : z ≤ A) : (1 + 0.28 * p + 0.04 * p ^ 2) * z ≤ t :=
    (mul_le_mul_of_nonneg_left hz hc₀).trans ht₀
  -- the directional costs
  obtain ⟨hρ, hρ'⟩ := self_final_ratio hp hp₁ hg ht₄
    (hle (by linarith only [hA₀, sq_nonneg p]))
  obtain ⟨-, hW₀, hW₁, -, hk₁, hk₂, hk₃⟩ := self_oe_weight ht₃ ht₂.le
  change 0 ≤ W at hW₀
  change W ≤ 0.025 at hW₁
  have hk₄ : k ≤ 0.704 := hk₃.trans (div_le_self (by norm_num) (by
    linarith only [ht₄, sq_nonneg t]))
  obtain ⟨hU, hU'⟩ := self_final_u hp hp₁ hg hg'.le hL₁
    (min_le_right (min (1 + 0.60 * g)
      (488.28125 * ‖j‖ ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R) ^ 2)) _)
  change U ≤ _ at hU
  change U ≤ _ at hU'
  have hμ := self_final_mu hp hp₁ hg hL₁ hU hk₂ hk₁ (by linarith only [hA₀, hAt, sq_nonneg p] :
    0.05 + g ≤ t) hW₁ (min_le_left g 0.70) (min_le_right g 0.70)
  have hV₀ := self_final_v hp hp₁ hρ hρ' hW₁
  have hPl := self_final_plus hp hp₁ hk₂ hk₄ hρ hρ' hW₁
  have hMi := self_final_minus hp hp₁ hk₂ hk₄ hρ' hW₀ hW₁
  have hXX := self_final_x (g := min g 1) hp hp₁ (le_min hg zero_le_one) (min_le_right _ _)
    (hle (by linarith only [hA₀, min_le_left g 1])) hk₂ hk₄ hk₃ hρ hρ' hW₀ hW₁
  obtain ⟨hE, hFF, hEF⟩ := self_final_square hp
  have hχ' : χ ≤ 0.954 - 0.228 * p ^ 2 - 0.057 * L := by
    have h₀ : 1 - 0.163 * L - R = 1 - 1.63 * l - R := by unfold L; ring
    refine self_final_chi hR hL₀ (h₀ ▸ hd₀) hrR ?_
    rw [h₀]
    exact hχ
  obtain ⟨hh, hh'⟩ := self_angular_mean hε hl hε'
  -- the mean terms
  have hl' : l = firstHarmonicMass u * ℓ := hα₂ _
  have hlℓ : l ≤ ℓ := by rw [hl']; exact mul_le_of_le_one_left hℓ₀ hs₁
  obtain ⟨θ, hθ, hθ', hP⟩ := self_mv_strong f (sphereAverage u) b₀ ℓ w hℓ₀ hv hm₀.le
  have h26 := (self_of_twenty_six hu hF hs hα hα₂ h₆ hl.le hv hv' hw ‖S₀‖ p rfl hp hp₁ hn W c hW₀
    hW₁ hc.1).2 A hA₁
  have h26' : A / (1 - m) * (K₀ + W * H ^ 2) ≤ A * (c + l * κ) := by
    rw [hl']; exact h26
  have hM := self_final_mean b v (M := ‖sphereAverage u‖) hl₀ hlℓ hm₀.le hRL hp hp₁ hc.2.2 hP h26'
  have hS₂ : ‖S₀‖ ^ 2 = s := self_of_scale S₀
  rw [hS₂] at hM
  -- the coefficients
  have hκ : κ ≤ 10 * d := by
    rcases hc.2.1 with ⟨h₁, h₂⟩ | ⟨-, h₂⟩
    · rcases le_total p 0.717 with h₃ | h₃
      · refine (min_le_right _ _).trans ?_
        rw [h₂]
        nlinarith only [hp, h₃]
      · refine (min_le_left _ _).trans ?_
        rw [h₂]
        linarith only [h₃]
    · refine (min_le_left _ _).trans ?_
      rw [h₂]
      norm_num
  have hc₂ : 0 ≤ c₂ := by
    rcases hc.2.2 with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> norm_num
  have hK := self_final_k (c := c) (c₁ := c₁) hp hp₁ hg hg'.le hR hR₁ hL₀ hL₁
    (show 0.202 * p ≤ 0.83 * m by nlinarith only [hm, hp, hp₁]) hAt ht₁ hU
    (show L / 10 ≤ ℓ by unfold L; linarith only [hlℓ]) (final_root hR hL₀) hμ
    (le_min hg (by norm_num)) hκ hc₂
  have hI' := self_final_i (q := q) (f := selfFEValue (0.012 + 0.22 * g + 0.04 * p ^ 2 +
    0.012 * (R + L))) hg hp₂ hR hR₁ hL₀ hχ' hXX hE
  have hJ' := self_final_j hg hR hR₁ hL₀ hW₁ hV₀ hFF
  have hD := self_final_dminus (F := selfOBPlus p k ρ) hp hg hR hR₁ hL₀ hh hθ hMi hEF
  have hD' := self_final_dplus (G := selfOBMinus p k ρ) hp hg hR hL₀ hh'.le hθ' hW₁ hPl hEF
  -- the inverse costs
  obtain ⟨hZ, hZ'⟩ := self_mn_trace_range hp hp₁ hg hg'.le hR hL₀ hL₁ hrR'
  have htr' : selfOFTrace p g (m ^ 2) X V Y (selfPZ p g R L) t U J B := by
    rw [show m ^ 2 = w from Real.sq_sqrt hv]; exact htr
  have hcost := self_final_cost hp hp₁ (norm_nonneg b) (norm_nonneg v) hY rfl hR hL₀ hZ hZ' hm ht₀
    ht₁ ht₂.le hU' htr'
  -- the comparison
  have hbal' : selfOGFixed p g (ε / M₀) U C X V Y -
      (W * t * H ^ 2 + selfOFDebit p g t U X V Y + selfOFT p g (selfPZ p g R L) t J B) +
      selfFLValue b v ‖S₀‖ β y₀ ‖sphereAverage u‖ l ℓ w K₀
        (selfREPenalty ℓ w ((12.48 - max (40 * m - 6.72) 0) * (1 - m)) 13.25
          (selfStrongMoment fun i => ⟪sphereAverage u, f i⟫)
          (selfStrongMoment fun i => ⟪b₀, f i⟫)) ≤ 0 := by
    rw [show C = 28 * g + 1 + 3.60 * p ^ 2 + 30 * (0.08 * (R + 10 * l)) by unfold C L; ring]
    exact hbal
  have hη : 0 ≤ W * s * (26.6 * 39.3) := by positivity
  have h₁ := self_final_collect hY hη hK hI' hJ' hD hD' hcost
  have h₂ := self_final_expand p g R L X V Y (ε / M₀) U s W
    (max ((0.2062 + 0.0594 * k) * U - 1.114 * k * t) 0) (max (6.5 * k - 3) 0) (selfOBX p k ρ)
    (selfOBV p ρ) (selfOBPlus p k ρ) (selfOBMinus p k ρ)
    (selfFEValue (0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.012 * (R + L))) χ q A C (0.54 * p + 0.025)
    (0.16 * p + 0.13) (1.2 + 2 * p ^ 2) (Real.sqrt (R * L)) m t ℓ θ c κ c₁ c₂
  refine h₁.trans ((sub_le_sub_right h₂.ge _).trans ?_)
  rw [show L / 10 = l by unfold L; ring]
  exact final_join hbal' hM

end HarmonicMap
