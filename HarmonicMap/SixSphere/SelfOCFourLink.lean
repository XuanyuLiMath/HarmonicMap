module

public import HarmonicMap.SixSphere.SelfOCFourSplit
public import HarmonicMap.SixSphere.SelfOCThreeLink
public import HarmonicMap.SixSphere.SelfOSLink
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The angular comparison in matrix coordinates

III.5E.1 and III.5F.1 of `main.tex`. Allocate (OC4) to the two matrix
components of (5F.1), the additional trace terms of (OH),
and the common charge on the entire first mode.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem oc_four_compare {g s t Q M R : ℝ} (hg : 0 ≤ g) (hs : 0 < s)
    (a b c d f k : ℝ)
    (hR : R = Q + 0.60 * M + (2.68 + 1.175 * t ^ 2 / s) * f ^ 2 + 0.60 / s * k ^ 2) :
    g * Q + (a * k ^ 2 + 0.60 * g * (k ^ 2 / s) +
      (b - 1 + 2.68 * g) * f ^ 2 - 24.5 * c ^ 2 - 2.26 * d ^ 2 * t ^ 2) +
      0.60 * g * M ≤ g * R + (a * k ^ 2 + (b - 1) * f ^ 2 - 24.5 * c ^ 2 -
        2.26 * d ^ 2 * t ^ 2) := by
  rw [hR]
  simp only [div_eq_mul_inv]
  linarith only [show 0 ≤ g * t ^ 2 * s⁻¹ * f ^ 2 by positivity]

private theorem oc_four_collect {ν : Measure ℝ} {M Q P R W : ℝ → ℝ} {I U T g : ℝ}
    (im : Integrable M ν) (iq : Integrable Q ν) (ip : Integrable P ν)
    (ir : Integrable R ν) (iw : Integrable W ν)
    (hi : |I| + g * (∫ t, R t ∂ν) ≤ g * (T - 5.12 * (∫ t, M t ∂ν)) + U)
    (he : ∀ᵐ t ∂ν, g * Q t + P t + 0.60 * g * M t ≤ g * R t + W t) :
    |I| + g * (∫ t, Q t ∂ν) + (∫ t, P t ∂ν) ≤
      g * (T - 5.72 * (∫ t, M t ∂ν)) + U + (∫ t, W t ∂ν) := by
  have ix : Integrable (fun t => g * Q t + P t) ν := (iq.const_mul g).add ip
  have h : (∫ t, g * Q t + P t + 0.60 * g * M t ∂ν) ≤ ∫ t, g * R t + W t ∂ν :=
    integral_mono_ae (ix.add (im.const_mul _)) ((ir.const_mul g).add iw) he
  rw [integral_add ix (im.const_mul _), integral_add (iq.const_mul _) ip,
    integral_add (ir.const_mul _) iw, integral_const_mul, integral_const_mul,
    integral_const_mul] at h
  linarith only [hi, h]

/-- The odd one-to-two interaction pays the matrix and trace increments in (5F.1). -/
theorem self_oc_four_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b v : 𝔽) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
    let G := fun t w => (1 / 2 : ℝ) • (d t w - (-1 : ℝ) • d (-t) w)
    let B := fun z k => harmonicProj 5 1 (fun η : 𝕋 => F z η k)
    let D := fun z k => harmonicProj 5 2 (fun η : 𝕋 => F z η k)
    let X := fun z k => harmonicProj 5 1 (fun η : 𝕋 => G z η k)
    let Y := fun z k => harmonicProj 5 2 (fun η : 𝕋 => G z η k)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let M := fun t => (51.8925 * r t - 4.7175 * r t ^ 3) • b +
      ((-298.03125) * r t + 27.09375 * r t ^ 3) • v
    let I := fun t => selfPairRaw 1 t (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (B t) (D t) (X t) (Y t)
    let A := fun t => (selfModeU 2)⁻¹ • (∑ k, degreeStep 5 3 k (D t k))
    let U := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (D t k))
    let W := fun t => selfOCZ (r t) * ‖A t‖ ^ 2 +
      (selfOCZ (r t) + 6.12 + 12.67 * s t) *
        ((∑ k, ‖D t k‖ ^ 2) - ‖A t‖ ^ 2 - ‖U t‖ ^ 2) + selfOCY (r t) * ‖U t‖ ^ 2
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z t η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let E := fun t => (1 / 2 : ℝ) • (D₀ t + D₀ (-t))
    let H := fun t => selfAKTrace (O t)
    let c := 7 * (∫ t, t * H t ∂ν)
    let R₀ := fun t => H t - c * t
    let K := fun t => selfAKTrace (E t) - s t * dslope H 0 t
    let P := fun t => (6.3536 + 1.14 * s t) * K t ^ 2 + 0.60 * g * (K t ^ 2 / s t) +
      (selfOHW (r t) - 1 + 2.68 * g) * H t ^ 2 - 24.5 * R₀ t ^ 2 - 2.26 * c ^ 2 * t ^ 2
    let P₀ := fun t => (6.3536 + 1.14 * s t) * K t ^ 2 +
      (selfOHW (r t) - 1) * H t ^ 2 - 24.5 * R₀ t ^ 2 - 2.26 * c ^ 2 * t ^ 2
    let S := fun t => selfAKSym (O t)
    let N := fun t => selfAKSkew (O t)
    let U₁ := fun t => selfAKSym (E t)
    let V := fun t => selfAKSkew (E t)
    let Q := fun t => (0.83 + 1.375 * t ^ 2 / s t) * (‖S t‖ ^ 2 + ‖N t‖ ^ 2) +
      0.60 / s t * (‖U₁ t - (s t / t) • S t‖ ^ 2 + ‖V t - (s t / t) • N t‖ ^ 2)
    let M₁ := fun t => ‖O t‖ ^ 2 / 6
    let T₁ := fun t => (‖E t‖ ^ 2 / 6 + 5 * M₁ t) / s t
    Integrable I ν ∧ Integrable W ν ∧ Integrable M₁ ν ∧ Integrable T₁ ν ∧
      Integrable Q ν ∧ Integrable P ν ∧ Integrable P₀ ν ∧
      |∫ t, I t ∂ν| + g * (∫ t, Q t ∂ν) + (∫ t, P t ∂ν) ≤
        g * ((∫ t, T₁ t ∂ν) - 5.72 * (∫ t, M₁ t ∂ν)) + (∫ t, W t ∂ν) + (∫ t, P₀ t ∂ν) := by
  intro ι a r Z q d F G B D X Y ν s g J M I A U W A₀ D₀ O E H c R₀ K P P₀ S N U₁ V Q M₁ T₁
  let L := fun t => (selfModeV 1)⁻¹ • (∑ k, degreeStep 5 0 k (B t k))
  let h := fun t => ‖L t‖ ^ 2
  let m₁ := fun t => ∑ k, ‖B t k‖ ^ 2
  let k₁ := fun t => X t - (1 / t) • B t + t • B t
  let T := fun t => ((∑ k, ‖X t k‖ ^ 2) + 5 * m₁ t) / s t
  let R := fun t => (1.43 + 1.375 * t ^ 2 / s t) * (m₁ t - h t) +
    (3.28 + 1.175 * t ^ 2 / s t) * h t + 0.60 / s t * (∑ k, ‖k₁ t k‖ ^ 2)
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hg : 0 ≤ g := by unfold g; positivity
  obtain ⟨B', hB, hb, -⟩ := self_angular_frame e
  have hm := self_ak_link_matrix hu B' a hb ha (fun i => f i.castSucc)
  rw [show ⇑B' = ι from funext hB] at hm
  obtain ⟨ca, cd, da⟩ := hm
  obtain ⟨co, ce, h₀, dO⟩ := self_wd_meridian ca cd da
  have ho (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : O (-t) = -O t := by
    unfold O
    rw [neg_neg, ← smul_neg, neg_sub]
  have iQ : Integrable Q ν := (self_os_integral a ha co ce h₀ dO 0 hg).1
  obtain ⟨eH, -, -, -, iP, -⟩ := self_oc_five_prices a ha co ce ho dO hg
  have iP₀ : Integrable P₀ ν := by
    have h' := (self_oc_five_prices a ha co ce ho dO (le_refl 0)).2.2.2.2.1
    simp only [mul_zero, zero_mul, add_zero] at h'
    exact h'
  obtain ⟨iI, iW, im, it, ir, hi⟩ := self_oc_three_link hu e f b v
  have em : ∀ᵐ t ∂ν, m₁ t = M₁ t ∧ T t = T₁ t ∧
      g * Q t + P t + 0.60 * g * m₁ t ≤ g * R t + P₀ t := by
    filter_upwards [self_pair_ae a ha, (self_angular_poles a ha).1] with t ht hs
    have hmem : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨hB', hX⟩ := self_oc_five_linear hu e f t hmem
    obtain ⟨en, ex, eq⟩ := self_oc_four_split (O t) (E t) hB' hX ht
    change m₁ t = M₁ t at en
    change (∑ k, ‖X t k‖ ^ 2) = ‖E t‖ ^ 2 / 6 at ex
    refine ⟨en, ?_, ?_⟩
    · unfold T T₁
      rw [ex, en]
    · have ek : K t = selfAKTrace (E t) - s t / t * H t := by
        have hz : H 0 = 0 := eH
        unfold K
        rw [dslope_of_ne H ht, slope_def_module, hz, sub_zero, sub_zero, smul_eq_mul,
          ← mul_assoc, ← div_eq_mul_inv]
      refine oc_four_compare hg hs (6.3536 + 1.14 * s t) (selfOHW (r t)) (R₀ t) c
        (H t) (K t) ?_
      rw [ek]
      exact eq
  have en : m₁ =ᵐ[ν] M₁ := em.mono fun _ h' => h'.1
  have et : T =ᵐ[ν] T₁ := em.mono fun _ h' => h'.2.1
  refine ⟨iI, iW, im.congr en, it.congr et, iQ, iP, iP₀, ?_⟩
  rw [← integral_congr_ae en, ← integral_congr_ae et]
  exact oc_four_collect im iQ iP ir iP₀ hi (em.mono fun _ h' => h'.2.2)

end HarmonicMap
