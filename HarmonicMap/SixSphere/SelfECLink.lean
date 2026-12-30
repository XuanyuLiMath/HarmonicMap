module

public import HarmonicMap.SixSphere.SelfECIntegrate
public import HarmonicMap.SixSphere.SelfECLoss
public import HarmonicMap.SixSphere.SelfECProfile
public import HarmonicMap.SixSphere.SelfAKEvenComplete
public import HarmonicMap.SixSphere.SelfECRaw
public import HarmonicMap.SixSphere.SelfAKMatched
public import HarmonicMap.SixSphere.SelfAKFrame
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The even shifted cubic on a smooth link

III.5G.1 of `main.tex`. Use the lowering witnesses of (5A.2) in the
actual adjacent pairing of the two reflected link coefficients. This gives
(EC1) with both costs in the form required for (EC3).
-/

open MeasureTheory Metric Matrix Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝓛" => Lp ℝ 2 σ

local notation "𝓑" => (Fin 6 → 𝓛)

/-- Eliminate the even radial cubic from the smooth-link comparison. -/
theorem self_ec_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (b v : 𝔽) (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    let F := fun (z : ℝ) (η : 𝕋) => ι (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (F z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₁₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (F z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
    let h₀ := ε / M₀
    let h := fun z => selfAKTrace (O z)
    let H := fun z => h z - h₀
    let S := fun t => selfAKSym (O t)
    let R := fun t => S t - S₀
    let N := fun t => selfAKSkew (O t)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let C₁ := fun t => selfAKEvenBound (R t) (N t) (H t) p (r t)
    let E₁ := fun t => (1 / 2 : ℝ) • (D₁₁ t - D₁₁ (-t))
    let DR := fun t => selfAKSym (E₁ t)
    let DN := fun t => selfAKSkew (E₁ t)
    let DH := fun t => selfAKTrace (E₁ t)
    let L₁ := fun t : ℝ => 50.2 + 13.5 * (1 - t ^ 2)
    let A₁ := fun t : ℝ => 6.3536 + 1.14 * (1 - t ^ 2)
    let U₁ := fun t => (selfWRBc + 1.14 * (1 - t ^ 2)) * (‖E₁ t‖ ^ 2 / 6)
    let V := fun t => A₁ t * (‖DR t‖ ^ 2 + ‖DN t‖ ^ 2 + DH t ^ 2)
    let q := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (ι (r z • w) + z • a), f i.castSucc⟫ : ℝ)) - w
    let G := fun z w => (1 / 2 : ℝ) • (q z w + (1 : ℝ) • q (-z) w)
    let D₁ := fun z => selfAKDiagonal (S z) (N z) (h z) z
    let t := selfAKRatio
    let K := (54 : ℝ) • S₀
    let P := fun z => S z + N z - (h z / Real.sqrt 6) • (1 : 𝕄)
    let W := fun z => K - (t z / 2) • S z
    let J₁ := fun z => ∫ η : 𝕋, selfAKTheta K η *
      ⟪selfAKLinear (P z) η, selfAKLinear (P z) η⟫ ∂σ
    let a₃ := Real.sqrt 3 * (1 / 2)
    let B₃ := fun z => degreePart 5 3 (G z)
    let R₃ := fun z => selfAKProduct K (P z)
    let d := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (ι (r z • w) + z • a), f i.castSucc⟫ : ℝ))
    let D := fun z w => (1 / 2 : ℝ) • (d z w - (1 : ℝ) • d (-z) w)
    let B := fun z k => harmonicProj 5 2 (fun η : 𝕋 => G z η k)
    let T := fun z k => harmonicProj 5 2 (fun η : 𝕋 => D z η k)
    let D₀ := fun z k => harmonicProj 5 3 (fun η : 𝕋 => G z η k)
    let T₃ := fun z k => harmonicProj 5 3 (fun η : 𝕋 => D z η k)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let M := fun z => (51.8925 * r z - 4.7175 * r z ^ 3) • b +
      ((-298.03125) * r z + 27.09375 * r z ^ 3) • v
    let L := fun z => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (B z k))
    let A := fun z => 0.30 * (∑ k, ‖T z k‖ ^ 2) +
      3.1 * ((∑ k, ‖B z k‖ ^ 2) - 0.5 * ‖L z‖ ^ 2)
    let I := fun z D => selfPairLeft 2 z 0 (J z) (M z) (selfPairDOne b v z) (selfPairD b v z)
      (selfPairP b v z) (B z) D (T z)
    let Γ := fun z => (54 * Real.sqrt 3 / 2 - (Real.sqrt 3 / 4) * selfAKRatio z) / 150
    let γ := fun z => -Real.sqrt 3 / 600 * selfAKRatio z
    let U := fun z => Γ z • S₀ + γ z • (S z - S₀)
    let C := fun z k => harmonicProj 5 3 (fun w : 𝕋 => selfAKLower (U z) w k)
    let E := fun z => 0.494 * p ^ 2 * Real.sqrt g * ‖P z‖ ^ 2 +
      (1.60 * g / (1 - z ^ 2) + 0.80) * A z
    let I₀ := fun z => selfPairRaw 2 z (J z) (M z) (selfPairDOne b v z) (selfPairD b v z)
      (selfPairP b v z) (B z) (D₀ z) (T z) (T₃ z)
    let I₁ := fun z => I z (C z)
    p < 1 → 0 ≤ ε → ε ≤ 0.01865 →
    (∫ t, L₁ t * ‖R t‖ ^ 2 ∂ρ) ≤ (∫ t, A₁ t * ‖DR t‖ ^ 2 ∂ρ) ∧
    (∫ t, L₁ t * ‖N t‖ ^ 2 ∂ρ) ≤ (∫ t, A₁ t * ‖DN t‖ ^ 2 ∂ρ) ∧
    (∫ t, L₁ t * H t ^ 2 ∂ρ) ≤ (∫ t, A₁ t * DH t ^ 2 ∂ρ) ∧
    Integrable (fun t => V t + C₁ t) ρ ∧
    Integrable I₁ ρ ∧ Integrable E ρ ∧ Integrable I₀ ρ ∧
    ∃ X : ℝ → 𝕄,
      let E₃ := fun z => selfAKCubicEnergy (B₃ z) (R₃ z) (X z) (W z) a₃
      let V₃ := fun z => U₁ z + D₁ z + r z * (J₁ z + E₃ z)
      ContinuousOn X (Icc (-1) 1) ∧
      (∀ z ∈ Icc (-1) 1, (X z)ᵀ = X z ∧ (X z).trace = 0 ∧
        ∀ Y : 𝕄, Yᵀ = Y → Y.trace = 0 →
          (∫ η : 𝕋, ⟪B₃ z η - selfAKLower (X z) η, selfAKLower Y η⟫ ∂σ) = 0) ∧
      Integrable V₃ ρ ∧
      (3.95 + 4.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * ‖S₀‖ ^ 2 +
        selfWSTrace u e f α + (∫ t, V t + C₁ t ∂ρ) +
        (-(∫ z, I₁ z ∂ρ) - ∫ z, E z ∂ρ) ≤
          M₀ * (54 * ‖S₀‖ ^ 2) + (∫ z, V₃ z ∂ρ) + ∫ z, I₀ z ∂ρ := by
  intro ι a M₀ m S₀ p F M₁ D₁₁ O ρ ε h₀ h H S R N r C₁ E₁ DR DN DH L₁ A₁ U₁ V q G D₁ t K P W
    J₁ a₃ B₃ R₃ d D B T D₀ T₃ g J M L A I Γ γ U C E I₀ I₁ hp hε hε'
  obtain ⟨gR, gN, gH, iV, X, Y, cX, -, hx, iQ, iE, hE⟩ :=
    self_ak_even_complete hu hA hp hε hε'
  obtain ⟨hs₀, ht₀, -, -, w, hw, -, hk⟩ := self_ak_matched_scale α
  have hK : ‖K‖ ≤ 7.114 * p := by rw [show K = diagonal w from hw]; exact hk
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨cB, cT, dB⟩ := self_ec_profile hu e f 1 2
  obtain ⟨cD, cT₃, dD⟩ := self_ec_profile hu e f 1 3
  obtain ⟨i₀, -, he⟩ := self_ec_raw a ha 2 0 b v cB cD cT cT₃ dB dD
  obtain ⟨cS, cN, ch, -⟩ := self_ak_link_profiles hu e f 1
  simp only [one_smul] at cS cN ch
  have cP : ContinuousOn P (Icc (-1) 1) :=
    (cS.add cN).sub ((ch.div_const _).smul continuousOn_const)
  let Q := fun z => selfAKLowerSquare (X z) (Y z) (W z) a₃ +
    selfAKComplementSquare (B₃ z) (R₃ z) (X z) (Y z) + ‖Y z‖ ^ 2 / 300
  have hq (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) (hpz : 0 < 1 - z ^ 2) :
      -I₁ z - E z ≤ r z * Q z + I z (D₀ z) := by
    have hr : 0 < r z := Real.sqrt_pos.mpr hpz
    have hs : r z ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hpz.le
    have hr' : r z ≤ 1 := by nlinarith only [hs, sq_nonneg z]
    obtain ⟨hx₁, hx₂, hy₁, hy₂, ho, ho'⟩ := hx z hz
    obtain ⟨hs₁, hs₂, hn, -⟩ := self_ak_frame (O z)
    have hb (k : Fin 6) : B z k ∈ sphericalHarmonic 5 2 := harmonicProj_mem 5 2 _
    have ht (k : Fin 6) : T z k ∈ sphericalHarmonic 5 2 := harmonicProj_mem 5 2 _
    have hG : Continuous (fun η : 𝕋 => G z η) := (self_ak_link_family hu e f 1).1 z hz
    change -I₁ z - (0.494 * p ^ 2 * Real.sqrt g * ‖P z‖ ^ 2 +
      (1.60 * g / (1 - z ^ 2) + 0.80) * A z) ≤ _
    rw [← hs]
    exact self_ec_loss b v hr hr' (by linarith only [hs] : z ^ 2 = 1 - r z ^ 2) hb ht
      (G z) hG S₀ (S z) (N z) (X z) (Y z) (h z) p hs₀ ht₀ hs₁ hs₂ hn hx₁ hx₂ ho hK
      (ho' (Y z) hy₁ hy₂)
  obtain ⟨i₁, ie, -, h₁⟩ := self_ec_integrate a ha b v p S₀ (S := S) (Q := Q)
    (B := B) (T := T) (D₀ := D₀) cS cP cB cT cD iQ hq
  refine ⟨gR, gN, gH, iV, i₁, ie, i₀, X, cX, ?_, iE, ?_⟩
  · intro z hz
    obtain ⟨h₁, h₂, -, -, ho, -⟩ := hx z hz
    exact ⟨h₁, h₂, ho⟩
  · have h₂ : (∫ z, I z (D₀ z) ∂ρ) = ∫ z, I₀ z ∂ρ := he
    rw [h₂] at h₁
    refine le_trans (add_le_add_right h₁ _) ?_
    rw [← add_assoc]
    exact add_le_add_left hE _

end HarmonicMap
