module

public import HarmonicMap.SixSphere.SelfWZSources
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp

/-!
# The integrable sources and mean remainders

III.4G.4 of `main.tex`. All five terms of the first-mode identity are continuous
on the closed interval of heights.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Integrability needed to recover both shifted sources and both mean remainders. -/
theorem self_wz_integrable (n : 𝔼) (hn : ‖n‖ = 1) (b v : 𝔽) (β Y α : ℝ)
    {y₀ : ℝ → ℝ} {V E O : ℝ → 𝓗} (hy : ContinuousOn y₀ (Icc (-1) 1))
    (hv : ContinuousOn V (Icc (-1) 1)) (he : ContinuousOn E (Icc (-1) 1))
    (ho : ContinuousOn O (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let Λ := 5 - 2.25 * 0.68 / (1 + 0.10 / 4)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let d := fun z : ℝ => 37.5 * h + (18.5 / 7 - 38.5 * z ^ 2) * K - (3.5 + 7 * Λ) * α * z
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let X := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let W := fun z : ℝ => X v + (2.625 * z ^ 2 - 0.575) • X b
    let T := fun z => y₀ z * ⟪V z, X (J z)⟫ +
      (62.5 * (α * z - w z) * ⟪V z, X j⟫ + 2 * r z * d z * ⟪X j, V z⟫)
    let e₀ := fun z => (y₀ z - y₀ (-z)) / 2 - α * z
    let η₀ := fun z => (y₀ z + y₀ (-z)) / 2 - selfWRSixF β Y (z ^ 2)
    let I := fun z => e₀ z * ⟪E z, X (J z)⟫ + η₀ z * ⟪O z, X (J z)⟫
    let L := fun z => 2 * (α * z) * r z * (selfAWU 6 (z ^ 2) - selfAWU 0 (z ^ 2)) * ⟪E z, W z⟫ +
      2 * r z * (selfAWC 0 β Y (z ^ 2) - selfAWC 6 β Y (z ^ 2)) * ⟪O z, W z⟫
    let B := fun (p : ℝ → 𝓗) z => (⟪p z, X b⟫ : ℝ)
    let U := fun (p : ℝ → 𝓗) z => (⟪p z, X v⟫ : ℝ)
    let P := fun p z => U p z + (2.625 * z ^ 2 - 0.575) * B p z
    let Q := fun p z => 0.74 * B p z - 4.25 * U p z
    let H := fun p z => selfWJCoeffB (r z) * B p z + selfWJCoeffV (r z) * U p z
    let A := fun z => α * z * (H E z +
      2 * r z * (selfAWU 6 (z ^ 2) - selfAWU 0 (z ^ 2)) * P E z +
      (62.5 - (7 + 14 * Λ) * r z) * Q E z)
    let D := fun z => H O z * selfWRSixF β Y (z ^ 2) +
      2 * r z * (selfAWC 0 β Y (z ^ 2) - selfAWC 6 β Y (z ^ 2)) * P O z +
      selfWHSixL (r z) h K * Q O z
    Integrable T ν ∧ Integrable L ν ∧ Integrable I ν ∧ Integrable A ν ∧ Integrable D ν := by
  intro ν r h K Λ w d j J X W T e₀ η₀ I L B U P Q H A D
  have cy : ContinuousOn (fun z => y₀ (-z)) (Icc (-1) 1) :=
    hy.comp continuous_neg.continuousOn fun _ hz => ⟨neg_le_neg hz.2, neg_le.mp hz.1⟩
  have ce : ContinuousOn e₀ (Icc (-1) 1) :=
    ((hy.sub cy).div_const 2).sub (continuousOn_const.mul (continuousOn_id' _))
  have cf : ContinuousOn η₀ (Icc (-1) 1) :=
    ((hy.add cy).div_const 2).sub
      (show ContinuousOn (fun z => selfWRSixF β Y (z ^ 2)) (Icc (-1) 1) by
        unfold selfWRSixF
        fun_prop)
  have cr : Continuous r := by unfold r; fun_prop
  have cw : Continuous W := by unfold W; fun_prop
  have cj : Continuous (fun z => X (J z)) := by
    have eq : (fun z => X (J z)) =
        fun z => selfWJCoeffB (r z) • X b + selfWJCoeffV (r z) • X v := by
      funext z
      exact self_wg_linear_add b v _ _
    rw [eq]
    unfold selfWJCoeffB selfWJCoeffV selfWJD
    fun_prop
  have ck : ContinuousOn (fun z => (⟪V z, X (J z)⟫ : ℝ)) (Icc (-1) 1) :=
    hv.inner cj.continuousOn
  refine ⟨self_pair_integrable n hn ?_, self_pair_integrable n hn ?_,
    self_pair_integrable n hn ?_, self_pair_integrable n hn ?_, self_pair_integrable n hn ?_⟩
  · unfold T
    refine (hy.mul ck).add ?_
    unfold w d
    fun_prop
  · unfold L selfAWU selfWRU selfAWC selfWRSixA
    fun_prop
  · exact (ce.mul (he.inner cj.continuousOn)).add (cf.mul (ho.inner cj.continuousOn))
  · unfold A H P Q B U selfAWU selfWRU selfWJCoeffB selfWJCoeffV selfWJD
    fun_prop
  · unfold D H P Q B U selfWRSixF selfAWC selfWRSixA selfWHSixL selfWJCoeffB selfWJCoeffV selfWJD
    fun_prop

end HarmonicMap
