module

public import HarmonicMap.SixSphere.SelfMomentTwoMatched
public import HarmonicMap.SixSphere.SelfMomentTwoRadial
public import HarmonicMap.SixSphere.SelfMomentTwoSplit
public import HarmonicMap.SixSphere.SelfEvenMeanMass
public import HarmonicMap.SixSphere.SelfEvenMoment
import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.SixSphere.AngularFrame

/-!
# The even terms in the moment lemma

III.3E.2, `main.tex` lines 13134–13209, (M.2). Keep the exact
mean term on both target blocks and the reserve needed to
scale the entire even contribution.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem moment_two_collect {A B C F G J L M R O T : ℝ}
    (h : T + F - 2 * J ≤ R)
    (hr : O + G - 2 * L ≤ F - 2 * J)
    (hp : A + B ≤ M + G - 2 * L) (he : M = C) :
    T + O + (A + B) ≤ C + R := by
  linarith only [h, hr, hp, he]

private theorem moment_two_reserves {m : ℝ} (hm : 0 ≤ m)
    {n : ℕ → ℝ} (hn : ∀ j, 0 ≤ n j) (O : Fin 7 → 𝓛) :
    0 ≤ selfMomentTail m n + 6.72 * selfOddMass O := by
  have h₀ : 0 ≤ ∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 6) * n (2 * i + 6) := by
    apply tsum_nonneg
    intro i
    refine mul_nonneg ?_ (hn _)
    unfold sphericalEigenvalue
    exact mul_nonneg (Nat.cast_nonneg _) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i])
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (hn 4))
    (mul_nonneg (by norm_num) h₀))
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))

private theorem moment_two_block_pos (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (b : Fin 7 → ℝ) :
    0 ≤ 2 * selfEvenAngularMass e V + 0.038 * (∑ r, b r ^ 2) := by
  unfold selfEvenAngularMass selfEvenDiagSq selfEvenOffSq
  positivity

/-- (M.2) on a smooth link, valid for every contraction of the even part. -/
theorem self_moment_two_applied {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.226)
    (hz' : (sixHarmonics u x).z < 0.388)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hl : x (Fin.last 6) ≤ 0.10) (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044)
    {R : Fin 7 → 𝔼 →L[ℝ] 𝔼} {g : Fin 7 → 𝔼 → ℝ}
    (hR : ∀ α, QuadraticSplit (fun ξ => evenPart u ξ α) (sphereAverage u α) (R α) (g α))
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let Y := sixHarmonics u x
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let Ξ := fun ξ : 𝔼 => 11.5 * (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 7) -
      18 * ∑ i : Fin 6, δ i * ⟪ξ, e i.castSucc⟫ ^ 2
    let M := fun j => ∫ ξ, Ξ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ
    let V := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let h := fun j : ℕ => 16 * (2 * (j : ℝ) + 7) / 9
    let D := Matrix.diagonal (selfREWeight δ)
    let C := fun j => ∑ r, ⟪selfREField e D (selfREArray δ) (h j) (V j) r, V (j + 2) r⟫
    let H := selfDEHeight Y.z Y.w (spread x)
    let U := 2 / 63 * ∑ α, ∑ i, x i * ∑ j ∈ univ.erase i, ⟪R α (e i), e j⟫ ^ 2
    let n := degreeMass u
    let m := Real.sqrt v
    let E := selfRadialEven T (V 2)
    let O := selfRadialOdd T (V 2)
    let a := fun r => ⟪sphereAverage u, f r⟫
    let B := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let b := fun r => ⟪B, f r⟫
    let S := selfMomentCost e x (selfStrongTarget (V 0)) (selfStrongTarget E)
      (selfStrongMoment a) (selfStrongMoment b)
    let W := selfMomentCost e x (selfWeakTarget (V 0)) (selfWeakTarget E)
      (selfWeakMoment a) (selfWeakMoment b)
    let Rₑ := selfMomentTail m n + 6.72 * selfOddMass O + (S + W)
    2 * selfEvenAngularMass e (selfStrongTarget E) + 0.038 * (∑ r, selfStrongMoment b r ^ 2) ≤ S ∧
    2 * selfEvenAngularMass e (selfWeakTarget E) + 0.038 * (∑ r, selfWeakMoment b r ^ 2) ≤ W ∧
    0 ≤ Rₑ ∧ ∀ β : ℝ, β ^ 2 ≤ 1 →
      β ^ 2 * Rₑ ≤ (3.38 + 32.5 * v + 6.72 * ℓ) * Y.B +
        (8 * n 2 + (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) +
          1.9 * selfDECost H Y.θ U (weightedPair u 2) n
          - (∑' i : ℕ, M (2 * i)) - 2 * (∑' i : ℕ, C (2 * i))) := by
  intro Y ℓ v δ Ξ M V h D C H U n m E O a B b S W Rₑ
  have hV (j i) : V j i ∈ sphericalHarmonic 6 j := harmonicProj_mem 6 j _
  have hf := frame_facts hF hs
  obtain ⟨-, he, -, he', -⟩ := self_even_radial e hT h₀ hm (hV 2)
  have hz (r) := self_even_entry_even e hT h₀ hm (he r) (he' r)
  have hp := self_even_moment hu.toIsSmoothLink e f hT h₀ hm
  obtain ⟨hS, hW, hr⟩ := self_moment_two_split e E he hz hf.2.1 (hf.1 _) hl hv hv' (V 0) a b
    (hV 0) (fun r => (hp r).1) (fun r => (hp r).2)
  have hRₑ : 0 ≤ Rₑ := add_nonneg (moment_two_reserves (Real.sqrt_nonneg _) (degreeMass_nonneg u) O)
    (add_nonneg ((moment_two_block_pos e _ _).trans hS) ((moment_two_block_pos e _ _).trans hW))
  refine ⟨hS, hW, hRₑ, fun β hβ => le_trans (mul_le_of_le_one_left hRₑ hβ) ?_⟩
  have ha := self_moment_two_matched hu hF f hs ht hd hz' hv hl hv' hw hR
  have hb := self_moment_two_radial e hT h₀ hm hf.2.1 (hf.1 _) hl hv hv' (hV 2) (hV 0) (h 0)
  have hh : h 0 = 112 / 9 := by norm_num [h]
  rw [← hh] at hr
  exact moment_two_collect ha hb hr
    (congrArg ((3.38 + 32.5 * v + 6.72 * ℓ) * ·) (self_even_mean_mass u x f).symm)

end HarmonicMap
