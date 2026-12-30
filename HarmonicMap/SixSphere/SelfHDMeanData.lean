module

public import HarmonicMap.SixSphere.SelfHDMeanRegular
public import HarmonicMap.SixSphere.SelfSCDeviation
import HarmonicMap.SixSphere.SelfAngularFrame
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Reflected displacement moments

III.5B.1, III.5C.3 and III.5D.2 of `main.tex`. The displacement and
its radial component have the same first moments as the original
link coordinates. Reflection reverses the derivative sign.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

private theorem hd_mean_combine {x y : 𝕋 → 𝔽} (hx : Continuous x) (hy : Continuous y)
    (c : ℝ) :
    let G := fun p : 𝕋 → 𝔽 => ∫ η : 𝕋, ⟪(η : 𝔽), p η⟫ • (η : 𝔽) ∂σ
    let w := fun η => (1 / 2 : ℝ) • (x η + c • y η)
    (∫ η, w η ∂σ) = (1 / 2 : ℝ) • ((∫ η, x η ∂σ) + c • (∫ η, y η ∂σ)) ∧
      G w = (1 / 2 : ℝ) • (G x + c • G y) := by
  intro G w
  have hs {p q : 𝕋 → 𝔽} (hp : Continuous p) (hq : Continuous q) :
      (∫ η, (1 / 2 : ℝ) • (p η + c • q η) ∂σ) =
        (1 / 2 : ℝ) • ((∫ η, p η ∂σ) + c • (∫ η, q η ∂σ)) := by
    have iq : Integrable (fun η => c • q η) σ :=
      integrable_sphere_of_continuous 5 _ (hq.const_smul c)
    rw [integral_smul, integral_add (integrable_sphere_of_continuous 5 _ hp) iq, integral_smul]
  refine ⟨hs hx hy, ?_⟩
  have cr {p : 𝕋 → 𝔽} (hp : Continuous p) :
      Continuous (fun η : 𝕋 => (⟪(η : 𝔽), p η⟫ : ℝ) • (η : 𝔽)) :=
    (continuous_subtype_val.inner (𝕜 := ℝ) hp).smul continuous_subtype_val
  refine Eq.trans (integral_congr_ae ?_) (hs (cr hx) (cr hy))
  filter_upwards with η
  simp only [w, real_inner_smul_right, inner_add_right, add_smul, smul_add, smul_smul, mul_assoc]

private theorem hd_mean_integrable (a : 𝔼) (ha : ‖a‖ = 1) (c : ℝ) (T : 𝕄)
    (q d : ℝ → 𝔽 → 𝔽) (cq : ContinuousOn (fun x : ℝ × 𝕋 => q x.1 x.2) 𝕂)
    (cd : ContinuousOn (fun x : ℝ × 𝕋 => d x.1 x.2) 𝕂) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    Integrable (fun t => selfHDMean (F t) (D t) t) ν ∧
      Integrable (fun t => selfHDMixed (F t) t T) ν := by
  intro ν F D
  have hr : MapsTo (fun x : ℝ × 𝕋 => (-x.1, x.2)) 𝕂 𝕂 :=
    fun _ hx => ⟨⟨neg_le_neg hx.1.2, neg_le.mp hx.1.1⟩, hx.2⟩
  have cr : ContinuousOn (fun x : ℝ × 𝕋 => (-x.1, x.2)) 𝕂 :=
    (continuous_fst.neg.prodMk continuous_snd).continuousOn
  have cf : ContinuousOn (fun x : ℝ × 𝕋 => F x.1 x.2) 𝕂 :=
    (continuousOn_const (c := (1 / 2 : ℝ))).smul
      (cq.add ((continuousOn_const (c := c)).smul (cq.comp cr hr)))
  have cD : ContinuousOn (fun x : ℝ × 𝕋 => D x.1 x.2) 𝕂 :=
    (continuousOn_const (c := (1 / 2 : ℝ))).smul
      (cd.sub ((continuousOn_const (c := c)).smul (cd.comp cr hr)))
  obtain ⟨cm, ci⟩ := self_hd_mean_regular (F := F) (D := D) T cf cD
  exact ⟨self_pair_integrable a ha cm, self_pair_integrable a ha ci⟩

/-- Mean, derivative mean and radial moment for either reflection coefficient. -/
theorem self_hd_mean_data {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : ℝ) (T : 𝕄) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Z := fun t (w : 𝔽) => B (Real.sqrt (1 - t ^ 2) • w) + t • a
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ)
    let G := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (u (Z t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    let N := fun t => WithLp.toLp 2 (fun i : Fin 6 =>
      ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ)
    let q := fun t w => J (u (Z t w)) - w
    let d := fun t w => J (conformalField u a (Z t w))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    Integrable (fun t => selfHDMean (F t) (D t) t) ν ∧
      Integrable (fun t => selfHDMixed (F t) t T) ν ∧
      ∀ t ∈ Icc (-1 : ℝ) 1,
        (∫ η : 𝕋, F t η ∂σ) = (1 / 2 : ℝ) • (V t + c • V (-t)) ∧
        (∫ η : 𝕋, D t η ∂σ) = (1 / 2 : ℝ) • (N t - c • N (-t)) ∧
        (∫ η : 𝕋, ⟪(η : 𝔽), F t η⟫ • (η : 𝔽) ∂σ) =
          (1 / 2 : ℝ) • (G t + c • G (-t)) := by
  intro B a ν Z J V G N q d F D
  obtain ⟨B', hB, h, -⟩ := self_angular_frame e
  obtain ⟨-, hd, -⟩ := self_adjacent_continuous hu B' a h (e.norm_eq_one _)
  rw [show ⇑B' = B from funext hB] at hd
  obtain ⟨P, -, -, hP⟩ := self_strong_basis f
  have cj : Continuous J := by
    rw [← show ⇑P.toContinuousLinearMap.adjoint = J from hP]
    exact P.toContinuousLinearMap.adjoint.continuous
  have cd : ContinuousOn (fun x : ℝ × 𝕋 => d x.1 x.2) 𝕂 := cj.comp_continuousOn hd
  have cq : ContinuousOn (fun x : ℝ × 𝕋 => q x.1 x.2) 𝕂 :=
    (self_aw_coordinates hu e f).2.sub (continuous_subtype_val.comp continuous_snd).continuousOn
  obtain ⟨im, ii⟩ := hd_mean_integrable a (e.norm_eq_one _) c T q d cq cd
  refine ⟨im, ii, fun t ht => ?_⟩
  have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have cp (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : Continuous fun η : 𝕋 => q z η :=
    self_aw_slice (g := fun t η => q t η) cq hz
  have cv (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : Continuous fun η : 𝕋 => d z η :=
    self_aw_slice (g := fun t η => d t η) cd hz
  have hN (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : (∫ η : 𝕋, d z η ∂σ) = N z := by
    have hi := integrable_sphere_of_continuous 5 _ (cv z hz)
    ext i
    rw [eval_integral_piLp hi.eval_piLp]
  have hV (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
      (∫ η : 𝕋, q z η ∂σ) = V z ∧ (∫ η : 𝕋, ⟪(η : 𝔽), q z η⟫ • (η : 𝔽) ∂σ) = G z :=
    self_sc_deviation hu e f z hz
  obtain ⟨h₁, h₂⟩ := hd_mean_combine (cp t ht) (cp (-t) hn) c
  refine ⟨h₁.trans ?_, ?_, h₂.trans ?_⟩
  · rw [(hV t ht).1, (hV (-t) hn).1]
  · have h₃ := (hd_mean_combine (cv t ht) (cv (-t) hn) (-c)).1
    simp only [neg_smul, ← sub_eq_add_neg, hN t ht, hN (-t) hn] at h₃
    exact h₃
  · dsimp only
    rw [(hV t ht).2, (hV (-t) hn).2]

end HarmonicMap
