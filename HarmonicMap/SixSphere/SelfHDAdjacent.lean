module

public import HarmonicMap.SixSphere.SelfHDAdjTrace
import HarmonicMap.SixSphere.SelfWJParseval

/-!
# Low adjacent pairs and the internal high interaction

III.2B.3 and III.5B.2 of `main.tex`. The four raw terms include
the pair of degrees three and four. All subsequent pairs are
unchanged by removing the four low projections of both fields.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)

private theorem hd_adj_residual {F : 𝔽 → 𝔽} {x : 𝓑}
    (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun η => F η k) :
    let q := fun i k => harmonicProj 5 i (fun η : 𝕋 => F η k)
    let y := x - q 0 - q 1 - q 2 - q 3
    ∀ i, (fun k => (sphericalHarmonic 5 i).starProjection (y k)) =
      if i < 4 then 0 else q i := by
  intro q y i
  funext k
  have h : (sphericalHarmonic 5 i).starProjection (y k) =
      if i < 4 then 0 else q i k := by
    simp only [y, Pi.sub_apply, q, harmonicProj_of_ae_eq (hx k).symm]
    exact self_wj_residual (x k) i
  rw [h]
  split <;> rfl

private theorem hd_adj_zero (i : ℕ) (z : ℝ) (J M d Dd P : 𝔽) (x X : 𝓑) :
    selfPairRaw i z J M d Dd P 0 x 0 X = 0 := by
  simp [selfPairRaw, selfModeInteraction, selfModeProduct, selfPairI, selfModeContract,
    selfModeAxis]

private theorem hd_adj_split {A B : ℕ → ℝ} {a b : ℝ} (ha : HasSum A a)
    (hb : HasSum B b) (hz : ∀ i < 4, B i = 0) (he : ∀ i, 4 ≤ i → B i = A i) :
    a = A 0 + A 1 + A 2 + A 3 + b := by
  have h₀ : (∑ i ∈ range 4, B i) = 0 := sum_eq_zero fun i hi => hz i (mem_range.mp hi)
  have h := (hasSum_nat_add_iff' 4).mpr hb
  rw [h₀, sub_zero] at h
  have h' := ((hasSum_nat_add_iff' 4).mpr ha).unique
    (h.congr_fun fun i => (he (i + 4) (by omega)).symm)
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one] at h'
  exact sub_eq_iff_eq_add'.mp h'

/-- The first four raw adjacent terms and the full high residual of (2B.2). -/
theorem self_hd_adjacent {F D H : 𝔽 → 𝔽}
    (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ) (hh : ContDiffOn ℝ ∞ (homExt H) {0}ᶜ)
    {x X : 𝓑} (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun η => F η k)
    (hX : ∀ k, ⇑(X k) =ᵐ[σ] fun η => D η k) (z : ℝ) (J M d Dd P : 𝔽) :
    let q := fun i k => harmonicProj 5 i (fun η : 𝕋 => F η k)
    let Q := fun i k => harmonicProj 5 i (fun η : 𝕋 => D η k)
    let y := x - q 0 - q 1 - q 2 - q 3
    let Y := X - Q 0 - Q 1 - Q 2 - Q 3
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let T := fun (B : 𝔽 → 𝔽) => ∫ η : 𝕋,
      (∑ k, ⟪fderiv ℝ (homExt B) η (e k), e k⟫) * ⟪B η, d⟫ ∂σ
    let A := fun i => selfPairRaw i z J M d Dd P (q i) (q (i + 1)) (Q i) (Q (i + 1))
    (∀ k, ⇑(y k) =ᵐ[σ] fun η => H η k) →
      1 / 2 * selfModeProduct J x x + selfPairI (M + P - (8 : ℝ) • d) x x +
        2 * T F - 2 * z * selfPairI Dd X x =
      A 0 + A 1 + A 2 + A 3 + (1 / 2 * selfModeProduct J y y +
        selfPairI (M + P - (8 : ℝ) • d) y y + 2 * T H - 2 * z * selfPairI Dd Y y) := by
  intro q Q y Y e T A hy
  let p := fun (b : 𝓑) i k => (sphericalHarmonic 5 i).starProjection (b k)
  have hq (i) : p x i = q i := funext fun k => (harmonicProj_of_ae_eq (hx k).symm).symm
  have hQ (i) : p X i = Q i := funext fun k => (harmonicProj_of_ae_eq (hX k).symm).symm
  have hp (i) : p y i = if i < 4 then 0 else q i := hd_adj_residual hx i
  have hP (i) : p Y i = if i < 4 then 0 else Q i := hd_adj_residual hX i
  let B := fun i => selfPairRaw i z J M d Dd P (p y i) (p y (i + 1)) (p Y i) (p Y (i + 1))
  refine hd_adj_split (A := A) (B := B) ?_ (self_hd_adj_series hh hy Y z J M d Dd P) ?_ ?_
  · refine (self_hd_adj_series hf hx X z J M d Dd P).congr_fun fun i => ?_
    symm
    change selfPairRaw i z J M d Dd P (p x i) (p x (i + 1)) (p X i) (p X (i + 1)) = _
    rw [hq, hq, hQ, hQ]
  · intro i hi
    unfold B
    rw [hp i, hP i, ite_eq_left hi, ite_eq_left hi]
    exact hd_adj_zero _ _ _ _ _ _ _ _ _
  · intro i hi
    unfold B A
    simp only [hp, hP, ite_eq_right (not_lt.mpr hi), ite_eq_right (show ¬ i + 1 < 4 by omega)]

end HarmonicMap
