module

public import HarmonicMap.SixSphere.SelfRESpreadCenter
public import HarmonicMap.SixSphere.SelfREError
public import HarmonicMap.SixSphere.SelfREFourteen
public import HarmonicMap.SixSphere.SelfREEpsilon
public import HarmonicMap.SixSphere.SelfRELambda

/-!
# Spread and cubic estimates from the centered singular values

III.3A.3, `main.tex` lines 12069–12139. The identities used for the
two-sided estimate are polynomial. Only the error terms in the cubic
need the positive-variance calculation.
-/

open Finset

public section

namespace HarmonicMap

/-- **(RE14)** with the mass expression from (RE13). -/
theorem self_re_bounds (a δ : Fin 6 → ℝ) {ℓ v s p V : ℝ}
    (hδ : ∑ i, δ i = 0) (hv : ∑ i, δ i ^ 2 = 7 * v)
    (ha : ∀ i, a i ^ 2 = (7 - ℓ) / 6 + δ i) (ha₀ : 0 < ∑ i, a i)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hs : 0.957 ≤ s) (hs' : s ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hV : V = 7 * (75 * Real.pi / 256) ^ 2 / 6 * (6.85 * p / 52) ^ 2)
    (hn : (∑ i, (a i - (∑ j, a j) / 6) ^ 2) = 7 * V / s) :
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let R := ∑ i, ∑ j ∈ Ioi i, a i * a j * (δ i - δ j) ^ 2
    let η := (∑ i, δ i ^ 3) / (7 * v)
    let ρ := R / (42 * v)
    let ε := (7 - ℓ) / 6 + η / 2 - ρ
    let Λ := 36 * ((7 - ℓ) / 6) - S ^ 2 - 6 * T ^ 2 / (7 * v)
    (0.2827 - 0.0339 * p - 0.0026 * p ^ 2 - 0.0206 * ℓ) * p ≤ Real.sqrt v ∧
      Real.sqrt v ≤ (0.290 + 0.0344 * p) * p ∧
      2 / 693 * (s * v) * (245 - 35 * ℓ - 966 * η + 30240 * ε + 224 * Λ) ≤
        s * v * (0.708 - 1932 / 693 * η + 6.72 * p ^ 2) := by
  intro S T R η ρ ε Λ
  let t := fun i => a i - S / 6
  let n := ∑ i, t i ^ 2
  have hv₀ : 0 ≤ v := by
    have h : 0 ≤ ∑ i, δ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h, hv]
  have hn₀ : 0 ≤ n := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨ht, hS, hd⟩ := self_re_spread_center a δ hδ ha
  obtain ⟨hn₁, hn₂, hS'⟩ := self_re_n_bounds hs hs' hp hp' hl' hV hn hS
  have hr := self_re_norm t δ ht (rfl : (∑ i, t i ^ 2) = n) hv hS hd
  have hm := self_re_fourteen hp hp' hl hl' hn₁ hn₂ hr
  refine ⟨hm.1, hm.2, ?_⟩
  rcases hv₀.eq_or_lt with he | hv'
  · rw [← he]
    simp
  exact self_re_error hl hv'.le (by linarith only [hs] : 0 ≤ s) hp hp' hn₀ hn₂ hS'.le
    (self_re_epsilon a δ hδ hv ha hv').2 (self_re_lambda a δ hδ hv ha hv' ha₀).2.2.2 rfl

end HarmonicMap
