module

public import HarmonicMap.SixSphere.SelfOSPolarLink
public import HarmonicMap.SixSphere.SelfOSParseval
public import HarmonicMap.SixSphere.SelfOSCenterPair
public import HarmonicMap.SixSphere.SelfOSWeakTrace
public import HarmonicMap.SixSphere.SelfAWCoordinates
public import HarmonicMap.SixSphere.SelfAWMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Angular expansion of the signed pairing

III.4G.4 of `main.tex`. Remove the strong mean and the trace
before treating the two parities. Only the first harmonic
loses its trace component.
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

/-- The signed pairing (4G.1) with its entire higher-mode series. -/
theorem self_os_pair_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let p := fun t w => P (u (Z t w))
    let q := fun t w => p t w - w
    let Ω := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let F := fun z => ∫ η : 𝕋, ⟪u (Z z η), Ω (η : 𝔽)⟫ ∂σ
    let Fs := fun z => ∫ η : 𝕋, p z η ∂σ
    let R' := fun z (η : 𝕋) => p z η - F z • (η : 𝔽) - Fs z
    let S' := fun z => ∫ η, ⟪(1 / 2 : ℝ) • (R' z η + R' (-z) η),
      (1 / 2 : ℝ) • (R' z η - R' (-z) η)⟫ ∂σ
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let A := fun t => (1 / 2 : ℝ) • (A₀ t + A₀ (-t))
    let H := fun t => (selfAKSym (O t) * (selfAKSym (A t))ᵀ).trace +
      (selfAKSkew (O t) * (selfAKSkew (A t))ᵀ).trace
    let b := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
    let c := fun t w => (1 / 2 : ℝ) • (q t w + (1 : ℝ) • q (-t) w)
    let B := fun n t k => harmonicProj 5 n (fun η : 𝕋 => b t η k)
    let X := fun n t k => harmonicProj 5 n (fun η : 𝕋 => c t η k)
    let J := fun n t => ∑ i, ⟪B n t i, X n t i⟫
    ∀ t ∈ Icc (-1 : ℝ) 1, HasSum (fun j : ℕ => J (j + 2) t) (S' t - H t) := by
  intro ι a r Z P p q Ω F Fs R' S' A₀ O A H b c B X J t ht
  have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have cp (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : Continuous fun η : 𝕋 => p z η :=
    self_aw_slice (self_aw_coordinates hu e f).2 hz
  have cq (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : Continuous fun η : 𝕋 => q z η :=
    (cp z hz).sub continuous_subtype_val
  have cb : Continuous fun η : 𝕋 => b t η :=
    ((cq t ht).add ((cq _ hn).const_smul (-1 : ℝ))).const_smul (1 / 2 : ℝ)
  have cc : Continuous fun η : 𝕋 => c t η :=
    ((cq t ht).add ((cq _ hn).const_smul (1 : ℝ))).const_smul (1 / 2 : ℝ)
  let K := fun z => ∫ η : 𝕋, ⟪p z η, (η : 𝔽)⟫ ∂σ
  have hk : K = F := by
    funext z
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    change ⟪p z η, (η : 𝔽)⟫ = ⟪u (Z z η), Ω (η : 𝔽)⟫
    unfold Ω
    rw [PiLp.inner_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, RCLike.inner_apply, conj_trivial]
  let D := fun (L : ℝ → ℝ) z (η : 𝕋) => p z η - L z • (η : 𝔽) - Fs z
  let Y := ∫ η : 𝕋, ⟪b t η - (∫ ω : 𝕋, b t ω ∂σ), c t η - (∫ ω : 𝕋, c t ω ∂σ)⟫ ∂σ
  have hd : (∫ η, ⟪(1 / 2 : ℝ) • (D K t η + D K (-t) η),
      (1 / 2 : ℝ) • (D K t η - D K (-t) η)⟫ ∂σ) =
      Y - ((K (-t) - K t) / 2) * (1 - (K t + K (-t)) / 2) :=
    self_os_center_pair (x := p t) (y := p (-t)) (cp t ht) (cp _ hn)
  rw [hk] at hd
  change S' t = Y - ((F (-t) - F t) / 2) * (1 - (F t + F (-t)) / 2) at hd
  have hp : J 1 t - selfAKTrace (O t) * selfAKTrace (A t) = H t :=
    (self_os_polar_link hu e f t ht).2
  obtain ⟨h₁, h₂⟩ : selfAKTrace (O t) = (F (-t) - F t) / 2 ∧
      selfAKTrace (A t) = 1 - (F t + F (-t)) / 2 := self_os_weak_trace hu e f t ht
  rw [h₁, h₂] at hp
  have hs : HasSum (fun j : ℕ => J (j + 1) t) Y :=
    self_os_parseval (b := b t) (c := c t) cb cc
  have hs' := (hasSum_nat_add_iff' 1).mpr hs
  rw [Finset.sum_range_one] at hs'
  rw [show S' t - H t = Y - J 1 t by linarith only [hd, hp]]
  exact hs'

end HarmonicMap
