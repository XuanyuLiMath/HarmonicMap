module

public import HarmonicMap.SixSphere.SelfMomentWeakBlock
public import HarmonicMap.SixSphere.SelfMomentWeakZonal
public import HarmonicMap.SixSphere.SelfMomentPairFirst
import HarmonicMap.SixSphere.SelfEvenRadial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The weak target in the signed parity comparison

III.3E.5, `main.tex` lines 13411–13434. Apply the four weak
couplings to the last target row in the singular frames. The
degree-one interaction is restricted to the odd reflection part
of degree two as in `self_moment_pair_linear`.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem moment_weak_orthogonal {T : 𝓛 →ₗᵢ[ℝ] 𝓛} {G H : 𝓛}
    (hg : T G = G) (hh : T H = -H) :
    ‖G + H‖ ^ 2 = ‖G‖ ^ 2 + ‖H‖ ^ 2 := by
  have h := T.inner_map_map G H
  rw [hg, hh, inner_neg_right] at h
  rw [norm_add_sq_real]
  linarith only [h]

/-- The weak row costs at most 0.023 times the squared weak singular value. -/
theorem self_moment_weak_applied {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (hT : Function.Involutive T)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (U : Fin 6 → 𝓛)
    (hU : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (ho : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (b v : Fin 6 → ℝ) (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1)
    {β m : ℝ} (hβ : 0 ≤ β) (hm₀ : 0 ≤ m) (hm' : m ≤ 0.232) (S : ℝ) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let J := fun n r => harmonicProj 6 n (fun ξ => ⟪u ξ, f r⟫)
    let r := Fin.last 6
    let E := selfRadialEven T (J 2)
    let O := selfRadialOdd T (J 2)
    let V := selfWeakTarget E
    let H := selfWeakTarget O
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e r⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let b₁ := fun i => ⟪b₀, f i⟫
    2 * selfEvenAngularMass e V + 0.038 * (∑ i, selfWeakMoment b₁ i ^ 2) ≤ S →
    (-(0.023 * α r ^ 2)) ≤ β ^ 2 * (6.72 * ‖O r‖ ^ 2 + S) + 6 * (1 - m) * ‖J 3 r‖ ^ 2 +
      (16.1 + 6 * m) * (β ^ 2 * ‖J 4 r‖ ^ 2) -
        β * (selfMomentPair e 8 0 t d H (J 1) +
          selfMomentPair e (-10) 9 t d (selfWeakTarget (J 2)) (J 3) +
          selfMomentPair e 12 20 t d (selfWeakTarget (J 4)) (J 3)) := by
  intro t d J r E O V H b₀ b₁ hS
  obtain ⟨G, hg, hG, ht, hg', hz⟩ := self_moment_weak_zonal hu e f hs hT h₀ hm
  have hJ (k i) : J k i ∈ sphericalHarmonic 6 k := harmonicProj_mem _ _ _
  obtain ⟨he, -, hh, -, hh'⟩ := self_even_radial e hT h₀ hm (hJ 2)
  let Z := V - G
  let N := selfWeakTarget (J 4)
  have hH (i : Fin 6) : H i.castSucc = 0 := by
    simp only [H, selfWeakTarget, Fin.castSucc_ne_last, ite_false]
  have hZ (i : Fin 6) : Z i.castSucc = 0 := by
    simp only [Z, Pi.sub_apply, V, selfWeakTarget, Fin.castSucc_ne_last, ite_false, hG, sub_zero]
  have hN (i : Fin 6) : N i.castSucc = 0 := by
    simp only [N, selfWeakTarget, Fin.castSucc_ne_last, ite_false]
  have hHr : H r = O r := ite_eq_left rfl
  have hNr : N r = J 4 r := ite_eq_left rfl
  have h₂ : (G + H) r ∈ sphericalHarmonic 6 2 := by
    rw [Pi.add_apply, hHr]
    exact Submodule.add_mem _ (hg r) (hh r)
  have h₄ : N r ∈ sphericalHarmonic 6 4 := by rw [hNr]; exact hJ 4 r
  have hR : ‖(G + H) r‖ ^ 2 = ‖G r‖ ^ 2 + ‖H r‖ ^ 2 := by
    rw [Pi.add_apply, hHr]
    exact moment_weak_orthogonal (ht r) (hh' r)
  have hG' : ‖G r‖ ^ 2 = selfEvenAngularMass e V := by
    rw [← show selfOddMass G = selfEvenAngularMass e V from hg']
    simp only [selfOddMass, Fin.sum_univ_castSucc (n := 6), hG, norm_zero,
      zero_pow (by decide : 2 ≠ 0), sum_const_zero, zero_add, r]
  have hs' : 2 * ‖G r‖ ^ 2 + 0.038 * b₁ r ^ 2 ≤ S := by
    rw [hG']
    simpa only [selfWeakMoment, Fin.sum_univ_castSucc (n := 6), Fin.castSucc_ne_last,
      ite_false, ite_true, zero_pow (by decide : 2 ≠ 0), sum_const_zero, zero_add, r] using hS
  have hQ : G + H + Z = selfWeakTarget (J 2) := by
    have hQ' : selfWeakTarget (J 2) = V + H := by
      change selfWeakTarget (J 2) = selfWeakTarget E + selfWeakTarget O
      rw [show J 2 = E + O from he]
      funext i
      simp only [selfWeakTarget, Pi.add_apply]
      split <;> simp
    rw [hQ']
    unfold Z
    abel
  have hL : ⇑(J 1 r) =ᵐ[μ] fun ξ => α r * ⟪(ξ : 𝔼), e r⟫ :=
    (self_moment_pair_first hu hA h₀ hm).1 r
  have h := self_moment_weak_block e b v hn hβ hm₀ hm' (J 1) G H Z (J 3) N
    hG hH hZ hN hL hz h₂ (hJ 3 r) h₄ U hU ho hR hs'
  dsimp only at h
  rw [hQ, show H (Fin.last 6) = O r from hHr, show N (Fin.last 6) = J 4 r from hNr] at h
  exact h

end HarmonicMap
