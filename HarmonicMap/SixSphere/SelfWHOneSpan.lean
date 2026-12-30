module

public import HarmonicMap.Defs.SelfCyl
import HarmonicMap.SixSphere.SelfCylRestrict
import HarmonicMap.SixSphere.SelfCylUnique

/-!
# Low round degrees in angular degree one

III.4F.2 of `main.tex`, lines 15680–15760. The angular projection
selects the generators with one power of the radius. Through round
degree three their remaining height polynomial is at most quadratic.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "K" => sphericalHarmonic 5 1

private theorem wh_one_span_atom {j n k : ℕ} (hj : j ≤ 3) (hn : n + k ≤ j)
    {v : 𝓗} (hv : v ∈ sphericalHarmonic 5 k) :
    ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, (j < 3 → c = 0) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, (K).starProjection (selfCylAtom n k v t) =
        Real.sqrt (1 - t ^ 2) • (a + t • b + (t ^ 2) • c) := by
  have hz : (0 : 𝓗) ∈ K := Submodule.zero_mem _
  by_cases hk : 1 = k
  · subst k
    have he := Submodule.starProjection_eq_self_iff.mpr hv
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · refine ⟨v, hv, 0, hz, 0, hz, fun _ => rfl, fun t ht => ?_⟩
      simp [selfCylAtom, ht, he]
    · refine ⟨0, hz, v, hv, 0, hz, fun _ => rfl, fun t ht => ?_⟩
      simp [selfCylAtom, ht, he, ← mul_smul, mul_comm]
    · refine ⟨0, hz, 0, hz, v, hv, by omega, fun t ht => ?_⟩
      simp [selfCylAtom, ht, he, ← mul_smul, mul_comm]
  · have he : (K).starProjection v = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
      exact fun w hw => sphericalHarmonic_orthogonalFamily 5 hk ⟨w, hw⟩ ⟨v, hv⟩
    refine ⟨0, hz, 0, hz, 0, hz, fun _ => rfl, fun t ht => ?_⟩
    simp [selfCylAtom, ht, he]

private theorem wh_one_span_project {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j : ℕ) (A : Submodule ℝ E) (P : E →ₗ[ℝ] E) {S : Set (ℝ → E)}
    {W : ℝ → E} (hw : W ∈ Submodule.span ℝ S)
    (hs : ∀ U ∈ S, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, (j < 3 → c = 0) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, P (U t) = Real.sqrt (1 - t ^ 2) • (a + t • b + (t ^ 2) • c)) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, (j < 3 → c = 0) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, P (W t) =
        Real.sqrt (1 - t ^ 2) • (a + t • b + (t ^ 2) • c) := by
  have hz : (0 : E) ∈ A := Submodule.zero_mem _
  induction hw using Submodule.span_induction with
  | mem W h => exact hs W h
  | zero =>
    exact ⟨0, hz, 0, hz, 0, hz, fun _ => rfl, fun _ _ => by simp⟩
  | add U V _ _ hu hv =>
    obtain ⟨a, ha, b, hb, c, hc, h₀, he⟩ := hu
    obtain ⟨d, hd, f, hf, g, hg, h₁, he'⟩ := hv
    refine ⟨a + d, A.add_mem ha hd, b + f, A.add_mem hb hf, c + g, A.add_mem hc hg,
      fun h => by rw [h₀ h, h₁ h, add_zero], fun t ht => ?_⟩
    rw [Pi.add_apply, map_add, he t ht, he' t ht, ← smul_add, add_add_add_comm,
      add_add_add_comm a, smul_add t, smul_add (t ^ 2)]
  | smul s U _ hu =>
    obtain ⟨a, ha, b, hb, c, hc, h₀, he⟩ := hu
    refine ⟨s • a, A.smul_mem _ ha, s • b, A.smul_mem _ hb, s • c, A.smul_mem _ hc,
      fun h => by rw [h₀ h, smul_zero], fun t ht => ?_⟩
    rw [Pi.smul_apply, map_smul, he t ht, smul_comm s, smul_add s, smul_add s,
      smul_comm s t, smul_comm s (t ^ 2)]

/-- Angular-degree-one profiles through round degree three are the radius times a polynomial. -/
theorem self_wh_one_span {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U : ℝ → 𝓗}
    {j : ℕ} (hj : j ≤ 3) (hp : φ ∈ sphericalHarmonic 6 j) (hu : selfCylProfile e φ U)
    (hv : ∀ t ∈ Icc (-1 : ℝ) 1, U t ∈ K) :
    ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, (j < 3 → c = 0) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, U t = Real.sqrt (1 - t ^ 2) • (a + t • b + (t ^ 2) • c) := by
  obtain ⟨W, hw, hW⟩ := self_cyl_restrict e hp
  unfold selfCylSpan at hw
  obtain ⟨a, ha, b, hb, c, hc, h₀, he⟩ :=
    wh_one_span_project j K (K).starProjection.toLinearMap hw (by
      rintro _ ⟨n, k, hn, v, hv', rfl⟩
      exact wh_one_span_atom hj hn hv')
  refine ⟨a, ha, b, hb, c, hc, h₀, fun t ht => ?_⟩
  rw [← he t ht, self_cyl_unique hW hu t ht]
  exact (Submodule.starProjection_eq_self_iff.mpr (hv t ht)).symm

end HarmonicMap
