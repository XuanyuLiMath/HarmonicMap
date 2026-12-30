module

public import HarmonicMap.SixSphere.SelfDeltaPair
import HarmonicMap.Sphere.ParityParts

/-!
# Angular expansion of the centered first pairing in (4C.5)

III.4C.2 and III.4E.2, `main.tex` lines 14727–14738 and 15245–15256.
Projecting the scalar product with j amounts to projecting each
coordinate first. The angular covariance then gives the sum over
all positive degrees.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

private theorem wh_five_projection {p : 𝕋 → 𝔽} (hp : Continuous p) (j : 𝔽) (n : ℕ) :
    harmonicProj 5 n (fun η => ⟪p η, j⟫) =
      ∑ i : Fin 6, j i • harmonicProj 5 n (fun η => p η i) := by
  have hm (i : Fin 6) : MemLp (fun η => p η i) 2 σ :=
    memLp_of_continuous_sphere ((EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ).continuous.comp hp)
  let X := fun i : Fin 6 => j i • (hm i).toLp _
  have hx (i : Fin 6) : ⇑(X i) =ᵐ[σ] fun η => j i * p η i := by
    filter_upwards [Lp.coeFn_smul (j i) ((hm i).toLp _), (hm i).coeFn_toLp] with η h₁ h₂
    simp only [X, h₁, Pi.smul_apply, h₂, smul_eq_mul]
  have he : (fun η => (⟪p η, j⟫ : ℝ)) =ᵐ[σ] (∑ i, X i : 𝓛) := by
    filter_upwards [Lp.coeFn_fun_finsetSum univ X, ae_all_iff.mpr hx] with η h₁ h₂
    rw [h₁, PiLp.inner_apply]
    exact sum_congr rfl fun i _ => by simp only [h₂, RCLike.inner_apply, conj_trivial]
  rw [harmonicProj_of_ae_eq he, map_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold X
  rw [map_smul, harmonicProj_of_ae_eq (hm i).coeFn_toLp.symm]

/-- The first centered interaction as a sum of same-degree angular pairings. -/
theorem self_wh_five (y : 𝕋 → ℝ) (p : 𝕋 → 𝔽) (hy : Continuous y) (hp : Continuous p)
    (j : 𝔽) (c : ℝ) :
    let Y := ∫ η, y η ∂σ
    let b := fun n i => harmonicProj 5 n (fun η => p η i)
    let V := fun n => harmonicProj 5 n y
    HasSum (fun n => c * ⟪V (n + 1), ∑ i : Fin 6, j i • b (n + 1) i⟫)
      (c * (∫ η, (y η - Y) * ⟪p η, j⟫ ∂σ)) := by
  intro Y b V
  let g := fun η => (⟪p η, j⟫ : ℝ)
  have cg : Continuous g := hp.inner (𝕜 := ℝ) continuous_const
  have ig := integrable_sphere_of_continuous 5 _ cg
  have iyg : Integrable (fun η => y η * g η) σ :=
    integrable_sphere_of_continuous 5 _ (hy.mul cg)
  have h := self_delta_pair (memLp_of_continuous_sphere hy) (memLp_of_continuous_sphere cg)
  have he : (∫ η, (y η - Y) * g η ∂σ) = (∫ η, y η * g η ∂σ) - Y * (∫ η, g η ∂σ) := by
    simp only [sub_mul]
    rw [integral_sub iyg (ig.const_mul Y), integral_const_mul]
  rw [show (fun η => (y η - Y) * ⟪p η, j⟫) = (fun η => (y η - Y) * g η) from rfl, he]
  refine (h.mul_left c).congr_fun fun n => ?_
  unfold g
  rw [wh_five_projection hp j]

end HarmonicMap
