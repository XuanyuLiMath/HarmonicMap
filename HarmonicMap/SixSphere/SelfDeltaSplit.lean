module

public import HarmonicMap.SixSphere.SelfDeltaWeak
public import HarmonicMap.SixSphere.SelfDeltaProduct
public import HarmonicMap.SixSphere.SelfDeltaTrace
import Mathlib.Tactic.Ring

/-!
# The split of the displacement residual

III.4B.4 and III.4C.2 of `main.tex`. After removing the weak mean
and strong trace, the residual is the pairing of the two strong
remainders plus the positive weak harmonics.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The residual at two opposite heights. The strong pairing uses
height parity, the angular projections use antipodal parity. -/
theorem self_delta_split (p q : 𝔽 → 𝔽) (y w : 𝔽 → ℝ)
    (hp : Continuous fun η : 𝕋 => p η) (hq : Continuous fun η : 𝕋 => q η)
    (hy : Continuous fun η : 𝕋 => y η) (hw : Continuous fun η : 𝕋 => w η)
    (hu : ∀ η : 𝕋, ‖p η‖ ^ 2 + y η ^ 2 = 1) (hv : ∀ η : 𝕋, ‖q η‖ ^ 2 + w η ^ 2 = 1) :
    let F := ∫ η : 𝕋, ⟪p η, (η : 𝔽)⟫ ∂σ
    let G := ∫ η : 𝕋, ⟪q η, (η : 𝔽)⟫ ∂σ
    let Y := ∫ η : 𝕋, y η ∂σ
    let Z := ∫ η : 𝕋, w η ∂σ
    let f := (Y + Z) / 2
    let o := (Y - Z) / 2
    let H := (G - F) / 2
    let Hₑ := 1 - (F + G) / 2
    let Δ := H - f * o - Hₑ * H
    let A := fun η : 𝕋 => p η - F • (η : 𝔽)
    let C := fun η : 𝕋 => q η - G • (η : 𝔽)
    let S := ∫ η, ⟪(1 / 2 : ℝ) • (A η + C η), (1 / 2 : ℝ) • (A η - C η)⟫ ∂σ
    let E := fun η : 𝕋 => (y η + w (-(η : 𝔽))) / 2
    let O := fun η : 𝕋 => (y η - w (-(η : 𝔽))) / 2
    HasSum (fun n : ℕ => ⟪harmonicProj 5 (n + 1) E, harmonicProj 5 (n + 1) O⟫) (Δ - S) := by
  intro F G Y Z f o H Hₑ Δ A C S E O
  have ca : Continuous A := hp.sub ((continuous_const (y := F)).smul continuous_subtype_val)
  have cc : Continuous C := hq.sub ((continuous_const (y := G)).smul continuous_subtype_val)
  have hs : S = ((1 - (∫ η : 𝕋, y η ^ 2 ∂σ) - F ^ 2) -
      (1 - (∫ η : 𝕋, w η ^ 2 ∂σ) - G ^ 2)) / 4 := by
    unfold S
    rw [self_delta_product ca cc]
    have ha : (∫ η, ‖A η‖ ^ 2 ∂σ) = 1 - (∫ η : 𝕋, y η ^ 2 ∂σ) - F ^ 2 :=
      (self_delta_trace p y hp hy hu).2.1
    have hc : (∫ η, ‖C η‖ ^ 2 ∂σ) = 1 - (∫ η : 𝕋, w η ^ 2 ∂σ) - G ^ 2 :=
      (self_delta_trace q w hq hw hv).2.1
    rw [ha, hc]
  have hd : Δ - S = (((∫ η : 𝕋, y η ^ 2 ∂σ) - Y ^ 2) -
      ((∫ η : 𝕋, w η ^ 2 ∂σ) - Z ^ 2)) / 4 := by
    rw [hs]
    unfold Δ Hₑ H f o
    ring
  rw [hd]
  exact self_delta_weak y w hy hw

end HarmonicMap
