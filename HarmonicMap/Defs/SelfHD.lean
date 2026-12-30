module

public import HarmonicMap.Defs.SelfAK
public import HarmonicMap.Defs.SelfAKDiagonal
public import HarmonicMap.Defs.SelfAKFrame
public import HarmonicMap.Defs.SelfRadialPair
public import HarmonicMap.Defs.SelfWJ
public import HarmonicMap.Defs.SelfHBForm
public import HarmonicMap.Defs.SelfFEForm

/-!
# The strong angular comparison on a single latitude

III.4G.4 and III.5A–D of `main.tex`. These densities use a displacement F
and its weighted derivative D. The Boolean records round parity in degree
three, where the round odd mode is even in height.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Ordinary kinetic, angular, rotation and tangential terms of (W7). -/
noncomputable def selfHDTrial (F D : 𝔽 → 𝔽) (z : ℝ) : ℝ :=
  let s := 1 - z ^ 2
  let r := Real.sqrt s
  let k := 1 + 0.10 * z ^ 2
  let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
  let V := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
  let d := r * (39.6812 - 9.8865 * z ^ 2)
  let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
    1.14 * (1 - 7 * z ^ 2)
  let E := ∫ η : 𝕋, gradNormSq (homExt F) η ∂σ
  let C := ∫ η : 𝕋, ⟪F η, currentOperator F η⟫ ∂σ
  let m := ∫ η : 𝕋, ‖F η‖ ^ 2 ∂σ
  let h := ∫ η : 𝕋, ⟪(η : 𝔽), F η⟫ ^ 2 ∂σ
  (selfWRBc + 1.14 * s) * (∫ η : 𝕋, ‖D η‖ ^ 2 ∂σ) +
    (A * (E - 5 * m) + lam * (C - 5 * m) - d * m + V * (m - h))

/-- The adjacent terms in (2B.2) before the harmonic split. -/
noncomputable def selfHDInteraction (F D : 𝔽 → 𝔽) (z : ℝ) (b v : 𝔽) : ℝ :=
  let r := Real.sqrt (1 - z ^ 2)
  let J := selfWJCoeffB r • b + selfWJCoeffV r • v
  let M := (63.75 * (1 + 0.10 * z ^ 2) * r) • ((0.74 : ℝ) • b - (4.25 : ℝ) • v)
  let d := selfPairDOne b v z
  let S := M + selfPairP b v z - (8 : ℝ) • d
  let e := EuclideanSpace.basisFun (Fin 6) ℝ
  let tr := ∫ η : 𝕋, (∑ i, (⟪fderiv ℝ (homExt F) η (e i), e i⟫ : ℝ)) * ⟪F η, d⟫ ∂σ
  1 / 2 * (∫ η : 𝕋, ⟪(η : 𝔽), J⟫ * ‖F η‖ ^ 2 ∂σ) +
    (∫ η : 𝕋, ⟪(η : 𝔽), F η⟫ * ⟪F η, S⟫ ∂σ) + 2 * tr -
      2 * z * (∫ η : 𝕋, ⟪(η : 𝔽), D η⟫ * ⟪F η, selfPairD b v z⟫ ∂σ)

/-- The signed adjacent pair with first angular degree i. -/
noncomputable def selfHDPair (F D : 𝔽 → 𝔽) (z : ℝ) (b v : 𝔽) (i : ℕ) : ℝ :=
  let r := Real.sqrt (1 - z ^ 2)
  let J := selfWJCoeffB r • b + selfWJCoeffV r • v
  let M := (63.75 * (1 + 0.10 * z ^ 2) * r) • ((0.74 : ℝ) • b - (4.25 : ℝ) • v)
  let x := fun i k => harmonicProj 5 i (fun η : 𝕋 => F η k)
  let X := fun i k => harmonicProj 5 i (fun η : 𝕋 => D η k)
  selfPairRaw i z J M (selfPairDOne b v z) (selfPairD b v z) (selfPairP b v z)
    (x i) (x (i + 1)) (X i) (X (i + 1))

/-- Strong angular costs at degrees two through four and above in (AW3). -/
noncomputable def selfHDHigh (F : 𝔽 → 𝔽) (z : ℝ) : ℝ :=
  let x := fun i k => harmonicProj 5 i (fun η : 𝕋 => F η k)
  let m := fun i => ∑ k, ‖x i k‖ ^ 2
  let A := fun i => (selfModeU i)⁻¹ • ∑ k, degreeStep 5 (i + 1) k (x i k)
  4.42 * Real.sqrt (1 - z ^ 2) * ‖A 2‖ ^ 2 + 5.6 * ‖A 3‖ ^ 2 + 2 * m 2 + 2 * m 3 +
    15.3 * ∑' i, m (i + 4)

/-- The angular constant and its derivative in (FE2). -/
noncomputable def selfHDMean (F D : 𝔽 → 𝔽) (z : ℝ) : ℝ :=
  (selfWRBc + 1.14 * (1 - z ^ 2)) * ‖∫ η : 𝕋, D η ∂σ‖ ^ 2 +
    selfFEPotential z * ‖∫ η : 𝕋, F η ∂σ‖ ^ 2

/-- The two signed terms coupling the angular constant and the quadratic in (LI). -/
noncomputable def selfHDMixed (F : 𝔽 → 𝔽) (z : ℝ) (T : 𝕄) : ℝ :=
  let s := 1 - z ^ 2
  let V := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
  let W := ∫ η : 𝕋, F η ∂σ
  let U := (Real.sqrt 5)⁻¹ • ((6 : ℝ) • (∫ η : 𝕋, ⟪(η : 𝔽), F η⟫ • (η : 𝔽) ∂σ) - W)
  let Q := ∫ η : 𝕋, selfAKTheta T η * ⟪W, degreePart 5 2 F η⟫ ∂σ
  2 * Real.sqrt s * Q - Real.sqrt 5 / 3 * V * ⟪W, U⟫

/-- The degree-two terms of (HB) before the derivative adjustment. -/
noncomputable def selfHDTwo (F D : 𝔽 → 𝔽) (z p : ℝ) : ℝ :=
  let x := fun i k => harmonicProj 5 i (fun η : 𝕋 => F η k)
  let X := fun k => harmonicProj 5 2 (fun η : 𝕋 => D η k)
  let j := fun k => harmonicProj 5 2 (fun η : 𝕋 => currentOperator F η k)
  let C := ∑ k, ⟪j k, x 2 k⟫
  let L := (selfModeV 4)⁻¹ • ∑ k, degreeStep 5 3 k (x 4 k)
  selfHBAngular p (Real.sqrt (1 - z ^ 2)) C (x 2) L +
    (selfWRBc + 1.14 * (1 - z ^ 2)) * (∑ k, ‖X k‖ ^ 2)

/-- The unscaled linear moment matrix, with the six angular coordinates as rows. -/
noncomputable def selfHDMatrix (F : 𝔽 → 𝔽) : 𝕄 :=
  Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋, F η i * (η : 𝔽) j ∂σ)

/-- The first angular mode with its cubic before completion of the square. -/
noncomputable def selfHDOne (F D : 𝔽 → 𝔽) (z : ℝ) (T : 𝕄) (odd : Bool) : ℝ :=
  let s := 1 - z ^ 2
  let r := Real.sqrt s
  let V := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
  let M := selfHDMatrix F
  let P := selfAKDiagonal (selfAKSym M) (selfAKSkew M) (selfAKTrace M) z
  let B := fun i => degreePart 5 i F
  let Q := fun i j => ∫ η : 𝕋, selfAKTheta T η * ⟪B i η, B j η⟫ ∂σ
  let x := fun i k => harmonicProj 5 i (fun η : 𝕋 => F η k)
  let A := (selfModeU 1)⁻¹ • ∑ k, degreeStep 5 2 k (x 1 k)
  let L := (selfModeV 3)⁻¹ • ∑ k, degreeStep 5 2 k (x 3 k)
  let N := ∑ k, ‖x 3 k‖ ^ 2
  let C := if odd then 150 * ‖L‖ ^ 2 + 100 * (N - ‖L‖ ^ 2) else 155 * N
  let I := 2 * r * Q 1 3 - Real.sqrt 3 / 2 * V * ⟪A, L⟫
  (selfWRBc + 1.14 * s) * (‖selfHDMatrix D‖ ^ 2 / 6) + P + r * (Q 1 1 + C) + I

end HarmonicMap
