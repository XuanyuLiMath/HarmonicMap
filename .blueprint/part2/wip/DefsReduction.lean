module

public import P2.Reduction

/-!
# The elementary relations and the test of the reduced comparison (II.4)

Deduplication shim for the P2 staging build. Two provers independently produced the file
`HarmonicMap/Defs/Reduction.lean` (the `SixHarmonics.Coupled` structure and the `reductionParams`,
`reductionTest` definitions of plan II.4 §3), one as `P2.Reduction` and one as `P2.DefsReduction`,
with identical content. Importing both declares `HarmonicMap.SixHarmonics.Coupled` twice. This module
re-exports `P2.Reduction` so that `P2.CoupledScalars` (which imports `P2.DefsReduction`) and
`P2.ReductionCoeffs` (which imports `P2.Reduction`) share a single source of truth. On promotion both
become `HarmonicMap.Defs.Reduction`.
-/
