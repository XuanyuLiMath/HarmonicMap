# Unfinished pieces of Part II (state of 2026-12-25)

Scratch files of the five chapter lemmas that are still `sorry`. They are NOT checked: a file may have errors or `sorry`. Module prefix `P2`; the imports `P2.X` of installed modules are found with
`../tools/fin.json` (scratch name -> final path below `HarmonicMap/`). The scripts in `../tools/` contain absolute paths of the old scratch folder.

- II.B.3, only (E.PE) = `series_current_le` (statement in `Stub_SeriesCurrent`): files `Work_e*` (last ones `Work_e5h`, the current Bessel inequality was next). Assembly: `../ExteriorProducts.lean`.
- II.C.1, only the reverse Hoelder inequality `lengthChi_le` (statement in `LengthComparison`): `Work_lc3` has proofs of `lengthGamma_pos`, `lengthNu_le_sqrt`, `lengthNuDiag_le`. Assembly: `../InverseMoments.lean`.
- II.B.2: `Work_cc*` (spectral identities, odd tail), `Work_C9` (cubic mass), `Work_dd*` (cubic coupling), `Work_ee*` (`third_harmonic_core`). Statements in `Stub_CubicCoupling` and `Stub_LastInputs`.
- II.6: `Work_f*` (last ones `Work_f9`, `Work_f9scalar`), on `../SevenScalar.lean`, `../DegreeGap.lean`, `../MeanOfHeight.lean`.
- II.D: complete in `../LastTests.lean` up to the statements of II.B.2 above.
