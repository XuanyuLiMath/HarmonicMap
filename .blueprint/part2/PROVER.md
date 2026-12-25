# Rules for provers (binding)

1. Read CONTEXT.md in this folder, then the plan file(s) named in your task. The repository D:/27621/lean/HarmonicMap is READ-ONLY for you: no edits, no `lake build`, no git.
2. All new Lean files go into the one shared folder  C:/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2/lib/P2/  as modules `P2.<Name>` where <Name> is the
   base name of the final file in the plan (final file `HarmonicMap/Analysis/QuadraticLadder.lean` -> `P2/QuadraticLadder.lean`, imported as `public import P2.QuadraticLadder`).
   Files of the repository are imported as usual (`public import HarmonicMap.…`). Edit ONLY the files your task gives you; other provers work in the same folder at the same time.
   If a file you need from another prover is not there yet (no .olean), work on your other lemmas first; if you must go on, put the needed statement with `sorry` in your own
   temporary file `P2/Stub_<Name>.lean`, and replace that import at the end. If two final files have the same base name, add a suffix and say so.
3. Compile ONLY with (Git Bash, tool timeout 600000 ms):   sh /c/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2/lean.sh <Name>
   The script waits for a free slot (at most three Lean processes on this 16 GB machine), compiles, writes P2/<Name>.olean, prints the messages, and ends with [done <Name>]. Never start Lean another way.
   A file that takes more than 60 s must be split; keep files below about 500 lines; put finished lemmas in a finished file so that they are not recompiled; develop the next
   lemma in a small file `P2/Work_<something of yours>.lean` that imports the finished ones, then move it. Delete only your own Work_/Stub_ files when you are done.
4. The target statements are FIXED: no new hypotheses, no axioms, no native_decide, no admit, no set_option maxHeartbeats, no sorry in the end. If a lemma needs more heartbeats, split it. Helper lemmas of the plan
   may be changed as you like as long as the lemmas that OTHER provers use (your task names them) keep their statement. If a target is false, return RESTATEMENT with an exact counterexample.
5. Check every Mathlib and project name with grep before use (Mathlib v4.36.0 in .lake/packages/mathlib). Renamed: `integral_finsetSum`, `continuous_finsetSum`, `ite_eq_left`/`ite_eq_right` (if_pos/if_neg),
   `dite_eq_left`/`dite_eq_right`, `ite_true`, `sum_apply`, `smul_apply`, `add_apply` (root namespace), `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`. The compiler prints the new name of a deprecated lemma.
6. Pitfalls: `Continuous.mul/add/pow` give Pi-form functions, so state integrability with an explicit lambda (`have i : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => …) (sphereMeasure (𝔼 6)) := …`) before `rw [integral_add …]`;
   give `(d := 6)` to general-d lemmas (`Fin 7` against `Fin (6 + 1)`); `rw` and unification on `Lp` blow up: prove in an abstract Hilbert space and instantiate once with a term; `ω` is a reserved token under `open ContDiff`;
   `generalize` atoms before `linear_combination`/`nlinarith`; give `nlinarith` the exact products it needs, or better write the certificate and use `linarith`.
7. Style: `module`, `public import …`, `/-! module doc -/`, `@[expose] public section`, `namespace HarmonicMap`, lines of at most 100 characters, a docstring on every theorem in plain mathematical English
   (no references to plans, provers or conjunct labels like "Q4"; cite main.tex labels or lines), no linter warnings. New definitions go in files whose final place is HarmonicMap/Defs/ (never a name `SixSphere*.lean` there).
8. Edit files with the Edit/Write tools, sed, or the Python of CONTEXT.md; NOT with `python` (a stub that silently does nothing). After an edit check that the file changed.
9. No partial return: finish. At the end compile every file of yours once more in order, check that there is no `sorry` (grep) and print the axioms of the main theorems (a Work_ file with `import P2.<Name>` and `#print axioms`);
   only propext, Classical.choice, Quot.sound are allowed.
10. "PROVEN" means: every file you deliver is free of `sorry` (run `grep -n sorry` on each), imports no Stub_ file, and `#print axioms` of the main theorems shows only propext, Classical.choice, Quot.sound.
    Placeholders, "posited leaves", "recursion points" or "bricks present, not written" are NOT finished work: go on and prove them. If you really cannot finish, return BLOCKED and list exactly the lemmas that are missing.
11. Several provers were interrupted on 2026-12-23. Their files are in lib/P2 (finished ones have a .olean newer than the source; Work_* files contain partial proofs). Always look there first (ls -la, grep '^theorem') and continue from
    what exists; do not rewrite finished lemmas. You may read all Work_ files, and you own those that belong to your task.
12. One Lean run needs about 3.5 GB; never start more than one at a time yourself.
13. (2026-12-24) lean.sh now uses the options of the project, so it prints the style warnings of the final build: deliver files without any warning. Modules that are already installed in the repository are
    one-line forwarders in lib/P2 (for example P2.DegreeCoupling, P2.Isometry, P2.PowerForm): import them as before. Shared new modules: `EvenOddPart` (parity of u, continuity of the even and odd part),
    `ProjectionParity` (projections of the even part, of constants, coordinates of a link), `EvenWeighted`, `LinkScalars`, `CoreEven`. Use them, do not prove these facts again and do not edit them.
14. Do not write planning labels (B7, "group F", "step 3 of the plan", names of provers) in docstrings, section names or comments.
