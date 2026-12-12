# Tube Universe: audit of the Lean proof and note v3 (11 December 2026, late evening)

Reviewer: Claude (Fable 5.2). Inputs: TubeUniverseReversals.lean, Tube_Universe_Lean_Verified.zip (README, Audit.lean, verify.py, check_table.py, lean-audit.txt, v2_reference with simulator, data and plans) and Tube_Universe_Reversal_Bound_v3.pdf. Follows claude/tube-universe-reversal-bound-review-2026-12-11.md.

Brief from Michael: audit discrepancies between the formal statements and the intended scientific claims; challenge the two-wall switching criterion, the sharpness constructions and the attribution of prior work; identify what is still overstated.

## Verdict

The Lean file compiles and proves what its statements say. The statements match the mathematics claimed. The discrepancies are at the edges: places where the note says more than the Lean file, one place where the Lean statement is wider than the model allows, and the wording around prior work, independence and scope.

## Reproduced here

- `python3 verify.py --fetch` from an empty cache: Lean 4.19.0 (commit 6caaee842e94), mathlib commit c44e0c8ee63c (tag v4.19.0), 1,410 prebuilt mathlib modules fetched, source compiled with warnings as errors, Audit.lean passed. PASS, 26 declarations, axioms propext, Classical.choice and Quot.sound only. File hashes equal those in lean-audit.txt. The README says this route had not been exercised; it now has. Mathlib's own modules were taken from its prebuilt cache, not rebuilt.
- Tamper tests: Audit.lean with the submitted bound tightened to 2k - 4 fails to compile; Audit.lean with changed definitions fails to compile.
- check_table.py: 6,108 samples, 0 disagreements. paired_test.py and stress_test.py rerun in a copy: comparisons.csv, results.json and stress_results.json byte-identical to the supplied files. All 23 package hashes verify.
- By reading the code: the simulator's allocator is the Lean law (wall holds max(floor, capacity x level), bath linear in level with a constant offset), and the passive tension 1 + 4/9 - c^2/2 is strictly decreasing in density.

## Formal statements against claims

1. No single theorem for the headline sentence ("A pulls harder first; B takes over at 44.77% withdrawal"). It is assembled by hand from mixed_control, mixed_withdrawal and readout_iff. Reviewer's composition `mixed_headline` (ClaudeChecks.lean, delivered in chat) compiles with warnings as errors and standard axioms: for matched supplies (1 - f) x capacity and any strictly decreasing T, T(zB) < T(zA) iff f < switchFraction w and zB < 9/10; T(zA) < T(zB) iff switchFraction w < f and 1/10 < zB. The start and end of each lead in withdrawal terms (10.0% and 77.6%; 20.7% and 79.8%) are in check_table.py only.
2. Agreement of crossing counts on the density and cumulative-length axes is not in Lean. Lean proves the ceiling (alternating leads at most the number of distinct interior slopes). The agreement is numerical only (57,344 pairs in stress_test.py; 210,000 in the reviewer's earlier test). The README's prior-work paragraph reads as if "the present proof" covered it.
3. "Independent statement checks": Audit.lean restates three statements in a second namespace and proves them by applying the main theorems. It was written by the author of the proofs, and Neon's original file is not in the package, so the copy cannot be compared. Three of the 26 audited statements came from someone other than the prover.
4. k in Lean is the number of walls in the sum. The claim in terms of changed walls needs unchanged walls moved into the background; immediate, not stated.
5. Sharpness is proved for two length families: all lengths 1, and one wall of length 1 with the rest of length 2. The README says so. The network's own lengths (a, b, ..., b) reach 2k - 3 for k = 2 to 6 numerically, by the note's construction; not formal.
6. Table column "5 walls" cannot occur in the five-wall network, since one wall must stay passive for the reading. Largest case there: the short wall and three long walls, ceiling 5; three long walls, ceiling 1.

## Two-wall criterion

- Exact as stated. 60,000 exact rational cases with 0 < u < v: switching window, both never-weaker conditions, sign intervals and switch location, no failure. For u > v the same two ratios apply in the other order (30,000 cases); for u = v no switch occurs (20,000 cases). The hypothesis is stated in the note.
- Challenge: the theorem ranges over all real densities and puts no cap on a minimum. With the December amounts and x alone shortened, A's minimum on x is (u + d)/x and passes the initial density at x = 0.6588 (34.1% shortening). Only the part 0.659 <= q < 0.831 of the printed switching window (36% of its width) is reachable by shortening x within the model's unit range. Below that, the preparations no longer tie at high supply (x = 0.5: A holds 0.159 more than B at the initial density), which contradicts page 1's tie at high supply and removes the common zero of withdrawal. The sentence about leaving the interval "at its other end" is true for lengthening y (beyond +183%) and not for shortening x (it would need -64.7%, a minimum 1.87 times the initial density). Lengthening y keeps every minimum admissible across the whole window.
- Fix: add the conditions (u + d)/x <= 1 and (v + d)/y <= 1 to the page 2 statement, or draw the strip for y varying and say so.

## Prior work

- Jewitt (June 2004, Nuffield College): Lemma 1 is on page 8 (two automatic summaries agree). It states that integrated distribution functions and integrated quantile functions cross the same number of times. The file is an unpublished draft with unfilled reference placeholders. Jewitt presents the lemma as an extension of Atkinson's theorem and traces the relation to Hardy, Littlewood and Polya. The proof assumes differentiability and so does not cover distributions with atoms, which is the present case. No bound in terms of the number of atoms appears.
- Gushchin and Borzykh (2017): Theorem 3 is the conjugacy of the two functions; Theorem 5 characterises convex order and is described there as well known. Nothing in the paper counts crossings. v3's one-line description is accurate.
- Neither source contains 2k - 3, k - 2 or N. No literature search for those bounds has been done by anyone on this project. The README's "no priority claim" is the right sentence. The reviewer's earlier advice (v2 review: describe the note as applying known results) went further than the sources support: the ordering framework is classical; the finite bounds were not found in the two sources.
- Credit lines differ in three places (PDF, README, Lean header). "Identified prior work" (PDF) overstates Claude's part: both references were in v2 before the review; Claude checked the pointers through automatic summaries and supplied the convex-order reading. "Literature lead" (README) is closer. The allocator credit matches the docstring of material_v3 (Claude, 31 October 2026).

## Still overstated

1. "Lean Verified" as the package name. Lean covers 26 mathematical statements. It does not cover the simulator, the charted tension values, the lead start and end points, the model as physics or the literature. The README says this; the name and the PDF do not.
2. v3 dropped v2's sentence that the calculation gives no evidence for a cosmological interpretation. "Physical validation remains open" reads as more. The README's sentence (no claim that the predictions distinguish Tube Universe from ordinary shared-reservoir models) belongs on the PDF.
3. "Simulations test the equations" (PDF page 3). The simulator implements the same law, so agreement is a consistency check, as prediction.md already says.
4. "Independent" for the three statement checks.
5. "Identified prior work", and "Jewitt's Lemma 1 gives the crossing-count relation" without saying unpublished and smooth case.
6. The page 2 strip and the "other end" sentence, as above.
7. The "5 walls" column.

## Files

ClaudeChecks.lean (reviewer's composed theorem), delivered in chat.
