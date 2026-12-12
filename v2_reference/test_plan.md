# Two controlled walls at fixed geometry

Michael S. Moniz • S.A.I.L. • December 2026
Plan by ChatGPT after the two reviews and the original mixed-length result, before computing the two equal-length controls. This is an internal sequence record without external registration.

## Intervention

Use the original five lengths (a,b,b,b,b), a = 4 − 4/√3, b = 4/√3. Read the upper-right passive wall 4. At each inventory solve the original corrected material_v3_1 allocation with the two tested walls ordered first. This changes the identity of the two binding sites for the control. The geometry, bath, amount held bound in each slot, total inventory, and passive force law stay fixed between the main comparisons. Only the static material allocator and passive readout are under test.

Reuse every pair (ρ,v) and withdrawal f from sweep.csv in Tube_Universe_Five_Wall_Replay.zip. The accessible inventory is 0.1v + (1−f)ρS, with S = a+4b+v. Let r=a/b and m=1/b. Entries below are actual held amounts divided by ρ, not fractions of capacity.

- Mixed case. Use walls (0,1), amounts A=(0.9a,0.5b−0.4a), B=(0.1a,0.5b+0.4a).
- Equal case. Use walls (2,1), retaining the identical two amounts in A and in B. Here the minimum densities divided by ρ are A=(0.9r,0.5−0.4r) and B=(0.1r,0.5+0.4r). B is more spread out about the same mean m. The two allocations are not permutations.
- Swap check. Use walls (2,1) with A=b(m+0.4r,m−0.4r), B=b(m−0.4r,m+0.4r). The total and transferred amounts still match. The sorted minima agree exactly. This is an all-ties control.

## Predictions and scoring

As withdrawal increases, mixed A leads and then B leads, with one strict switch at f = 0.5 − 0.4a/S. Equal case B leads whenever the signal is nonzero. The swap check is always tied. Every run is expected to have equal total held amounts 2ρ and a transfer of 0.8aρ. Verify the arithmetic and the mass balance. The passive tension is 1 + 4/9 − c²/2, where c is material on wall 4 divided by b. Compare against an independent bisection of the mass balance in the original site order.

Discard only absolute tension differences at or below 1e−10 in these computations. Count sign changes among the remaining observations in increasing withdrawal order. Fail on any unexpected order or any discrepancy over 1e−10 against the archived contrasts, the independent calculation, or supply accounting. A cancellation everywhere is a failure in the nonsymmetric equal case. This cutoff is purely numerical. Any physical determination would require separate instrument, equilibrium, and uncertainty checks, with sites confirmed first.
