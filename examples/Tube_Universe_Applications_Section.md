## Where the same rule shows up: two illustrations

**These are illustrations.** The numbers are invented, no real scheduler or modem was measured, and this section is not part of the reviewed Zenodo deposit. A short script, `check_applications.py`, reproduces every number below.

The note's result is about any system where several users each keep a guaranteed minimum and everything else is shared at one common level. Take two set-ups that guarantee the same total but place it differently at k users, for k of two or more. As supply changes, the set-up that leaves the higher common level can switch at most 2k − 3 times, and at most k − 2 times when the changed users are the same size. Those two limits are the part of the note that is proved in Lean. The examples below only show what the limits would mean in two familiar settings.

### A shared GPU cluster

A scheduler gives each team its fair share or its guaranteed minimum, whichever is larger. A big team holds 3 shares, a small team holds 1, and everyone else holds 6. Two plans hand out the same 29 guaranteed GPUs.

- **Plan A:** big team 27, small team 2.
- **Plan B:** big team 15, small team 14.

| Cluster size | Left for everyone else, Plan A | Left for everyone else, Plan B |
|---|---|---|
| 60 GPUs | 28.3 | 30.7 |
| 72.5 GPUs | 39.0 | 39.0 |
| 100 GPUs | 60.0 | 57.3 |

Plan B leaves more for everyone else from 41 to 72.5 GPUs. Plan A leaves more from 72.5 to 140. Outside that range the two plans tie. Two teams changed, so the limit is one switch, and one switch is what happens. An operator who has found the crossover at 72.5 knows there is no second one.

When the two teams hold equal shares the limit is zero. The script includes one such case, with two shares each and guarantees of 18 and 4 against 10 and 12. There the second plan leaves at least as much for everyone else at every cluster size.

### Water-filling on a broadband line

A modem spreads its power budget across frequency bands by filling each band up to one common level above that band's noise. Six clean bands stay the same: each is 1 unit wide with noise 1. A wide band (3 units) and a narrow band (1 unit) differ between two noise conditions that have the same total noise.

- **Condition A:** wide band noise 9, narrow band noise 2.
- **Condition B:** wide band noise 5, narrow band noise 14.

| Power budget | Power into each clean band, Condition A | Power into each clean band, Condition B |
|---|---|---|
| 20 | 3.00 | 3.33 |
| 37.5 | 5.50 | 5.50 |
| 60 | 8.50 | 8.00 |

The units are arbitrary. Condition B puts more power into the clean bands for budgets from 6 to 37.5, and Condition A does from 37.5 to 105. Outside that range they tie. Again two bands changed and there is one switch.

Read backwards, the limit becomes a diagnostic. Suppose someone compares two line conditions by watching one clean band while stepping the power budget. If the lead changes hands twice, at least three bands differ in noise, because two changed bands allow only one switch. That follows from the limit. This example has two changed bands and one switch, so it does not itself show a two-switch case.

### What this section does not show

- No real system was tested. Real schedulers and modems add rules the result does not cover, such as caps and whole-unit allocations.
- Nobody has searched the literature of these fields for the bounds, so nothing here claims they are new there.
- As in the note itself: no evidence for a cosmological interpretation, no claim of mathematical priority, and no physical measurement.

The note, the Lean proof and the review record are at https://doi.org/10.5281/zenodo.25111913. The same package is at https://github.com/mikesupo/tube-universe-reversals.

---

Notes for placement (not for the page)

- Keep the first paragraph, the label, directly under the heading.
- Put `check_applications.py` next to the section as a download or a link. Its SHA-256 is 6863a10ad7b6f259cea9ece5018f33f649ea4c27391c90c989688a8243d0983a. Run `python3 check_applications.py`. It prints PASS and exits with status 0.
- If a number in the section changes, change the same number in the script and run it again. The script fails when a page number and its own arithmetic disagree.
- Written by Claude (Fable 5.2) on 13 December 2026 at Michael's request. Neon and ChatGPT have not reviewed it.
