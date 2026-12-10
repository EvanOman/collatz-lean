# Wave 16A — the 72-circuit gap: corridor of the minimal valley

## Verdict

**`m ≤ 72` is NOT closed unconditionally in this repository.** There is no theorem
`seventy_two_circuits_excluded`. What this wave proves, axiom-clean and inside the single-module
budget, is:

| | before (Waves 9A / 14A) | after (Wave 16A) |
|---|---|---|
| floor for every valley of a nontrivial closed path with ≤ 72 circuits | `4563410944` | **`5000000000`** |
| ceiling for its minimal valley | `2^35` | `2^35` (unchanged) |
| remaining gap | 2.9125 bits (factor 7.529) | **2.7807 bits** (factor 6.872) |
| what is left to close `m = 72` | raw convergence below `2^35`, or one huge determinant | **one closed, decidable statement about a kernel-evaluable checker** |

The residual statement is `CorridorEmpty 5000000000 (2^35)`. It has been checked twice
outside the repository's proof:

* the exact C mirror evaluates the 32 `shard` calls in the hypothesis of
  `seventy_two_of_residual_scan` to `true`, in 0.4 s;
* the Lean kernel itself, out of tree, evaluates to `true` a refinement of those 32 classes
  into 5008 smaller ones, on import-free copies of the checker definitions (55 files, all
  pass; see "Out-of-tree kernel run"). By `shard_sound` and `class_split` these leaves would
  give the hypothesis of `seventy_two_of_residual_corridor`.

Neither of these is a proof inside the repository. The kernel work for the residual window is
about 47 minutes of single-core kernel time (measured) and cannot fit in one module under the 90 s cap; see "What closing
`m = 72` in-repo would take".

## Files

* `Collatz/Wave16/SeventyTwoUnconditional.lean` — checker, soundness, bridge to Wave 14A,
  kernel certificate for `[4563410944, 5000000000)`, reduction theorems.
* `scripts/wave16_16a.c` — exact `unsigned __int128` mirror of the checker (overflow-guarded).
* `scripts/wave16_16a.py` — measurements for both prongs, pure-Python mirror (self-test against
  the C mirror), generator and sync check of the Lean certificate block, shard emitter.

## The two prongs, measured

### Prong 1 — lower the `2^35` ceiling by the reciprocal sum: no room

Wave 14A's log gap for `(K, S) = (397573379, 630138897)` is `59584.58… / 2^49`. With the
count caps, the sorted valleys `v3 … v72` contribute at most `26756 / 2^49`, so
`1/v1 + 1/v2 > 32828 / 2^49`. For `n = v1 ≥ 2^34` this gives `n < 0.998172 · 2^35`; for
`n < 2^34` it gives nothing. The reciprocal sum alone moves the ceiling by 0.19 %
(0.003 bits). Not formalised: the gain does not justify the real-analysis overhead.

### Prong 2 — raise the floor by brute force: about 200× over the module budget

Wave 9A's kernel sieve spends 1956 s on `[1342185472, 4563410944)`. Reaching `2^35` the
same way means 9.25 times that range, about 18,000 s, against a 90 s cap.

### What works instead — the corridor of the minimal valley

Rotate the cycle to its minimal valley `n`. Then

1. `4563410944 ≤ n < 2^35` and `n` is odd;
2. the valleys after `n` are *determined by `n`* (72 circuits follow);
3. each of them is `≥ n`;
4. together with `n` they respect the Wave 14A caps: at most `1, 2, 3, 4, 5, 6, 10` valleys
   below `2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84`.

Almost every `n` violates 3 or 4 within a few circuits: the next valleys would have to climb
through `2^34, 2^35, 2^36, 2^38, 2^42, 2^49` and then four times above `2^49` without ever
falling back. A symbolic checker decides this for whole residue classes at once.

Exact node counts (C mirror, `python3 scripts/wave16_16a.py`, 1.2 s, 29 MB):

| window | class nodes | single-candidate steps | failed classes |
|---|---|---|---|
| `[4563410944, 5000000000)` (in-file) | 217,852 | 306,067 | 0 |
| `[5000000000, 2^35)` (residual) | 13,789,573 | 15,469,749 | 0 |
| `[4563410944, 2^35)` (whole) | 13,910,998 | 15,582,220 | 0 |

Maximal class depth 35, maximal single-candidate trajectory 51 steps, no valley `≥ 2^84` ever
met. **No odd `n < 2^35` survives the corridor** — per the C mirror and per the out-of-tree
kernel run, not per a theorem in this repository.

## The Lean development

### Semantics

* `Arr N y r L` — `y` starts an open circuit path of at least `L` circuits with all valleys
  `≥ N` and at most `r i` valleys below the `i`-th threshold.
* `Fut prev N x r L` — the value `x` lies in the odd run (`prev = true`) or even run
  (`prev = false`) of a circuit ending at a valley `y` with `Arr N y r L`.
* `CorridorEmpty lo hi` — no odd `n ∈ [lo, hi)` has `Fut false n n (allow 1023) 72`, i.e. none
  can be the minimal valley of an admissible 72-circuit path.

### Checker

A class is `n = a + m·j`, `j < cnt`, with current shortcut value `b + s·j`. The slope `s` is
kept odd, so one split of `j` by parity decides the parity of every member's value. State also
carries a ten-bit mask `R` of free valley slots (lower bounds `0, 2^34, 2^35, 2^36, 2^38,
2^42` and four times `2^49`) and the dead threshold `Z` (the lower bound of the lowest free
slot). A class dies when

* a halved value is below `Z` on the whole class (no slot can take the coming valley),
* a halved value is below the candidate on the whole class (both are affine in `j`; the test
  is made at the first or the last member, whichever is decisive for the slopes), or
* a valley arrives and no free slot lies at or below its band.

A class with a single member is finished by `solo`, the plain trajectory of that member.
Everything is written with raw `Nat` primitives and recursors (`Nat.add`, `Nat.div`,
`Nat.ble`, `Nat.land`, `Nat.log2`, `Bool.rec`, `Nat.rec`) so the kernel uses GMP arithmetic.

### Public theorems (all `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`)

| theorem | statement |
|---|---|
| `scan_sound` | a class accepted by `scan` has no member with an admissible future |
| `shard_sound` | `shard lo hi M c = true → ClassEmpty lo hi M c` |
| `class_split` | a class mod `M` is the union of two classes mod `2M` |
| `corridor_of_class` | `ClassEmpty lo hi 2 1 → CorridorEmpty lo hi` |
| `seventy_two_minimal_valley` | a nontrivial closed path with ≤ 72 circuits has a minimal valley `n`, odd, `4563410944 ≤ n < 2^35`, with `Fut false n n (allow 1023) 72` |
| `seventy_two_floor_of_corridor` | `CorridorEmpty 4563410944 N` ⟹ all valleys `≥ N` |
| `seventy_two_of_corridor` | `CorridorEmpty 4563410944 N` and `CorridorEmpty N (2^35)` ⟹ `x = 1` |
| `corridor_floor_certificate` | **`CorridorEmpty 4563410944 5000000000`** (133 kernel leaves) |
| `seventy_two_valley_floor` | **every valley of a nontrivial closed path with ≤ 72 circuits is `≥ 5000000000`** |
| `seventy_two_minimal_valley_window` | the minimal valley lies in `[5000000000, 2^35)` |
| `seventy_two_of_residual_corridor` | `CorridorEmpty 5000000000 (2^35)` ⟹ `x = 1` |
| `seventy_two_of_residual_scan` | `(∀ c < 64, c % 2 = 1 → shard 5000000000 34359738368 64 c = true)` ⟹ `x = 1` |

The last two are **conditional**. Their hypotheses are closed statements; the second is a
finite computation with the checker defined in the same file.

Slot bookkeeping is proved by exhaustion (`SlotStep`, 320 masks × 7 bands, kernel `decide`).
The bridge uses Wave 14A's `seventy_two_exponents_pinned`, `seventy_two_valley_profile` and
`seventy_two_low_valley`, applied to the rotation of the path at its minimal valley.

## Evidence

Command (never `lake build`):

```
systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v \
  lake env lean Collatz/Wave16/SeventyTwoUnconditional.lean
```

| | value |
|---|---|
| exit | 0, no errors, no warnings |
| wall time | **48.0 s** (47.6 s in a second run), both with other jobs active on the machine (load average about 8 of 12 cores); cap 90 s |
| peak RSS | **7,409,988 kB = 7.07 GiB** (cap 8 GiB) |
| of which importing `Collatz.Wave14.ThreeCircuitCouplingAndSeventyTwo` alone | 5.8 s, 6.97 GB |
| `sorry` / `admit` / `axiom` / `native_decide` | none |
| imports | `Collatz.Wave14.ThreeCircuitCouplingAndSeventyTwo` only |
| axioms of all 12 public theorems | ⊆ `[propext, Classical.choice, Quot.sound]` |
| `python3 scripts/ci_audit.py` | only the expected "module not imported in `Collatz.lean`" entry for this file |
| script | `python3 scripts/wave16_16a.py`: 1.2 s, 29 MB, exact integers/rationals, Python–C self-test passes, certificate block in sync |

### Why the in-file band stops at `5000000000`

Measured kernel throughput on this checker: about 100 µs per class node and 52 µs per
single-candidate step (stack sampling shows the kernel's reduction caches, not the
arithmetic, dominate), on one core — declarations are not checked in parallel. The band
`[4563410944, 5000000000)` costs about 34 s of kernel time on top of about 14 s of import
and proof elaboration. The whole window costs about 2850 s (measured, see below). A band up
to `5200000000` also compiles (58.8 s, and 86 s while six other kernel jobs were running);
it was not kept because the margin under the 90 s cap was too thin.

### Out-of-tree kernel run of the residual window

`python3 scripts/wave16_16a.py --emit-shards DIR` writes 55 import-free Lean files. Each
contains a verbatim copy of the checker definitions of the Lean file (`ℕ` spelled `Nat`) and
`decide +kernel` leaves `shard 5000000000 34359738368 M c = true` for an adaptive partition
of the odd residues (5008 leaves in total; the moduli `M` range over powers of two and the
leaves have total density exactly 1/2). Sixty randomly chosen leaves were also recomputed
with the pure-Python mirror, with identical node counts.

Run: six files at a time, each as plain `lean ShardNNN.lean`, under
`systemd-run --user --scope -p MemoryMax=12G`.

| | value |
|---|---|
| files passing (exit 0, no error, no warning) | **55 of 55** |
| leaves kernel-checked | 5008 |
| kernel time summed over files | 2804 s (about 47 minutes; six-way parallel, so somewhat inflated) |
| slowest file | 57.4 s |
| largest peak RSS of a file | 862,748 kB |

An earlier run of the same procedure for the window `[5200000000, 2^35)` (55 files, 5000
leaves) also passed 55 of 55.

This is real kernel evaluation of the same definitions, and it is reproducible, but it is
**not part of the repository's proof**: the copies are textual, and the leaves are not
connected to `seventy_two_of_residual_scan` by a checked proof.

## What closing `m = 72` in-repo would take

No new mathematics; only packaging that the owned-file and 90 s rules of this wave exclude:

1. Move the checker definitions (about 110 lines, core `Nat` only) to an import-free module.
2. Add the 55 shard modules importing only that module (each under 60 s and under 1 GB).
3. Add one assembly module importing the shards and this file: `class_split` reassembles
   the leaves into `CorridorEmpty 5000000000 (2^35)`, and `seventy_two_of_residual_corridor`
   gives the exclusion.

Until that is done the status of `m = 72` is: **reduced to an explicit finite computation,
verified outside the repository, not proved inside it.**

## Not done

* `m = 73` was not examined.
* The reciprocal-sum rule, the valley bulk-kill ("jump") rule and the mod-3 rule were measured
  in an earlier prototype with a different rule set (there the jump rule cut the tree from
  41.3M to 22.0M nodes) but are not in the checker; a factor of two would not change the
  conclusion that the residual window needs many modules.
* The ceiling `2^35` was not lowered.
