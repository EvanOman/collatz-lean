import Collatz.Wave22.Krasikov13Core

/-!
# Wave 22A — Krasikov–Lagarias `k = 13` (`α = 43 / 50 = 0.86`) Dual-LP Shard 30

Pure-kernel verification of half `A` of subtree `sub13_2_2_0` (`972` packed leaves = `26244` residue
classes modulo `3^13 = 1,594,323`, with `a ≡ 8 (mod 27)`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

namespace Collatz.Wave22.Krasikov13Shards

open Collatz.Wave22.Krasikov13Core

/-- Kernel-verified dual-LP check on half `A` of `sub13_2_2_0`. -/
theorem ok13A_2_2_0 : checkTreeHalfA13 getChunk13 sub13_2_2_0 8 27 = true := by
  decide +kernel

end Collatz.Wave22.Krasikov13Shards
