import Collatz.Wave22.Krasikov13Core

/-!
# Wave 22A — Krasikov–Lagarias `k = 13` (`α = 43 / 50 = 0.86`) Dual-LP Shard 23

Pure-kernel verification of half `B` of subtree `sub13_2_0_2` (`1215` packed leaves = `32805` residue
classes modulo `3^13 = 1,594,323`, with `a ≡ 20 (mod 27)`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

namespace Collatz.Wave22.Krasikov13Shards

open Collatz.Wave22.Krasikov13Core

/-- Kernel-verified dual-LP check on half `B` of `sub13_2_0_2`. -/
theorem ok13B_2_0_2 : checkTreeHalfB13 getChunk13 sub13_2_0_2 20 27 = true := by
  decide +kernel

end Collatz.Wave22.Krasikov13Shards
