import Collatz.Wave22.Krasikov13Core

/-!
# Wave 22A — Krasikov–Lagarias `k = 13` (`α = 43 / 50 = 0.86`) Dual-LP Shard 09

Pure-kernel verification of half `B` of subtree `sub13_1_1_1` (`1215` packed leaves = `32805` residue
classes modulo `3^13 = 1,594,323`, with `a ≡ 13 (mod 27)`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

namespace Collatz.Wave22.Krasikov13Shards

open Collatz.Wave22.Krasikov13Core

/-- Kernel-verified dual-LP check on half `B` of `sub13_1_1_1`. -/
theorem ok13B_1_1_1 : checkTreeHalfB13 getChunk13 sub13_1_1_1 13 27 = true := by
  decide +kernel

end Collatz.Wave22.Krasikov13Shards
