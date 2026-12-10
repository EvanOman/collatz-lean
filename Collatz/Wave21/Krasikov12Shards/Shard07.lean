import Collatz.Wave21.Krasikov12Core

/-!
# Wave 21A — Krasikov–Lagarias `k = 12` (`α = 17 / 20 = 0.85`) Dual-LP Shard 07

Pure-kernel verification of subtree `sub12_1_2_1` (`729` packed leaves = `19,683` residue
classes modulo `3^12 = 531,441`, with `a ≡ 16 (mod 27)`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Collatz.Wave21.Krasikov12Shards

open Collatz.Wave21.Krasikov12Core

/-- Kernel-verified dual-LP check on all `19,683` classes `a ≡ 16 (mod 27)` modulo `3^12`. -/
theorem ok12_1_2_1 : checkTreeOf12 getChunk12 sub12_1_2_1 16 27 = true := by
  decide +kernel

end Collatz.Wave21.Krasikov12Shards
