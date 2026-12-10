import Collatz.Wave21.Krasikov12Core

/-!
# Wave 21A — Krasikov–Lagarias `k = 12` (`α = 17 / 20 = 0.85`) Dual-LP Shard 01

Pure-kernel verification of subtree `sub12_1_0_1` (`729` packed leaves = `19,683` residue
classes modulo `3^12 = 531,441`, with `a ≡ 10 (mod 27)`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Collatz.Wave21.Krasikov12Shards

open Collatz.Wave21.Krasikov12Core

/-- Kernel-verified dual-LP check on all `19,683` classes `a ≡ 10 (mod 27)` modulo `3^12`. -/
theorem ok12_1_0_1 : checkTreeOf12 getChunk12 sub12_1_0_1 10 27 = true := by
  decide +kernel

end Collatz.Wave21.Krasikov12Shards
