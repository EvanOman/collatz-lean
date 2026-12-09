namespace Collatz

/-- One step of the standard Collatz map on `Nat`. -/
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `k`-fold iteration of the standard Collatz map. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (step n)

/-- Canonical Collatz conjecture: every positive natural number reaches `1`. -/
def Conjecture : Prop :=
  ∀ n : Nat, 0 < n → ∃ k : Nat, iter k n = 1

end Collatz
