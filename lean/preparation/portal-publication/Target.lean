import Mathlib

def wishpool_target_prop : Prop := (
let c (A : Set ℕ) (i n : ℕ) : ℕ :=
  Nat.card {p : Nat.Partition n // (∀ a ∈ p.parts, a ∈ A) ∧ p.parts.card = i}
let S (A : Set ℕ) (k n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (i : ℤ) ^ k * (c A i n : ℤ)
let U (m : ℕ) : Set ℕ := {a | ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ a = i.factorial}
∀ m : ℕ, 2 ≤ m →
  (∀ k : ℕ, k ≤ m - 2 → ∃ N : ℕ, ∀ n ≥ N, 0 ≤ (-1 : ℤ) ^ ((n + 1) / 2) * S (U m) k n) ∧
  (∀ k : ℕ, m - 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N, 0 ≤ (-1 : ℤ) ^ n * S (U m) k n)
)
