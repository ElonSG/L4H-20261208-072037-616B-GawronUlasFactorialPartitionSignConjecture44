-- trureturing-ref: facf4a9e05012045054d727ea2b68b6ed734bfa9
import Target
import D5.S1.Recurrence.Partitions.GawronUlasFactorialSignConjecture

open D5.S1.Recurrence.Partitions.GawronUlasFactorialSignConjecture in
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  have count_eq (A : Set ℕ) (i n : ℕ) :
      c A i n = Nat.card {p : Nat.Partition n //
        (∀ a ∈ p.parts, a ∈ A) ∧ p.parts.card = i} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  intro h
  apply result
  simpa only [wishpool_target_prop, claim, U, S, count_eq] using h
