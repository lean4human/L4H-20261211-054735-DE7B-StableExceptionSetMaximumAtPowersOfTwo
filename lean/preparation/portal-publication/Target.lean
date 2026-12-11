import Mathlib

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ B : Set ℕ,
      B.Finite ∧
      (∃ J : ℕ, 1 ≤ J ∧ ∀ j : ℕ, J ≤ j →
        B = {s : ℕ | 0 < s ∧
          ¬ (∃ f : Fin j → ℕ, (∀ i, 0 < f i) ∧
            j + s = Finset.sum Finset.univ (fun i : Fin j => f i ^ (2 ^ k)))}) ∧
      ∃ a : ℕ, IsGreatest B a ∧ a = 2 * B.ncard - 1
