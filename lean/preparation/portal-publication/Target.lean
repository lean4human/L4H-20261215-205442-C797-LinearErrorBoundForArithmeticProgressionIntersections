import Mathlib

def erdos272NonemptyArithmeticProgression (S : Finset ℕ) : Prop :=
  ∃ a d length : ℕ, 0 < d ∧ 0 < length ∧
    S = (Finset.range length).image (fun j => a + j * d)

def wishpool_target_prop : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n →
      ∀ F : Finset (Finset ℕ),
        (∀ A ∈ F, A ⊆ Finset.Icc 1 n) →
        (∀ A ∈ F, ∀ B ∈ F, A ≠ B → erdos272NonemptyArithmeticProgression (A ∩ B)) →
        (F.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 + C * (n : ℝ)
