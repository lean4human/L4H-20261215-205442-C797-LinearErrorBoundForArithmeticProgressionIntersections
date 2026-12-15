import Mathlib

/-!
The family predicate and extremal cardinality follow Formal Conjectures,
ErdosProblems/272.lean, licensed under Apache-2.0.
-/

def erdos272IsArithInterSet (n : ℕ) (family : Finset (Finset ℕ)) : Prop :=
  family ⊆ (Finset.Icc 1 n).powerset ∧
    (SetLike.coe family).Pairwise fun A B ↦
      ∃ l > 0, (SetLike.coe (A ∩ B)).IsAPOfLength l

noncomputable def erdos272MaxArithInterCard (n : ℕ) : ℕ :=
  sSup {family.card | (family : Finset (Finset ℕ)) (_ : erdos272IsArithInterSet n family)}

def wishpool_target_prop : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n →
      (erdos272MaxArithInterCard n : ℝ) ≤ (n : ℝ) ^ 2 / 2 + C * (n : ℝ)
