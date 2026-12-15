import Mathlib.Data.Set.Subsingleton

/-!
# Quasi-disjoint subsets of an infinite set
Source: Dominic van der Zypen, https://mathoverflow.net/questions/198950
Credit: @iliyaaa7

We give the negative answer as a classical set-theoretic assertion.
Excluded middle is explicit so that the proof can be audited independently
of Lean's derivation of classical logic from choice. In ZF an infinite set
is one that no finite list exhausts. This includes Dedekind-finite infinite
sets. Equinumerosity means a bijection. The last condition says that
distinct members meet in at most one point. This is an object-level
statement, not a definition of consistency for a formal calculus.
-/
namespace OMA.S_mo_198950

theorem main : (∀ P : Prop, P ∨ ¬P) → ∀ (X : Type),
    (∀ l : List X, ∃ x : X, x ∉ l) →
    ¬ ∃ S : Set (Set X), Nonempty (Set X ≃ S) ∧
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Subsingleton := by
  sorry

end OMA.S_mo_198950
