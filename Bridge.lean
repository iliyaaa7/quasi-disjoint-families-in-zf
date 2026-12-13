import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
Separate comparison in ordinary Mathlib. This file uses Lean's classical
instances and is never imported into the proof or the submitted statement.
-/
namespace QuasiComparison

theorem infinite_iff_lists (X : Type) :
    Infinite X ↔ ∀ l : List X, ∃ x : X, x ∉ l := by
  classical
  constructor
  · intro inf l
    obtain ⟨x,h⟩ := Infinite.exists_notMem_finset l.toFinset
    exact ⟨x,fun d => h (List.mem_toFinset.mpr d)⟩
  · intro h
    constructor
    intro f
    let _ := Fintype.ofFinite X
    obtain ⟨x,t⟩ := h (Finset.univ : Finset X).toList
    exact t (Finset.mem_toList.mpr (Finset.mem_univ _))

def conclusion (X : Type) : Prop :=
  ¬ ∃ S : Set (Set X), Nonempty (Set X ≃ S) ∧
    ∀ U ∈ S, ∀ V ∈ S, U ≠ V → (U ∩ V).Subsingleton

theorem same_question :
    (∀ (X : Type) [Infinite X], conclusion X) ↔
    ((∀ P : Prop, P ∨ ¬P) → ∀ X : Type, (∀ l : List X, ∃ x : X, x ∉ l) → conclusion X) := by
  constructor
  · intro h _ X inf
    exact @h X ((infinite_iff_lists X).mpr inf)
  · intro h X inf
    exact h Classical.em X ((infinite_iff_lists X).mp inf)

#print axioms same_question
end QuasiComparison
