import Mathlib.SetTheory.Cardinal.Arithmetic
import Core198950

/-!
Classical Lean instantiation. The use of WellOrderingRel here is specific to
the ambient Lean corollary. The paper gives the ZF instantiation separately.
-/
namespace Quasi

theorem clipExists {X : Type} (s : Set X) :
    ∃ t : Code X, (∀ x, x ∈ t.val → x ∈ s) ∧
    (t.val = s ∨ ∃ a ∈ t.val, ∃ b ∈ t.val, a ≠ b) := by
  by_cases h : Sparse s
  · exact ⟨⟨s,h⟩,fun _ hx => hx,Or.inl rfl⟩
  unfold Sparse at h
  push Not at h
  obtain ⟨a,ha,b,hb,ne,_⟩ := h
  have sp : Sparse ({a,b} : Set X) := by
    intro x hx y hy hxy z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy hz
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> grind
  exact ⟨⟨{a,b},sp⟩,by simp [ha,hb],Or.inr ⟨a,by simp,b,by simp,ne⟩⟩

noncomputable def mkCut (X : Type) : Cut X where
  take s := (clipExists s).choose
  sub s := (clipExists s).choose_spec.1
  full s := (clipExists s).choose_spec.2

theorem smallFinite {X : Type} (s : Code X) : s.val.Finite := by
  by_cases h : s.val.Subsingleton
  · exact h.finite
  obtain ⟨a,ha,b,hb,hne⟩ := Set.not_subsingleton_iff.mp h
  exact ((Set.finite_singleton b).insert a).subset (fun c hc =>
    Set.mem_insert_iff.mpr (s.property a ha b hb hne c hc))

theorem missing {X : Type} (h : Three X) (f : Code X → Set X) :
    ∃ D : Set X, ∀ c, D ≠ f c := by
  classical
  by_contra hn
  push Not at hn
  choose g hg using hn
  have gi : Function.Injective g := by
    intro A B e
    exact (hg A).trans ((congrArg f e).trans (hg B).symm)
  cases finite_or_infinite X with
  | inl hf =>
    let u := fun A => (g A).val
    have hi : Function.Injective u := fun _ _ e => gi (Subtype.ext e)
    obtain ⟨A,hA⟩ := Finite.surjective_of_injective hi Set.univ
    have sp : Sparse (Set.univ : Set X) := hA ▸ (show Sparse (u A) from (g A).property)
    obtain ⟨a,b,c,ab,ac,bc⟩ := h
    exact (sp a trivial b trivial ab c trivial).elim (Ne.symm ac) (Ne.symm bc)
  | inr hi =>
    obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_finset_of_infinite X)
    apply Function.cantor_injective (fun A => e (smallFinite (g A)).toFinset)
    intro A B hab
    apply gi
    apply Subtype.ext
    simpa only [Set.Finite.coe_toFinset] using
      congrArg (fun t : Finset X => (t : Set X)) (e.injective hab)

noncomputable def mkTools (W : Type) : Toolbox W where
  trim S := mkCut S
  escape _ h f := (missing h f).choose
  misses _ h f := (missing h f).choose_spec

theorem noFamily (X : Type) [Infinite X] (F : Set X → Set X)
    (inj : Function.Injective F) (thin : ThinFamily F) : False := by
  classical
  obtain ⟨a,b,ab⟩ := exists_pair_ne X
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset ({a,b} : Finset X)
  simp at hc
  have three : Three X := ⟨a,b,c,ab,Ne.symm hc.1,Ne.symm hc.2⟩
  let I := Set (Set X)
  apply obstruction Classical.em F inj thin three (WellOrderingRel (α := I))
    IsWellFounded.wf _ Function.cantor_injective (mkCut I) (mkTools _)
  intro i j
  exact or_left_comm.mp (trichotomous_of WellOrderingRel i j)

/-- The family formulation of the original question in the Lean universe. -/
theorem noEquinumerousFamily (X : Type) [Infinite X] :
    ¬ ∃ S : Set (Set X), Nonempty (Set X ≃ S) ∧
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Subsingleton := by
  rintro ⟨S,⟨e⟩,h⟩
  apply noFamily X (fun A => (e A).val) (fun _ _ h' => e.injective (Subtype.ext h'))
  intro A B x y xa ya xb yb ne
  apply e.injective
  apply Subtype.ext
  by_contra hn
  exact ne (h _ (e A).property _ (e B).property hn ⟨xa,xb⟩ ⟨ya,yb⟩)

#print axioms noEquinumerousFamily
end Quasi
