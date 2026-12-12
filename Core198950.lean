import Mathlib.Data.Set.Basic

/-!
The obstruction argument uses excluded middle as an explicit input.
The paper constructs the well-ordered index and coding operations in ZF.
No point is selected from each class of a partition.
-/
namespace Quasi
variable {X : Type}

def Sparse (s : Set X) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ c ∈ s, c = a ∨ c = b

abbrev Code (X : Type) := {s : Set X // Sparse s}

structure Cut (X : Type) where
  take : Set X → Code X
  sub : ∀ s x, x ∈ (take s).val → x ∈ s
  full : ∀ s, (take s).val = s ∨
    ∃ a ∈ (take s).val, ∃ b ∈ (take s).val, a ≠ b

def Three (X : Type) : Prop := ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c

def ThinFamily (F : Set X → Set X) : Prop :=
  ∀ A B x y, x ∈ F A → y ∈ F A → x ∈ F B → y ∈ F B → x ≠ y → A = B

theorem separate {Y : Type} (cut : Cut X) (f : Y → Set X) (a b : Y)
    (h : ∀ x y, x ∈ f a → y ∈ f a → x ∈ f b → y ∈ f b → x ≠ y → False)
    (e : cut.take (f a) = cut.take (f b)) : f a = f b := by
  have no : ¬ ∃ x ∈ (cut.take (f a)).val, ∃ y ∈ (cut.take (f a)).val, x ≠ y := by
    rintro ⟨x,hx,y,hy,ne⟩
    apply h x y (cut.sub _ _ hx) (cut.sub _ _ hy) _ _ ne
    · rw [e] at hx
      exact cut.sub _ _ hx
    · rw [e] at hy
      exact cut.sub _ _ hy
  have ha := (cut.full (f a)).resolve_right no
  rw [e] at ha no
  exact ha.symm.trans ((cut.full (f b)).resolve_right no)

/-- Diagonal escape on any carrier admitting an injection of its codes.
The relation-based definition needs no inverse function. -/
theorem diagonal {C : Type} (j : Code C → C) (hj : Function.Injective j)
    (f : Code C → Set C) :
    ∀ c, {i | ∃ t, j t = i ∧ i ∉ f t} ≠ f c := by
  intro c he
  have out : j c ∉ f c := by
    intro inside
    have mem : j c ∈ {i | ∃ t, j t = i ∧ i ∉ f t} := by rw [he]; exact inside
    obtain ⟨t,ht,hn⟩ := mem
    rw [hj ht] at hn
    exact hn inside
  apply out
  rw [← he]
  exact ⟨c,rfl,out⟩

/-- Uniform operations on suborders of a fixed well-orderable tag type. -/
structure Toolbox (W : Type) where
  trim : ∀ S : Set W, Cut S
  escape : ∀ S : Set W, Three S → (Code S → Set S) → Set S
  misses : ∀ S h f c, escape S h f ≠ f c

def saturated {C : Type} (p : X → C) (s : Set X) : Prop :=
  ∀ x y, p x = p y → x ∈ s → y ∈ s

/-- The decoder collects the unique input of each realized saturated code. -/
def split (em : ∀ P : Prop, P ∨ ¬P) {W : Type} (tools : Toolbox W) (F : Set X → Set X)
    (inj : Function.Injective F) (thin : ThinFamily F)
    (S : Set W) (three : Three S) (p : X → S) (onto : Function.Surjective p) :
    {A : Set X // ¬ saturated p (F A)} := by
  let lift := fun A : Set S => {x | p x ∈ A}
  let T := fun A : Set S => p '' F (lift A)
  let tag := fun A => (tools.trim S).take (T A)
  let good := fun A => saturated p (F (lift A))
  have uniq (A B : Set S) (ga : good A) (gb : good B) (e : tag A = tag B) : A = B := by
    rcases em (A = B) with dummy|dummy
    · exact dummy
    have back (V : Set S) (gv : good V) (x : X) (h : p x ∈ T V) : x ∈ F (lift V) := by
      obtain ⟨z,hz,ez⟩ := h
      exact gv z x ez hz
    have extLift (h : lift A = lift B) : A = B := by
      apply Set.ext
      intro i
      obtain ⟨x,rfl⟩ := onto i
      change x ∈ lift A ↔ x ∈ lift B
      rw [h]
    have ht : T A = T B := by
      apply separate (tools.trim S) T A B _ e
      intro i j ai aj bi bj ne
      obtain ⟨x,rfl⟩ := onto i
      obtain ⟨y,rfl⟩ := onto j
      have hab := thin _ _ x y (back A ga x ai) (back A ga y aj)
        (back B gb x bi) (back B gb y bj) (fun h => ne (congrArg p h))
      exact dummy (extLift hab)
    apply extLift
    apply inj
    apply Set.ext
    intro x
    exact ⟨fun hx => back B gb x (ht ▸ (show p x ∈ T A from ⟨x,hx,rfl⟩)),
      fun hx => back A ga x (ht.symm ▸ (show p x ∈ T B from ⟨x,hx,rfl⟩))⟩
  let decode := fun c : Code S => {i | ∃ A, good A ∧ tag A = c ∧ i ∈ A}
  let D := tools.escape S three decode
  refine ⟨lift D, fun gd => tools.misses S three decode (tag D) ?_⟩
  apply Set.ext
  intro i
  constructor
  · exact fun hi => ⟨D,gd,rfl,hi⟩
  · rintro ⟨A,ga,e,hi⟩
    rw [uniq A D ga gd e] at hi
    exact hi

abbrev Tags (I : Type) := Prop × Prop × Code I

/-- For the ZF interpretation take I to be the Hartogs ordinal of the power set.
The recursion produces inputs whose images split the previous partition. -/
theorem obstruction (em : ∀ P : Prop, P ∨ ¬P) (F : Set X → Set X)
    (inj : Function.Injective F) (thin : ThinFamily F) (three : Three X)
    {I : Type} (r : I → I → Prop) (wf : WellFounded r)
    (cmp : ∀ i j, i = j ∨ r i j ∨ r j i)
    (bound : ∀ g : I → Set X, Function.Injective g → False)
    (cut : Cut I) (tools : Toolbox (Tags I)) : False := by
  obtain ⟨a,b,c,ab,ac,bc⟩ := three
  let stage := fun (i : I) (prev : ∀ j, r j i → Set X) (x : X) =>
    {j | ∃ h : r j i, x ∈ F (prev j h)}
  let tag := fun i prev x => (x = a, x = b, cut.take (stage i prev x))
  let lab := fun i prev (x : X) =>
    (⟨tag i prev x, x, rfl⟩ : Set.range (tag i prev))
  have many (i : I) (prev : ∀ j, r j i → Set X) : Three (Set.range (tag i prev)) := by
    refine ⟨lab i prev a, lab i prev b, lab i prev c, ?_, ?_, ?_⟩
    · intro h
      exact ab (Eq.mp (congrArg (fun t : Set.range (tag i prev) => t.val.1) h) rfl).symm
    · intro h
      exact ac (Eq.mp (congrArg (fun t : Set.range (tag i prev) => t.val.1) h) rfl).symm
    · intro h
      exact bc (Eq.mp (congrArg (fun t : Set.range (tag i prev) => t.val.2.1) h) rfl).symm
  have onto (i : I) (prev : ∀ j, r j i → Set X) : Function.Surjective (lab i prev) := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let step := fun i prev => (split em tools F inj thin _ (many i prev)
    (lab i prev) (onto i prev)).val
  let G : I → Set X := wf.fix step
  have fresh : ∀ i, ∀ j, r j i → G j ≠ G i := by
    intro i
    induction i using wf.induction with
    | h i ih =>
      intro j ji equal
      let prev := fun k (_ : r k i) => G k
      have eq : G i = step i prev := WellFounded.fix_eq wf step i
      apply (split em tools F inj thin _ (many i prev) (lab i prev) (onto i prev)).property
      change saturated (lab i prev) (F (step i prev))
      rw [← eq, ← equal]
      intro x y hxy hx
      rcases em (x = y) with same|ne
      · exact same ▸ hx
      have hs : stage i prev x = stage i prev y := by
        apply separate cut (stage i prev) x y _ (congrArg (fun t : Set.range (tag i prev) => t.val.2.2) hxy)
        rintro k l ⟨ki,xk⟩ ⟨li,xl⟩ ⟨_,yk⟩ ⟨_,yl⟩ kl
        have eqkl : G k = G l := thin _ _ x y xk yk xl yl ne
        rcases cmp k l with e|h|h
        · exact kl e
        · exact ih l li k h eqkl
        · exact ih k ki l h eqkl.symm
      have hy : j ∈ stage i prev y := by rw [← hs]; exact ⟨ji,hx⟩
      obtain ⟨_,hy⟩ := hy
      exact hy
  apply bound G
  intro i j e
  rcases cmp i j with h|h|h
  · exact h
  · exact (fresh j i h e).elim
  · exact (fresh i j h e.symm).elim

#print axioms diagonal
#print axioms obstruction
end Quasi
