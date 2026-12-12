import Mathlib.SetTheory.Cardinal.Arithmetic


/-!
# Quasi-disjoint families, MO 198950
Iliya Ravesh (@iliyaaa7), with OpenAI Codex. December 2026.
Source: https://mathoverflow.net/questions/198950

The main result Quasi.noFamilyZF takes excluded middle and three distinct
points. It constructs both the Hartogs bound and the coding operation internally.
Quasi.infiniteResult uses explicit decidable equality to handle Lean's Infinite.
Only the adapter Quasi.noEquinumerousFamily invokes Lean's classical machinery.

Proof guide:
* Hartogs uses simulation of accessible pointed relations. An injection of
  their ranks into the carrier gives a copy of every rank below a new root,
  contradicting strict descent at the root's own rank.
* For escape, walk backwards from the full set through least preimages.
  A first failure gives a missing value. Otherwise there are infinitely
  many distinct codes and we can diagonalize using the following pairing.
* Jobs assign least unused elements to bounded finite words in order of
  level, then length, then lexicographic order. A level has a predecessor
  and bounds every letter of its words. Below the first failed level all
  jobs of this form succeed. At failure every point was assigned earlier,
  so its old job (level and word) represents it. The failed level itself
  can occur as a letter and is encoded with a special marker. Two earlier
  markers exist because otherwise only finitely many jobs preceded failure.
  With no failure a point represents itself. Prefix coding packs two such
  words and a bit into one word at a successful level. Decoding proves
  distinct sparse subsets cannot share an output.
* The resulting uniform rule feeds the partition recursion in obstruction.

This is an object-level theorem. It does not formalize the metatheory of ZF.
-/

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

end Quasi

/- Canonical -/
namespace Quasi
variable {X : Type}
structure OrderData (X : Type) where
  r : X → X → Prop
  wf : WellFounded r
  cmp : ∀ x y, x = y ∨ r x y ∨ r y x

def first (o : OrderData X) (s : Set X) : Set X :=
  {x | x ∈ s ∧ ∀ y ∈ s, ¬ o.r y x}

theorem uniqueFirst (o : OrderData X) (s : Set X) {a b : X}
    (ha : a ∈ first o s) (hb : b ∈ first o s) : a = b := by
  rcases o.cmp a b with e|h|h
  · exact e
  · exact (hb.2 a ha.1 h).elim
  · exact (ha.2 b hb.1 h).elim

theorem hasFirst (em : ∀ P : Prop, P ∨ ¬P) (o : OrderData X) (s : Set X)
    (x : X) (hx : x ∈ s) : ∃ y, y ∈ first o s := by
  induction x using o.wf.induction with
  | h x ih =>
    rcases em (∃ y ∈ s, o.r y x) with ⟨y,hy,r⟩|hn
    · exact ih y r hy
    · exact ⟨x,hx,fun y hy r => hn ⟨y,hy,r⟩⟩

def pair (o : OrderData X) (s : Set X) :=
  first o s ∪ first o (s \ first o s)

theorem pairSparse (o : OrderData X) (s : Set X) : Sparse (pair o s) := by
  intro a ha b hb ne c hc
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (ne (uniqueFirst o _ ha hb)).elim
  · exact hc.imp (fun h => uniqueFirst o s h ha) (fun h => uniqueFirst o _ h hb)
  · exact Or.symm (hc.imp (fun h => uniqueFirst o s h hb) (fun h => uniqueFirst o _ h ha))
  · exact (ne (uniqueFirst o _ ha hb)).elim

def canonicalCut (em : ∀ P : Prop, P ∨ ¬P) (o : OrderData X) : Cut X where
  take s := ⟨pair o s,pairSparse o s⟩
  sub _ _ h := Or.elim h (fun h => h.1) (fun h => h.1.1)
  full s := by
    change pair o s = s ∨ ∃ a ∈ pair o s, ∃ b ∈ pair o s, a ≠ b
    rcases em (∃ x, x ∈ s \ first o s) with ⟨x,hx⟩|hn
    · obtain ⟨a,ha⟩ := hasFirst em o s x hx.1
      obtain ⟨b,hb⟩ := hasFirst em o (s \ first o s) x hx
      exact Or.inr ⟨a,Or.inl ha,b,Or.inr hb,fun e => hb.1.2 (e ▸ ha)⟩
    · left
      apply Set.ext
      intro x
      refine ⟨fun h => Or.elim h (fun h => h.1) (fun h => h.1.1),fun h => Or.inl ?_⟩
      exact (em (x ∈ first o s)).resolve_right (fun n => hn ⟨x,h,n⟩)

/-- Uniform diagonal witnesses, with no choice of representatives. -/
structure EscapeData (W : Type) where
  escape : ∀ S : Set W, Three S → (Code S → Set S) → Set S
  misses : ∀ S h f c, escape S h f ≠ f c

def restrictOrder (o : OrderData X) (S : Set X) : OrderData S where
  r x y := o.r x.val y.val
  wf := by
    constructor
    intro x
    have aux (a : X) : ∀ h : a ∈ S, Acc (fun x y : S => o.r x.val y.val) ⟨a,h⟩ := by
      induction a using o.wf.induction with
      | h a ih =>
        intro ha
        constructor
        intro b hb
        exact ih b.val hb b.property
    exact aux x.val x.property
  cmp x y := (o.cmp x.val y.val).imp_left Subtype.ext

theorem familyReduction (em : ∀ P : Prop, P ∨ ¬P) (three : Three X)
    {I : Type} (o : OrderData I)
    (bound : ∀ g : I → Set X, Function.Injective g → False)
    (tags : OrderData (Tags I)) (d : EscapeData (Tags I)) :
    ¬ ∃ S : Set (Set X), Nonempty (Set X ≃ S) ∧
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Subsingleton := by
  rintro ⟨S,⟨e⟩,h⟩
  let tools : Toolbox (Tags I) :=
    ⟨fun s => canonicalCut em (restrictOrder tags s), d.escape, d.misses⟩
  apply obstruction em (fun A => (e A).val)
    (fun _ _ eq => e.injective (Subtype.ext eq)) _ three o.r o.wf o.cmp bound
    (canonicalCut em o) tools
  intro A B x y xa ya xb yb ne
  apply e.injective
  apply Subtype.ext
  exact (em ((e A).val = (e B).val)).resolve_right
    (fun n => ne (h _ (e A).property _ (e B).property n ⟨xa,xb⟩ ⟨ya,yb⟩))
end Quasi

/- Hartogs -/
namespace Quasi.Hart
variable {Y : Type}
structure Node (Y : Type) where
  r : Option Y → Option Y → Prop
  a : Option Y
  ok : Acc r a

def child (x : Node Y) (b : Option Y) (h : x.r b x.a) : Node Y :=
  ⟨x.r,b,x.ok.inv h⟩

theorem ind {P : Node Y → Prop}
    (step : ∀ x, (∀ b h, P (child x b h)) → P x) (x : Node Y) : P x := by
  obtain ⟨r,a,k⟩ := x
  induction k with
  | intro a f ih => exact step _ (fun b h => ih b h)

def Sim (x y : Node Y) : Prop := ∃ R : Node Y → Node Y → Prop, R x y ∧ ∀ u v, R u v → ∀ b h, ∃ c k, R (child u b h) (child v c k)

theorem down {x y : Node Y} (s : Sim x y) :
    ∀ b h, ∃ c k, Sim (child x b h) (child y c k) := by
  obtain ⟨R,p,q⟩ := s
  intro b h
  obtain ⟨c,k,t⟩ := q _ _ p b h
  exact ⟨c,k,R,t,q⟩

theorem Sim.mk {x y : Node Y} (t : ∀ b h, ∃ c k, Sim (child x b h) (child y c k)) : Sim x y := by
  refine ⟨fun u v => (u = x ∧ v = y) ∨ Sim u v, Or.inl ⟨rfl,rfl⟩, ?_⟩
  intro u v h b k
  rcases h with ⟨rfl,rfl⟩|s
  · obtain ⟨c,l,a⟩ := t b k
    exact ⟨c,l,Or.inr a⟩
  · obtain ⟨c,l,a⟩ := down s b k
    exact ⟨c,l,Or.inr a⟩

theorem refl (x : Node Y) : Sim x x := by
  induction x using ind with
  | step x ih => exact .mk fun b h => ⟨b,h,ih b h⟩

theorem trans {x y z : Node Y} (s : Sim x y) (t : Sim y z) : Sim x z := by
  induction x using ind generalizing y z with
  | step x ih =>
    apply Sim.mk
    intro b h
    obtain ⟨c,k,u⟩ := down s b h
    obtain ⟨d,l,v⟩ := down t c k
    exact ⟨d,l,ih b h u v⟩

theorem smaller (x : Node Y) (b h) : ¬ Sim x (child x b h) := by
  revert b
  induction x using ind with
  | step x ih =>
    intro b h s
    obtain ⟨c,k,t⟩ := down s b h
    exact ih b h c k t

variable (em : ∀ P : Prop, P ∨ ¬P)
include em in
theorem compareSim (x y : Node Y) :
    Sim x y ∨ ∃ c k, Sim y (child x c k) := by
  induction x using ind generalizing y with
  | step x ih =>
    rcases em (∃ c k, Sim y (child x c k)) with h|n
    · exact .inr h
    left
    apply Sim.mk
    intro b h
    rcases em (∃ c k, Sim (child x b h) (child y c k)) with t|nt
    · exact t
    apply False.elim
    apply n
    refine ⟨b,h,.mk ?_⟩
    intro c k
    exact (ih b h (child y c k)).resolve_left (fun s => nt ⟨c,k,s⟩)

theorem below (x : Node Y) : ∀ b h, Sim (child x b h) x := by
  induction x using ind with
  | step x ih =>
    intro b h
    exact .mk fun c k => ⟨b,h,ih b h c k⟩

def cone (x : Node Y) : Set (Node Y) := {z | Sim z x}
abbrev Index (Y : Type) := Set.range (@cone Y)
def rank (x : Node Y) : Index Y := ⟨cone x,x,rfl⟩
def lt (i j : Index Y) := ¬ j.val ⊆ i.val

theorem sub {x y : Node Y} (s : Sim x y) : (rank x).val ⊆ (rank y).val :=
  fun _ h => trans h s

theorem lower (x : Node Y) (b h) : lt (rank (child x b h)) (rank x) :=
  fun u => smaller x b h (u (show x ∈ cone x from refl x))

include em in
theorem accessible (x : Node Y) : ∀ i : Index Y, i.val ⊆ cone x → Acc lt i := by
  induction x using ind with
  | step x ih =>
    intro i hi
    constructor
    rintro ⟨_,y,rfl⟩ hy
    rcases compareSim em x y with s|⟨b,h,t⟩
    · exact (hy (fun _ k => trans (hi k) s)).elim
    · exact ih b h _ (sub t)

def order (Y : Type) : OrderData (Index Y) where
  r := lt
  wf := by
    constructor
    rintro ⟨_,x,rfl⟩
    exact accessible em x _ (fun _ h => h)
  cmp i j := by
    rcases em (j.val ⊆ i.val) with h|n
    · rcases em (i.val ⊆ j.val) with k|m
      · exact Or.inl (Subtype.ext (Set.Subset.antisymm k h))
      · exact Or.inr (Or.inr m)
    · exact Or.inr (Or.inl n)

def copyRel (g : Index Y → Y) (a b : Option Y) :=
  ∃ i, a = some (g i) ∧ (b = none ∨ ∃ j, b = some (g j) ∧ lt i j)

include em in
theorem copyAcc (g : Index Y → Y) (inj : Function.Injective g) (i : Index Y) :
    Acc (copyRel g) (some (g i)) := by
  induction i using (order em Y).wf.induction with
  | h i ih =>
    constructor
    rintro _ ⟨j,rfl,h|⟨k,e,t⟩⟩
    · cases h
    · have eq := inj (Option.some.inj e)
      subst k
      exact ih j t

include em in
theorem hartogs (g : Index Y → Y) (inj : Function.Injective g) : False := by
  let rep := fun i => (⟨copyRel g,some (g i),copyAcc em g inj i⟩ : Node Y)
  have dominates (x : Node Y) : Sim x (rep (rank x)) := by
    induction x using ind with
    | step x ih =>
      apply Sim.mk
      intro b h
      let i := rank (child x b h)
      have t : copyRel g (some (g i)) (some (g (rank x))) :=
        ⟨i,rfl,Or.inr ⟨_,rfl,lower x b h⟩⟩
      exact ⟨_,t,ih b h⟩
  have ok : Acc (copyRel g) none := by
    constructor
    rintro _ ⟨i,rfl,_⟩
    exact copyAcc em g inj i
  let top : Node Y := ⟨copyRel g,none,ok⟩
  have h : copyRel g (some (g (rank top))) none := ⟨_,rfl,Or.inl rfl⟩
  exact smaller top _ h (dominates top)
end Quasi.Hart
namespace Quasi
variable {A B : Type} (em : ∀ P : Prop, P ∨ ¬P)

def prodOrder (a : OrderData A) (b : OrderData B) : OrderData (A × B) where
  r := Prod.Lex a.r b.r
  wf := (Prod.lex ⟨_,a.wf⟩ ⟨_,b.wf⟩).wf
  cmp := by
    rintro ⟨x,y⟩ ⟨z,w⟩
    rcases a.cmp x z with rfl|h|h
    · rcases b.cmp y w with rfl|h|h
      · exact .inl rfl
      · exact .inr (.inl (.right _ h))
      · exact .inr (.inr (.right _ h))
    · exact .inr (.inl (.left _ _ h))
    · exact .inr (.inr (.left _ _ h))

def imageOrder (a : OrderData A) (f : A → B) (onto : Function.Surjective f) :
    OrderData B := by
  let sel := fun y => first a {x | f x = y}
  have ex (y) : ∃ x, x ∈ sel y := by
    obtain ⟨x,h⟩ := onto y
    exact hasFirst em a _ x h
  let r := fun y z => ∃ x ∈ sel y, ∃ w ∈ sel z, a.r x w
  refine ⟨r,?_,?_⟩
  · have acc (x : A) : ∀ y, x ∈ sel y → Acc r y := by
      induction x using a.wf.induction with
      | h x ih =>
        intro y hy
        constructor
        rintro z ⟨u,hu,v,hv,t⟩
        have e := uniqueFirst a _ hv hy
        subst v
        exact ih u t z hu
    constructor
    intro y
    obtain ⟨x,h⟩ := ex y
    exact acc x y h
  · intro y z
    obtain ⟨x,h⟩ := ex y
    obtain ⟨w,k⟩ := ex z
    rcases a.cmp x w with rfl|t|t
    · exact .inl (Eq.trans (Eq.symm (show f x = y from h.1)) k.1)
    · exact .inr (.inl ⟨_,h,_,k,t⟩)
    · exact .inr (.inr ⟨_,k,_,h,t⟩)

def propOrder : OrderData Prop where
  r p q := ¬ p ∧ q
  wf := by
    constructor
    intro p
    constructor
    intro q h
    constructor
    exact fun _ k => (h.1 k.2).elim
  cmp p q := by
    rcases em p with hp|hp <;> rcases em q with hq|hq
    · exact .inl (propext ⟨fun _ => hq, fun _ => hp⟩)
    · exact .inr (.inr ⟨hq,hp⟩)
    · exact .inr (.inl ⟨hp,hq⟩)
    · exact .inl (propext ⟨fun h => (hp h).elim,fun h => (hq h).elim⟩)

def encode (v : Prop × A × A) : Code A := by
  refine ⟨{x | v.1 ∧ (x = v.2.1 ∨ x = v.2.2)},?_⟩
  intro x hx y hy ne z hz
  rcases hx.2 with rfl|rfl <;> rcases hy.2 with rfl|rfl
  · exact (ne rfl).elim
  · exact hz.2
  · exact Or.symm hz.2
  · exact (ne rfl).elim

include em in
theorem encodeOnto (a : A) : Function.Surjective (@encode A) := by
  intro s
  rcases em (∃ x, x ∈ s.val) with ⟨x,hx⟩|n
  · rcases em (∃ y ∈ s.val, x ≠ y) with ⟨y,hy,ne⟩|m
    · refine ⟨(True,x,y),Subtype.ext (Set.ext fun z => ?_)⟩
      exact ⟨fun h => h.2.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy),
        fun hz => ⟨trivial,s.property x hx y hy ne z hz⟩⟩
    · refine ⟨(True,x,x),Subtype.ext (Set.ext fun z => ?_)⟩
      constructor
      · intro h
        have e : z = x := h.2.elim id id
        exact e.symm ▸ hx
      · intro hz
        exact ⟨trivial,Or.inl ((em (x = z)).resolve_right (fun e => m ⟨z,hz,e⟩)).symm⟩
  · refine ⟨(False,a,a),Subtype.ext (Set.ext fun z => ?_)⟩
    exact ⟨fun h => h.1.elim,fun h => (n ⟨z,h⟩).elim⟩

def tagOrder (o : OrderData A) (a : A) : OrderData (Tags A) :=
  prodOrder (propOrder em) (prodOrder (propOrder em)
    (imageOrder em (prodOrder (propOrder em) (prodOrder o o)) encode (encodeOnto em a)))

def zeroIndex (Y : Type) : Hart.Index Y :=
  Hart.rank ⟨fun _ _ => False,none,Acc.intro _ (fun _ h => h.elim)⟩

include em in
theorem reduceToEscape (three : Three A)
    (escape : ∀ W : Type, OrderData W → EscapeData W) :
    ¬ ∃ S : Set (Set A), Nonempty (Set A ≃ S) ∧
      ∀ U ∈ S, ∀ V ∈ S, U ≠ V → (U ∩ V).Subsingleton :=
  familyReduction em three (Hart.order em (Set A)) (Hart.hartogs em)
    (tagOrder em (Hart.order em (Set A)) (zeroIndex _)) (escape _ (tagOrder em (Hart.order em (Set A)) (zeroIndex _)))
end Quasi

/- Escape -/
namespace Quasi
variable {A : Type} (em : ∀ P : Prop, P ∨ ¬P)
def codesOrder (o : OrderData A) (a : A) : OrderData (Code A) :=
  imageOrder em (prodOrder (propOrder em) (prodOrder o o)) encode (encodeOnto em a)

def nextSet (o : OrderData (Code A)) (f : Code A → Set A) (s : Set A) :=
  {x | ∃ c ∈ first o {t | f t = s}, x ∈ c.val}

theorem nextEq (o : OrderData (Code A)) (f : Code A → Set A) (s : Set A)
    {c : Code A} (hc : c ∈ first o {t | f t = s}) : nextSet o f s = c.val := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨d,hd,h⟩
    have e := uniqueFirst o _ hd hc
    subst d
    exact h
  · exact fun h => ⟨c,hc,h⟩

def walk (o : OrderData (Code A)) (f : Code A → Set A) : Nat → Set A
  | 0 => Set.univ
  | n+1 => nextSet o f (walk o f n)

def Hits (o : OrderData (Code A)) (f : Code A → Set A) (n : Nat) :=
  ∃ c, f c = walk o f n

include em in
theorem infiniteWalk (o : OrderData (Code A)) (f : Code A → Set A) (three : Three A)
    (h : ∀ n, Hits o f n) : ∃ g : Nat → Code A, Function.Injective g := by
  have step (n : Nat) : Sparse (walk o f (n+1)) ∧
      ∀ c : Code A, c.val = walk o f (n+1) → f c = walk o f n := by
    obtain ⟨d,hd⟩ := h n
    obtain ⟨c,hc⟩ := hasFirst em o {t | f t = walk o f n} d hd
    have eq : walk o f (n+1) = c.val := nextEq o f _ hc
    rw [eq]
    refine ⟨c.property,fun t ht => ?_⟩
    have e : t = c := Subtype.ext ht
    exact e.symm ▸ (show f c = walk o f n from hc.1)
  let g := fun n => (⟨_,(step n).1⟩ : Code A)
  have base (n) : walk o f 0 ≠ walk o f (n+1) := by
    intro e
    have sp : Sparse (walk o f 0) := e.symm ▸ (step n).1
    obtain ⟨a,b,c,ab,ac,bc⟩ := three
    exact (sp a trivial b trivial ab c trivial).elim (Ne.symm ac) (Ne.symm bc)
  have inj (n m : Nat) : walk o f n = walk o f m → n = m := by
    induction n generalizing m with
    | zero =>
      cases m with
      | zero => exact fun _ => rfl
      | succ m => exact fun e => (base m e).elim
    | succ n ih =>
      cases m with
      | zero => exact fun e => (base n e.symm).elim
      | succ m =>
        intro e
        exact congrArg Nat.succ (ih m (((step n).2 (g n) rfl).symm.trans ((step m).2 (g n) e)))
  exact ⟨g,fun _ _ e => Nat.succ.inj (inj _ _ (congrArg Subtype.val e))⟩

def optOrder (o : OrderData A) : OrderData (Option A) where
  r x y := match x,y with
    | none,some _ => True
    | some a,some b => o.r a b
    | _,_ => False
  wf := by
    let r := fun (x y : Option A) => match x,y with
      | none,some _ => True
      | some a,some b => o.r a b
      | _,_ => False
    have bot : Acc r none := by
      constructor
      rintro (_|x) h <;> cases h
    constructor
    rintro (_|x)
    · exact bot
    induction x using o.wf.induction with
    | h x ih =>
      constructor
      rintro (_|y) t
      · exact bot
      · exact ih y t
  cmp := by
    rintro (_|x) (_|y)
    · exact .inl rfl
    · exact .inr (.inl trivial)
    · exact .inr (.inr trivial)
    · exact (o.cmp x y).imp_left (congrArg some)

def allCodes (o : OrderData A) : OrderData (Code A) := by
  let f : Prop × Option A × Option A → Code A := fun v =>
    match v.2 with
    | (some x,some y) => encode (v.1,x,y)
    | _ => ⟨∅,fun _ h => False.elim h⟩
  apply imageOrder em (prodOrder (propOrder em) (prodOrder (optOrder o) (optOrder o))) f
  intro s
  rcases em (∃ a : A, True) with ⟨a,_⟩|n
  · obtain ⟨⟨p,x,y⟩,e⟩ := encodeOnto em a s
    exact ⟨(p,some x,some y),e⟩
  · exact ⟨(False,none,none),Subtype.ext (Set.ext fun x => (n ⟨x,trivial⟩).elim)⟩


abbrev Endless (A : Type) := ∃ g : Nat → Code A, Function.Injective g

/-- A uniform relational injection. No extraction of data from Prop. -/
structure Pairing where
  graph : ∀ X : Type, OrderData X → Code X → X → Prop
  total : ∀ X o, Endless X → ∀ c, ∃ x, graph X o c x
  inj : ∀ X o, Endless X → ∀ c d x, graph X o c x → graph X o d x → c = d
  single : ∀ X o, Endless X → ∀ c x y, graph X o c x → graph X o c y → x = y

def diag (p : Pairing) (o : OrderData A) (f : Code A → Set A) : Set A :=
  {x | ∃ c, p.graph A o c x ∧ x ∉ f c}

theorem diagMiss (p : Pairing) (o : OrderData A) (h : Endless A)
    (f : Code A → Set A) (c : Code A) : diag p o f ≠ f c := by
  intro e
  obtain ⟨x,hx⟩ := p.total A o h c
  have out : x ∉ f c := by
    intro inside
    have mem : x ∈ diag p o f := e.symm ▸ inside
    obtain ⟨d,hd,n⟩ := mem
    exact n ((p.inj A o h c d x hx hd) ▸ inside)
  apply out
  rw [← e]
  exact ⟨c,hx,out⟩

def natOrd : OrderData Nat where
  r := Nat.lt
  wf := Nat.lt_wfRel.wf
  cmp i j := by
    rcases Nat.lt_trichotomy i j with h|h|h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)

def miss (p : Pairing) (o : OrderData A) (f : Code A → Set A) : Set A :=
  let w := allCodes em o
  let bad := {n | ¬ Hits w f n}
  {x | (∃ n ∈ first natOrd bad, x ∈ walk w f n) ∨
       (∀ n, Hits w f n) ∧ x ∈ diag p o f}

theorem misses (p : Pairing) (o : OrderData A) (f : Code A → Set A)
    (three : Three A) (c : Code A) : miss em p o f ≠ f c := by
  let w := allCodes em o
  let bad := {n | ¬ Hits w f n}
  rcases em (∃ n, n ∈ bad) with ⟨n,hn⟩|none
  · obtain ⟨m,hm⟩ := hasFirst em natOrd bad n hn
    have eq : miss em p o f = walk w f m := by
      apply Set.ext
      intro x
      constructor
      · rintro (⟨k,hk,h⟩|⟨all,_⟩)
        · have e := uniqueFirst natOrd bad hk hm
          subst k
          exact h
        · exact (hn (all n)).elim
      · exact fun h => Or.inl ⟨m,hm,h⟩
    exact fun e => hm.1 ⟨c,e.symm.trans eq⟩
  · have all (n) : Hits w f n := (em _).resolve_right (fun k => none ⟨n,k⟩)
    have h := infiniteWalk em w f three all
    have eq : miss em p o f = diag p o f := by
      apply Set.ext
      intro x
      constructor
      · rintro (⟨k,hk,_⟩|⟨_,t,e,u⟩)
        · exact (none ⟨k,hk.1⟩).elim
        · exact ⟨t,e,u⟩
      · exact fun u => Or.inr ⟨all,u⟩
    exact fun e => diagMiss p o h f c (eq.symm.trans e)

def escapes (p : Pairing) (o : OrderData A) : EscapeData A where
  escape S _ := miss em p (restrictOrder o S)
  misses S h f := misses em p (restrictOrder o S) f h

include em in
theorem conditionalFamily (p : Pairing) (three : Three A) :
    ¬ ∃ S : Set (Set A), Nonempty (Set A ≃ S) ∧
      ∀ U ∈ S, ∀ V ∈ S, U ≠ V → (U ∩ V).Subsingleton :=
  reduceToEscape em three (fun _ => escapes em p)
end Quasi

/- Words -/
namespace Quasi
variable {A B : Type} (em : ∀ P : Prop, P ∨ ¬P) (o : OrderData A)
theorem ot {a b c : A} (h : o.r a b) (k : o.r b c) : o.r a c := by
  have t := Relation.TransGen.trans (.single h) (.single k)
  rcases o.cmp a c with e|l|l
  · subst c; exact (o.wf.asymmetric _ _ h k).elim
  · exact l
  · exact (o.wf.transGen.asymmetric _ _ t (.single l)).elim

def short (l m : List A) := l.length < m.length ∨
  (l.length = m.length ∧ List.Lex o.r l m)

theorem lexAcc (n : Nat) (l : List A) (e : l.length = n) :
    Acc (fun x y : List A => x.length = y.length ∧ List.Lex o.r x y) l := by
  induction n generalizing l with
  | zero =>
    have t := List.length_eq_zero_iff.mp e
    subst l
    constructor
    rintro x ⟨_,h⟩; cases h
  | succ n ih =>
    cases l with
    | nil => cases e
    | cons a l =>
      have k := Nat.succ.inj e
      clear e
      induction a using o.wf.induction generalizing l with
      | h a ha =>
        have ac := ih l k
        induction ac with
        | intro l _ hl =>
          constructor
          rintro x ⟨eq,h⟩
          cases h with
          | nil => cases eq
          | rel h => exact ha _ h _ ((Nat.succ.inj eq).trans k)
          | cons h => exact hl _ ⟨Nat.succ.inj eq,h⟩ ((Nat.succ.inj eq).trans k)

theorem lexCmp (l m : List A) : l = m ∨ List.Lex o.r l m ∨ List.Lex o.r m l := by
  induction l generalizing m with
  | nil => cases m with
           | nil => exact .inl rfl
           | cons => exact .inr (.inl .nil)
  | cons x l ih =>
    cases m with
    | nil => exact .inr (.inr .nil)
    | cons y m =>
      rcases o.cmp x y with rfl|h|h
      · rcases ih m with rfl|h|h
        · exact .inl rfl
        · exact .inr (.inl (.cons h))
        · exact .inr (.inr (.cons h))
      · exact .inr (.inl (.rel h))
      · exact .inr (.inr (.rel h))

def wordOrd : OrderData (List A) where
  r := short o
  wf := by
    have w : WellFounded (fun x y : List A => x.length = y.length ∧ List.Lex o.r x y) :=
      ⟨fun x => lexAcc o _ x rfl⟩
    have aux (n : Nat) : ∀ l : List A, l.length = n → Acc (short o) l := by
      induction n using Nat.lt_wfRel.wf.induction with
      | h n ih =>
        intro l
        induction l using w.induction with
        | h l hl =>
          intro e
          subst n
          constructor
          rintro m (h|h)
          · exact ih _ h m rfl
          · exact hl m h h.1
    exact ⟨fun l => aux _ l rfl⟩
  cmp l m := by
    rcases natOrd.cmp l.length m.length with e|h|h
    · rcases lexCmp o l m with h|h|h
      · exact .inl h
      · exact .inr (.inl (.inr ⟨e,h⟩))
      · exact .inr (.inr (.inr ⟨e.symm,h⟩))
    · exact .inr (.inl (.inl h))
    · exact .inr (.inr (.inl h))

abbrev Job (A : Type) := A × List A
def jobs := prodOrder o (wordOrd o)
def valid (j : Job A) := (∃ a, o.r a j.1) ∧ ∀ x ∈ j.2, x = j.1 ∨ o.r x j.1
def stepJob (j : Job A) (prev : ∀ i, (jobs o).r i j → Set A) : Set A :=
  {x | valid o j ∧ x ∈ first o {a | ∀ i h, a ∉ prev i h}}
def runJob := (jobs o).wf.fix (stepJob o)
theorem runEq (j : Job A) : runJob o j =
    {x | valid o j ∧ x ∈ first o {a | ∀ i, (jobs o).r i j → a ∉ runJob o i}} :=
  WellFounded.fix_eq (jobs o).wf (stepJob o) j

theorem runInj {i j : Job A} {x} (h : x ∈ runJob o i) (k : x ∈ runJob o j) : i = j := by
  rcases (jobs o).cmp i j with e|t|t
  · exact e
  · rw [runEq] at k; exact (k.2.1 i t h).elim
  · rw [runEq] at h; exact (h.2.1 j t k).elim

theorem runOne {i : Job A} {x y} (h : x ∈ runJob o i) (k : y ∈ runJob o i) : x = y := by
  rw [runEq] at h k
  exact uniqueFirst o _ h.2 k.2

def failLevel (b : A) := ∃ l, valid o (b,l) ∧ ¬ ∃ x, x ∈ runJob o (b,l)

include em in
theorem covers (b : A) (h : failLevel o b) :
    ∃ l : List A, ∀ x, ∃ i, (jobs o).r i (b,l) ∧ x ∈ runJob o i := by
  obtain ⟨l,v,n⟩ := h
  refine ⟨l,fun x => ?_⟩
  apply (em _).resolve_right
  intro no
  obtain ⟨y,hy⟩ := hasFirst em o {a | ∀ i, (jobs o).r i (b,l) → a ∉ runJob o i}
    x (fun i t a => no ⟨i,t,a⟩)
  apply n
  rw [runEq]
  exact ⟨y,v,hy⟩
end Quasi

/- FiniteCase -/
namespace Quasi
variable {A B : Type} (em : ∀ P : Prop, P ∨ ¬P) (o : OrderData A)

include em in
theorem tooMany (g : Nat → A) (i : Function.Injective g) (l : List A) :
    ∃ n, ∀ k, n ≤ k → g k ∉ l := by
  induction l with
  | nil => exact ⟨0,fun _ _ h => by cases h⟩
  | cons a l ih =>
    obtain ⟨n,t⟩ := ih
    rcases em (∃ j, g j = a) with ⟨j,rfl⟩|no
    · refine ⟨n+j+1,fun k hk h => ?_⟩
      rcases List.mem_cons.mp h with e|e
      · have eq := i e
        subst k
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_left j n) hk)
      · exact t k (Nat.le_trans (Nat.le_add_right n j) (Nat.le_of_succ_le hk)) e
    · refine ⟨n,fun k hk h => ?_⟩
      exact (List.mem_cons.mp h).elim (fun e => no ⟨k,e⟩) (t k hk)

def crossL (s : List A) (t : List B) := s.flatMap fun x => t.map fun y => (x,y)
theorem crossIn {s : List A} {t : List B} {a b} (h : a ∈ s) (k : b ∈ t) :
    (a,b) ∈ crossL s t := List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr ⟨_,k,rfl⟩⟩

include em in
theorem noCover (e : Endless A) (a : A) (l : List A) (h : ∀ x, x ∈ l) : False := by
  obtain ⟨g,i⟩ := e
  let props : List Prop := [True,False]
  obtain ⟨n,t⟩ := tooMany em g i ((crossL props (crossL l l)).map encode)
  apply t n (Nat.le_refl n)
  obtain ⟨⟨p,x,y⟩,eq⟩ := encodeOnto em a (g n)
  have hp : p ∈ props := by
    rcases em p with u|u
    · have k : p = True := propext ⟨fun _ => trivial, fun _ => u⟩
      rw [k]; exact .head _
    · have k : p = False := propext ⟨u,False.elim⟩
      rw [k]; exact .tail _ (.head _)
  exact List.mem_map.mpr ⟨_,crossIn hp (crossIn (h x) (h y)),eq⟩

def bounded (s : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => [] :: s.flatMap (fun x => (bounded s n).map (List.cons x))

theorem boundedIn (s l : List A) (n) (h : l.length ≤ n)
    (k : ∀ x ∈ l, x ∈ s) : l ∈ bounded s n := by
  induction n generalizing l with
  | zero =>
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst l; exact .head _
  | succ n ih =>
    cases l with
    | nil => exact .head _
    | cons a l =>
      exact .tail _ (List.mem_flatMap.mpr ⟨a,k a (.head _),List.mem_map.mpr
        ⟨l,ih l (Nat.le_of_succ_le_succ h) (fun x hx => k x (.tail _ hx)),rfl⟩⟩)

include em in
theorem imageList (l : List (Job A)) : ∃ t : List A, ∀ j ∈ l, ∀ x ∈ runJob o j, x ∈ t := by
  induction l with
  | nil => exact ⟨[],fun _ h => by cases h⟩
  | cons i l ih =>
    obtain ⟨t,k⟩ := ih
    rcases em (∃ y, y ∈ runJob o i) with ⟨y,hy⟩|no
    · refine ⟨y::t,fun j h x hx => ?_⟩
      rcases List.mem_cons.mp h with rfl|u
      · exact List.mem_cons.mpr (.inl (runOne o hx hy))
      · exact .tail _ (k j u x hx)
    · refine ⟨t,fun j h x hx => ?_⟩
      rcases List.mem_cons.mp h with rfl|u
      · exact (no ⟨x,hx⟩).elim
      · exact k j u x hx

def safe (x : A) := ∀ b, failLevel o b → o.r x b
include em in
theorem twoBelow (e : Endless A) {b : A} (h : failLevel o b) :
    ∃ x y, o.r x b ∧ o.r y b ∧ x ≠ y := by
  have ⟨_,⟨⟨a,ha⟩,_⟩,_⟩ := h
  change o.r a b at ha
  apply (em _).resolve_right
  intro n
  have only (x) (hx : o.r x b) : x = a :=
    (em _).resolve_right (fun ne => n ⟨x,a,hx,ha,ne⟩)
  obtain ⟨l,all⟩ := covers em o b h
  obtain ⟨t,k⟩ := imageList em o ((bounded [a,b] l.length).map (Prod.mk b))
  apply noCover em e a t
  intro x
  obtain ⟨⟨u,w⟩,lt,hx⟩ := all x
  have v := hx
  rw [runEq] at v
  obtain ⟨⟨z,hz⟩,sub⟩ := v.1
  change o.r z u at hz
  cases lt with
  | left _ _ hu =>
    have eq := (only z (ot o hz hu)).trans (only u hu).symm
    subst z
    exact (o.wf.asymmetric _ _ hz hz).elim
  | right _ hw =>
    apply k _ _ x hx
    apply List.mem_map.mpr
    have len : w.length ≤ l.length :=
      Or.elim hw Nat.le_of_lt (fun a => Nat.le_of_eq a.1)
    refine ⟨w,boundedIn _ _ _ len ?_,rfl⟩
    intro y hy
    rcases sub y hy with eq|lt
    · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl eq)))
    · exact List.mem_cons.mpr (.inl (only y lt))

include em in
theorem safeTwo (e : Endless A) (three : Three A) :
    ∃ x y, safe o x ∧ safe o y ∧ x ≠ y := by
  rcases em (∃ b, failLevel o b) with ⟨c,hc⟩|n
  · obtain ⟨b,hb⟩ := hasFirst em o {a | failLevel o a} c hc
    obtain ⟨x,y,h,k,ne⟩ := twoBelow em o e hb.1
    have aux (z) (l : o.r z b) : safe o z := by
      intro a ha
      rcases o.cmp b a with rfl|t|t
      · exact l
      · exact ot o l t
      · exact (hb.2 a ha t).elim
    exact ⟨x,y,aux x h,aux y k,ne⟩
  · obtain ⟨x,y,_,ne,_⟩ := three
    exact ⟨x,y,fun a ha => (n ⟨a,ha⟩).elim, fun a ha => (n ⟨a,ha⟩).elim,ne⟩
end Quasi

/- Compression -/
namespace Quasi
variable {A : Type} (em : ∀ P : Prop, P ∨ ¬P) (o : OrderData A)

def markers (x y : A) := x ∈ first o {a | safe o a} ∧
  y ∈ first o {a | safe o a ∧ a ≠ x}

include em in
theorem markEx (e : Endless A) (three : Three A) : ∃ x y, markers o x y := by
  obtain ⟨a,b,ha,hb,ne⟩ := safeTwo em o e three
  obtain ⟨x,hx⟩ := hasFirst em o {a | safe o a} a ha
  have aux (z) (hz : safe o z) (n : z ≠ x) : ∃ y, y ∈ first o {a | safe o a ∧ a ≠ x} :=
    hasFirst em o _ z ⟨hz,n⟩
  refine ⟨x,?_⟩
  have u : ∃ y, y ∈ first o {a | safe o a ∧ a ≠ x} := by
    rcases em (a = x) with rfl|n
    · exact aux b hb (Ne.symm ne)
    · exact aux a ha n
  obtain ⟨y,hy⟩ := u
  exact ⟨y,hx,hy⟩

def source (x : A) (w : List A) :=
  ((¬ ∃ b, failLevel o b) ∧ w = [x]) ∨
  ∃ b ∈ first o {t | failLevel o t}, ∃ i : Job A, x ∈ runJob o i ∧
    w = i.1 :: i.2 ∧ (i.1 = b ∨ o.r i.1 b)

theorem sourceInj {x y w} (h : source o x w) (k : source o y w) : x = y := by
  rcases h with ⟨n,rfl⟩|⟨b,hb,i,hi,rfl,_⟩ <;>
    rcases k with ⟨m,e⟩|⟨c,hc,j,hj,e,_⟩
  · exact (List.cons.inj e).1
  · exact (n ⟨c,hc.1⟩).elim
  · exact (m ⟨b,hb.1⟩).elim
  · have eq : i = j := Prod.ext (List.cons.inj e).1 (List.cons.inj e).2
    subst j
    exact runOne o hi hj

def allowed (z : A) := safe o z ∨ z ∈ first o {t | failLevel o t}
include em in
theorem sourceEx (x : A) : ∃ w, source o x w ∧ ∀ z ∈ w, allowed o z := by
  rcases em (∃ b, failLevel o b) with ⟨a,ha⟩|n
  · obtain ⟨b,hb⟩ := hasFirst em o {t | failLevel o t} a ha
    obtain ⟨l,k⟩ := covers em o b hb.1
    obtain ⟨i,lt,h⟩ := k x
    have u : i.1 = b ∨ o.r i.1 b := by
      cases lt with
      | left _ _ t => exact .inr t
      | right => exact .inl rfl
    refine ⟨_,Or.inr ⟨b,hb,i,h,rfl,u⟩,?_⟩
    intro z hz
    have sub : z = b ∨ o.r z b := by
      rcases List.mem_cons.mp hz with rfl|m
      · exact u
      rw [runEq] at h
      rcases h.1.2 z m with rfl|t
      · exact u
      exact .inr (u.elim (fun e => e ▸ t) (ot o t))
    rcases sub with rfl|t
    · exact .inr hb
    left
    intro c hc
    rcases o.cmp b c with rfl|k|k
    · exact t
    · exact ot o t k
    · exact (hb.2 _ hc k).elim
  · exact ⟨_,Or.inl ⟨n,rfl⟩,fun _ _ => Or.inl fun b hb => (n ⟨b,hb⟩).elim⟩

inductive pack (x y : A) : List A → List A → List A → Prop where
  | stop (t) : pack x y [] t (x :: t)
  | normal {a l t w} : safe o a → pack x y l t w →
      pack x y (a::l) t (y::y::a::w)
  | last {a l t w} : a ∈ first o {z | failLevel o z} → pack x y l t w →
      pack x y (a::l) t (y::x::w)
theorem unpack {x y l t w} (n : y ≠ x) (h : pack o x y l t w) :
    ∀ {l' t'}, pack o x y l' t' w → l = l' ∧ t = t' := by
  induction h with
  | stop t =>
    intro l' t' k
    cases k with
    | stop => exact ⟨rfl,rfl⟩
    | normal | last => exact (n rfl).elim
  | normal ha _ ih =>
    intro l' t' k
    cases k with
    | stop | last => exact (n rfl).elim
    | normal _ p =>
      obtain ⟨rfl,rfl⟩ := ih p
      exact ⟨rfl,rfl⟩
  | last ha _ ih =>
    intro l' t' k
    cases k with
    | stop | normal => exact (n rfl).elim
    | last hb p =>
      have eq := uniqueFirst o _ ha hb
      obtain ⟨rfl,rfl⟩ := ih p
      subst_vars
      exact ⟨rfl,rfl⟩

def clean (w : List A) := ∀ a ∈ w, safe o a
theorem prepend {a w} (h : safe o a) (k : clean o w) : clean o (a::w) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|m
  · exact h
  · exact k _ m

theorem packEx {x y} (m : markers o x y) (l t) (h : ∀ z ∈ l, allowed o z)
    (k : clean o t) : ∃ w, pack o x y l t w ∧ clean o w := by
  have a : safe o x := m.1.1
  have b : safe o y := m.2.1.1
  induction l with
  | nil => exact ⟨_,.stop _,prepend o a k⟩
  | cons z l ih =>
    obtain ⟨w,p,c⟩ := ih (fun u hu => h u (.tail _ hu))
    rcases h z (.head _) with hz|hz
    · exact ⟨_,.normal hz p,prepend o b (prepend o b (prepend o hz c))⟩
    · exact ⟨_,.last hz p,prepend o b (prepend o a c)⟩

def reprW (x y a : A) (t w : List A) := ∃ l, source o a l ∧ pack o x y l t w

include em in
theorem reprEx {x y} (m : markers o x y) (a : A) {t} (ht : clean o t) :
    ∃ w, reprW o x y a t w ∧ clean o w := by
  obtain ⟨l,h,k⟩ := sourceEx em o a
  obtain ⟨w,p,c⟩ := packEx o m l t k ht
  exact ⟨w,⟨l,h,p⟩,c⟩

theorem readW {x y a b t u w} (m : markers o x y)
    (h : reprW o x y a t w) (k : reprW o x y b u w) : a = b ∧ t = u := by
  obtain ⟨l,s,p⟩ := h
  obtain ⟨r,d,q⟩ := k
  obtain ⟨rfl,e⟩ := unpack o m.2.1.2 p q
  exact ⟨sourceInj o s d,e⟩

def stored (c : Code A) (w : List A) :=
  ∃ x y, markers o x y ∧ ∃ a b t u, c = encode (t = [],a,b) ∧
    reprW o x y a u w ∧ reprW o x y b t u

theorem storedInj {c d w} (h : stored o c w) (k : stored o d w) : c = d := by
  obtain ⟨x,y,m,a,b,t,u,rfl,h1,h2⟩ := h
  obtain ⟨z,v,n,j,l,s,r,rfl,k1,k2⟩ := k
  have e := uniqueFirst o _ m.1 n.1
  subst z
  have f := uniqueFirst o _ m.2 n.2
  subst v
  obtain ⟨rfl,rfl⟩ := readW o m h1 k1
  obtain ⟨rfl,rfl⟩ := readW o m h2 k2
  rfl

include em in
theorem storedEx {x y} (m : markers o x y) (c : Code A) :
    ∃ w, stored o c w ∧ clean o w := by
  obtain ⟨⟨p,a,b⟩,rfl⟩ := encodeOnto em x c
  have empty : clean o [] := fun _ h => by cases h
  have aux : ∃ t : List A, p = (t = []) ∧ clean o t := by
    rcases em p with h|h
    · exact ⟨[],propext ⟨fun _ => rfl,fun _ => h⟩,empty⟩
    · exact ⟨[x],propext ⟨fun u => (h u).elim,fun u => by cases u⟩,prepend o m.1.1 empty⟩
  obtain ⟨t,rfl,ht⟩ := aux
  obtain ⟨u,q,hu⟩ := reprEx em o m b ht
  obtain ⟨w,k,hw⟩ := reprEx em o m a hu
  exact ⟨w,⟨x,y,m,a,b,t,u,rfl,k,q⟩,hw⟩

theorem place {x y} (m : markers o x y) (w) (h : clean o w) :
    ∃ b, safe o b ∧ valid o (b,w) := by
  induction w with
  | nil =>
    rcases o.cmp x y with e|k|k
    · exact (m.2.1.2 e.symm).elim
    · exact ⟨y,m.2.1.1,⟨x,k⟩,fun _ h => by cases h⟩
    · exact ⟨x,m.1.1,⟨y,k⟩,fun _ h => by cases h⟩
  | cons a w ih =>
    obtain ⟨b,s,v,t⟩ := ih (fun z hz => h z (.tail _ hz))
    rcases o.cmp a b with e|k|k
    · exact ⟨b,s,v,fun z hz => (List.mem_cons.mp hz).elim
        (fun r => Or.inl (r.trans e)) (t z)⟩
    · refine ⟨b,s,v,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact .inr k
      · exact t z u
    · refine ⟨a,h _ (.head _),⟨b,k⟩,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact .inl rfl
      · rcases t z u with e|r
        · exact .inr (e.symm ▸ k)
        · exact .inr (ot o r k)

def graphW (c : Code A) (a : A) := ∃ b w, stored o c w ∧ a ∈ runJob o (b,w)
theorem graphInj {c d a} (h : graphW o c a) (k : graphW o d a) : c = d := by
  obtain ⟨b,w,p,s⟩ := h
  obtain ⟨z,t,q,r⟩ := k
  have eq := congrArg Prod.snd (runInj o s r)
  change w = t at eq
  subst t
  exact storedInj o p q

include em in
theorem graphEx (e : Endless A) (three : Three A) (c : Code A) : ∃ a, graphW o c a := by
  obtain ⟨x,y,m⟩ := markEx em o e three
  obtain ⟨w,h,k⟩ := storedEx em o m c
  obtain ⟨b,s,v⟩ := place o m w k
  have t : ∃ a, a ∈ runJob o (b,w) := by
    apply (em _).resolve_right
    intro n
    have r := s b ⟨w,v,n⟩
    exact o.wf.asymmetric _ _ r r
  obtain ⟨a,ha⟩ := t
  exact ⟨a,b,w,h,ha⟩

include em in
theorem enough (e : Endless A) : Three A := by
  have ex : ∃ a : A, True := by
    apply (em _).resolve_right
    intro n
    obtain ⟨g,i⟩ := e
    have eq : g 0 = g 1 := Subtype.ext (Set.ext fun x => (n ⟨x,trivial⟩).elim)
    exact Nat.zero_ne_one (i eq)
  obtain ⟨a,_⟩ := ex
  have aux (l : List A) : ∃ x, x ∉ l := by
    apply (em _).resolve_right
    intro n
    exact noCover em e a l (fun x => (em _).resolve_right fun h => n ⟨x,h⟩)
  obtain ⟨b,h⟩ := aux [a]
  obtain ⟨c,k⟩ := aux [a,b]
  exact ⟨a,b,c,fun t => h (List.mem_cons.mpr (.inl t.symm)),
    fun t => k (List.mem_cons.mpr (.inl t.symm)),
    fun t => k (.tail _ (List.mem_cons.mpr (.inl t.symm)))⟩

def pairing : Pairing where
  graph _ r c := first r {x | graphW r c x}
  total _ r e c := by
    obtain ⟨x,h⟩ := graphEx em r e (enough em e) c
    exact hasFirst em r _ x h
  inj _ r _ _ _ _ h k := graphInj r h.1 k.1
  single _ r _ _ _ _ h k := uniqueFirst r _ h k

include em in
theorem noFamilyZF (three : Three A) :
    ¬ ∃ S : Set (Set A), Nonempty (Set A ≃ S) ∧
      ∀ U ∈ S, ∀ V ∈ S, U ≠ V → (U ∩ V).Subsingleton :=
  conditionalFamily em (pairing em) three
end Quasi

/- Final -/
namespace Quasi
variable {A : Type} (em : ∀ P : Prop, P ∨ ¬P)

include em in
theorem threeInfinite [Infinite A] [DecidableEq A] : Three A := by
  have ex : ∃ a : A, True := by
    apply (em _).resolve_right
    intro n
    apply Infinite.not_finite (α := A)
    exact Finite.intro (n := 0) ⟨fun x => (n ⟨x,trivial⟩).elim,Fin.elim0,
      fun x => (n ⟨x,trivial⟩).elim,fun x => Fin.elim0 x⟩
  obtain ⟨a,_⟩ := ex
  have two : ∃ b, a ≠ b := by
    apply (em _).resolve_right
    intro n
    apply Infinite.not_finite (α := A)
    exact Finite.intro (n := 1) ⟨fun _ => 0,fun _ => a,
      fun x => (em _).resolve_right (fun h => n ⟨x,h⟩),
      fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm⟩
  obtain ⟨b,ab⟩ := two
  apply (em _).resolve_right
  intro n
  apply Infinite.not_finite (α := A)
  let f : A → Fin 2 := fun x => if a = x then 0 else 1
  let g : Fin 2 → A := fun i => if i.val = 0 then a else b
  refine Finite.intro (n := 2) ⟨f,g,?_,?_⟩
  · intro x
    unfold f
    split
    · exact ‹a = x›
    · exact (em (b = x)).resolve_right (fun h => n ⟨a,b,x,ab,‹a ≠ x›,h⟩)
  · intro i
    unfold g
    split
    · unfold f
      rw [if_pos rfl]
      exact Fin.ext (Eq.symm ‹i.val = 0›)
    · unfold f
      rw [if_neg ab]
      exact Fin.ext (Nat.le_antisymm (Nat.pos_of_ne_zero ‹i.val ≠ 0›) (Nat.le_of_lt_succ i.isLt))

include em in
theorem infiniteResult (X : Type) [Infinite X] [DecidableEq X] :
    ¬ ∃ S : Set (Set X), Nonempty (Set X ≃ S) ∧
      ∀ U ∈ S, ∀ V ∈ S, U ≠ V → (U ∩ V).Subsingleton :=
  noFamilyZF em (threeInfinite em)

/-- Lean's standard classical logic adapter for the catalogue statement. -/
theorem noEquinumerousFamily (X : Type) [Infinite X] :
    ¬ ∃ S : Set (Set X), Nonempty (Set X ≃ S) ∧
      ∀ U ∈ S, ∀ V ∈ S, U ≠ V → (U ∩ V).Subsingleton := by
  classical
  exact infiniteResult Classical.em X
end Quasi

#print axioms Quasi.noFamilyZF
#print axioms Quasi.infiniteResult
#print axioms Quasi.noEquinumerousFamily
