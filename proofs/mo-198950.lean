import OMAStatements.S_mo_198950
import Mathlib.Data.Set.Subsingleton
import Mathlib.Data.List.ProdSigma

/-!
# No quasi-disjoint family of power-set size on an infinite set
Iliya Ravesh (@iliyaaa7), with OpenAI Codex.
Source: Dominic van der Zypen, https://mathoverflow.net/questions/198950

The classical law of excluded middle is a logical parameter throughout.
We never well-order the underlying set X. Hart.hartogs constructs a bound
from accessible relations, and obstruction recursively splits cells of X.
The cell labels are well-ordered. Their sparse codes admit uniform escape:
a backwards walk either stops at a missing set or provides infinitely many
codes. In the second case we diagonalize via the following compression.

On a non-listable initial segment assign the least unused point to triples
(i,x,y) in lexicographic order, with x,y at most i. If all jobs succeed we
can pack pairs. Otherwise take the first failed job. Every point has an
earlier job, hence a triple bounded by the failed level i. The open segment
below i cannot be listable, since a finite list would cover those triples
and thus the whole segment. By well-founded recursion we can pack pairs
there. Two flags distinguish i from points strictly below it. This lets us
compress triples, then pairs of triples, into that smaller segment.
Relations with disjoint outputs suffice. We take a least output only in
a specified well-order. No simultaneous choice of arbitrary witnesses occurs.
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

namespace Quasi
variable {A B : Type} (em : ∀ P : Prop, P ∨ ¬P)
def Listed (s : Set A) := ∃ l : List A, ∀ a ∈ s, a ∈ l
include em in
theorem listedImage (s : Set A) (l : List B) (R : A → B → Prop)
    (h : ∀ x ∈ s, ∃ b ∈ l, R x b)
    (inj : ∀ x y b, R x b → R y b → x = y) : Listed s := by
  induction l generalizing s with
  | nil =>
    exact ⟨[],fun a ha => by obtain ⟨_,t,_⟩ := h a ha; cases t⟩
  | cons b l ih =>
    obtain ⟨m,k⟩ := ih {x | ∃ c ∈ l, R x c} (fun _ e => e)
    rcases em (∃ x, R x b) with ⟨x,ex⟩|no
    · refine ⟨x::m,?_⟩
      intro a ha
      obtain ⟨c,t,r⟩ := h a ha
      rcases List.mem_cons.mp t with rfl|d
      · exact List.mem_cons.mpr (.inl (inj _ _ _ r ex))
      · exact List.mem_cons.mpr (.inr (k a ⟨_,d,r⟩))
    · refine ⟨m,?_⟩
      intro a ha
      obtain ⟨c,t,r⟩ := h a ha
      rcases List.mem_cons.mp t with rfl|d
      · exact (no ⟨_,r⟩).elim
      · exact k a ⟨_,d,r⟩

theorem natUnlisted : ¬ Listed (Set.univ : Set Nat) := by
  rintro ⟨l,h⟩
  have aux (m : List Nat) (n : Nat) (a : n ∈ m) : n ≤ m.sum := by
    induction m with
    | nil => cases a
    | cons b m ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp a with rfl|d
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih d) (Nat.le_add_left _ _)
  exact Nat.not_succ_le_self _ (aux l _ (h _ trivial))

include em in
theorem big (h : Endless A) : ¬ Listed (Set.univ : Set A) := by
  rintro ⟨l,t⟩
  obtain ⟨g,gi⟩ := h
  apply natUnlisted
  let w := none :: l.map some
  let f : Option A × Option A → Code A := fun v => match v with
    | (some x,some y) => encode (True,x,y)
    | _ => ⟨∅,fun _ h => False.elim h⟩
  apply listedImage em _ (w.product w) (fun i c => g i = f c) _ (fun _ _ _ a b => gi (a.trans b.symm))
  intro i _
  rcases em (∃ x : A, True) with ⟨a,_⟩|no
  · obtain ⟨⟨p,x,y⟩,e⟩ := encodeOnto em a (g i)
    have mem (z : A) : some z ∈ w := List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨z,t z trivial,rfl⟩))
    rcases em p with hp|hp
    · refine ⟨(some x,some y),List.mem_product.mpr ⟨mem x,mem y⟩,?_⟩
      rw [← e,propext (show p ↔ True from ⟨fun _ => trivial,fun _ => hp⟩)]
    · refine ⟨(none,none),List.mem_product.mpr ⟨.head _,.head _⟩,?_⟩
      rw [← e]
      exact Subtype.ext (Set.ext fun _ => ⟨fun z => (hp z.1).elim,fun z => False.elim z⟩)
  · exact ⟨(none,none),List.mem_product.mpr ⟨.head _,.head _⟩,
      Subtype.ext (Set.ext fun x => (no ⟨x,trivial⟩).elim)⟩
end Quasi

namespace Quasi
variable {A : Type} (em : ∀ P : Prop, P ∨ ¬P) (o : OrderData A)
theorem ordTrans {x y z : A} (a : o.r x y) (b : o.r y z) : o.r x z := by
  have aux (w : A) : ∀ u v, o.r u v → o.r v w → o.r w u → False := by
    induction w using o.wf.induction with
    | h w ih => exact fun u v g h k => ih v h w u k g h
  rcases o.cmp x z with rfl|t|t
  · exact (o.wf.asymmetric _ _ a b).elim
  · exact t
  · exact (aux _ _ _ a b t).elim

abbrev Key (A : Type) := A × A × A
def keyOrd := prodOrder o (prodOrder o o)
def upto (x : A) : Set A := {y | y = x ∨ o.r y x}
def seg (x : A) : Set A := {y | o.r y x}
def lowerSet (s : Set A) := ∀ x ∈ s, ∀ y, o.r y x → y ∈ s
def valid (s : Set A) (k : Key A) :=
  k.1 ∈ s ∧ k.2.1 ∈ upto o k.1 ∧ k.2.2 ∈ upto o k.1

def pool (s : Set A) (k : Key A)
    (f : ∀ j, (keyOrd o).r j k → Set A) : Set A :=
  {x | x ∈ s ∧ ∀ j h, x ∉ f j h}
def pick (s : Set A) (k : Key A)
    (f : ∀ j, (keyOrd o).r j k → Set A) : Set A :=
  {x | valid o s k ∧ x ∈ first o (pool o s k f)}
def greedy (s : Set A) : Key A → Set A := (keyOrd o).wf.fix (pick o s)
theorem greedyEq (s : Set A) (k : Key A) :
    greedy o s k = pick o s k (fun j _ => greedy o s j) :=
  WellFounded.fix_eq _ _ _
variable {s : Set A} {k j : Key A} {x y : A}
theorem greedyProps (h : x ∈ greedy o s k) :
    valid o s k ∧ x ∈ s ∧ ∀ j, (keyOrd o).r j k → x ∉ greedy o s j := by
  rw [greedyEq] at h
  exact ⟨h.1,h.2.1⟩
theorem greedySingle (h : x ∈ greedy o s k) (g : y ∈ greedy o s k) : x = y := by
  rw [greedyEq] at h g
  exact uniqueFirst o _ h.2 g.2
theorem greedyInj (h : x ∈ greedy o s k) (g : x ∈ greedy o s j) : k = j := by
  rcases (keyOrd o).cmp k j with e|l|l
  · exact e
  · exact ((greedyProps o g).2.2 _ l h).elim
  · exact ((greedyProps o h).2.2 _ l g).elim

def failKeys (s : Set A) := {k : Key A | valid o s k ∧ ¬ ∃ x, x ∈ greedy o s k}
def records (s : Set A) (k : Key A) (x : A) (j : Key A) :=
  x ∈ greedy o s j ∧ (keyOrd o).r j k

include em in
theorem exhaust (h : k ∈ failKeys o s) (d : x ∈ s) : ∃ j, records o s k x j := by
  apply (em _).resolve_right
  intro no
  have a : x ∈ pool o s k (fun j _ => greedy o s j) :=
    ⟨d,fun j l g => no ⟨j,g,l⟩⟩
  obtain ⟨z,t⟩ := hasFirst em o _ x a
  apply h.2
  exact ⟨z,by rw [greedyEq];exact ⟨h.1,t⟩⟩

theorem smallerKey (h : records o s k x j) :
    j.1 ∈ upto o k.1 ∧ j.2.1 ∈ upto o k.1 ∧ j.2.2 ∈ upto o k.1 := by
  have d := (greedyProps o h.1).1
  have e : j.1 ∈ upto o k.1 := by
    have t := h.2
    change Prod.Lex o.r (prodOrder o o).r j k at t
    cases t with
    | left _ _ l => exact Or.inr l
    | right => exact Or.inl rfl
  have sub (z) (u : z ∈ upto o j.1) : z ∈ upto o k.1 := by
    rcases u with rfl|l
    · exact e
    rcases e with t|t
    · exact Or.inr (t ▸ l)
    · exact Or.inr (ordTrans o l t)
  exact ⟨e,sub _ d.2.1,sub _ d.2.2⟩

include em in
theorem largeSeg (h : k ∈ failKeys o s) (b : ¬ Listed s) :
    ¬ Listed (seg o k.1) := by
  rintro ⟨l,t⟩
  let m := k.1::l
  have u (a) (ha : a ∈ upto o k.1) : a ∈ m :=
    List.mem_cons.mpr (Or.imp_right (t a) ha)
  apply b
  apply listedImage em _ (m.product (m.product m)) (records o s k)
  · intro z hz
    obtain ⟨i,g⟩ := exhaust em o h hz
    obtain ⟨a,c,d⟩ := smallerKey o g
    exact ⟨i,List.mem_product.mpr ⟨u _ a,List.mem_product.mpr ⟨u _ c,u _ d⟩⟩,g⟩
  · exact fun _ _ _ a c => greedySingle o a.1 c.1
end Quasi

namespace Quasi
variable {A : Type} (em : ∀ P : Prop, P ∨ ¬P) (o : OrderData A)
abbrev Plan (A : Type) := A → A → A → Prop
structure Packs (s : Set A) (p : Plan A) : Prop where
  total : ∀ a ∈ s, ∀ b ∈ s, ∃ z ∈ s, p a b z
  inj : ∀ {a b c d z}, p a b z → p c d z → a = c ∧ b = d

def second (s : Set A) := first o (s \ first o s)
def flag (s : Set A) (b : Prop) (x : A) :=
  (b ∧ x ∈ first o s) ∨ (¬b ∧ x ∈ second o s)

variable {s : Set A} {p : Plan A}
include em in
theorem two (h : ¬ Listed s) : (∃ a, a ∈ first o s) ∧ (∃ b, b ∈ second o s) := by
  have ex (t : Set A) (n : ¬ Listed t) : ∃ a, a ∈ first o t := by
    rcases em (∃ a, a ∈ t) with ⟨a,d⟩|no
    · exact hasFirst em o t a d
    · exact (n ⟨[],fun x d => (no ⟨x,d⟩).elim⟩).elim
  obtain ⟨a,d⟩ := ex s h
  refine ⟨⟨a,d⟩,ex _ ?_⟩
  rintro ⟨l,g⟩
  apply h
  refine ⟨a::l,?_⟩
  intro x hx
  apply List.mem_cons.mpr
  rcases em (x ∈ first o s) with m|m
  · exact .inl (uniqueFirst o _ m d)
  · exact .inr (g _ ⟨hx,m⟩)

include em in
theorem flagEx (h : ¬ Listed s) (b : Prop) : ∃ x ∈ s, flag o s b x := by
  obtain ⟨⟨a,d⟩,⟨c,g⟩⟩ := two em o h
  rcases em b with t|t
  · exact ⟨_,d.1,.inl ⟨t,d⟩⟩
  · exact ⟨_,g.1.1,.inr ⟨t,g⟩⟩

theorem flagInj {b c : Prop} {x : A} (u : flag o s b x) (v : flag o s c x) : b ↔ c := by
  rcases u with ⟨h,d⟩|⟨h,d⟩ <;> rcases v with ⟨g,t⟩|⟨g,t⟩
  · exact ⟨fun _ => g,fun _ => h⟩
  · exact (t.1.2 d).elim
  · exact (d.1.2 t).elim
  · exact ⟨fun e => (h e).elim,fun e => (g e).elim⟩

def shrinkOne (s : Set A) (p : Plan A) (x z : A) :=
  ∃ a b, flag o s (x ∈ s) a ∧ (x ∈ s → b = x) ∧ p a b z

include em in
theorem shrinkEx (h : ¬ Listed s) (t : Packs s p) (x : A) :
    ∃ z ∈ s, shrinkOne o s p x z := by
  obtain ⟨a,d,u⟩ := flagEx em o h (x ∈ s)
  have b : ∃ b ∈ s, x ∈ s → b = x := by
    rcases em (x ∈ s) with e|e
    · exact ⟨x,e,fun _ => rfl⟩
    · exact ⟨a,d,fun f => (e f).elim⟩
  obtain ⟨b,f,g⟩ := b
  obtain ⟨z,m,k⟩ := t.total a d b f
  exact ⟨z,m,a,b,u,g,k⟩

include em in
theorem shrinkInj {a x y z : A} (t : Packs (seg o a) p)
    (u : x ∈ upto o a) (v : y ∈ upto o a)
    (r : shrinkOne o (seg o a) p x z) (l : shrinkOne o (seg o a) p y z) : x = y := by
  obtain ⟨b,c,d,e,g⟩ := r
  obtain ⟨i,j,k,m,n⟩ := l
  obtain ⟨rfl,rfl⟩ := t.inj g n
  have eq := flagInj o d k
  rcases em (x ∈ seg o a) with h|h
  · exact (e h).symm.trans (m (eq.mp h))
  · exact (Or.resolve_right u h).trans (Or.resolve_right v (fun w => h (eq.mpr w))).symm

def squeeze (s : Set A) (k : Key A) (p : Plan A) (x z : A) :=
  let D := shrinkOne o (seg o k.1) p
  ∃ i, records o s k x i ∧ ∃ a b c d,
    D i.1 a ∧ D i.2.1 b ∧ D i.2.2 c ∧ p a b d ∧ p d c z

variable {k : Key A}
include em in
theorem squeezeEx (h : k ∈ failKeys o s) (b : ¬ Listed s) (t : Packs (seg o k.1) p)
    {x} (hx : x ∈ s) : ∃ z ∈ seg o k.1, squeeze o s k p x z := by
  obtain ⟨i,d⟩ := exhaust em o h hx
  have f := shrinkEx em o (largeSeg em o h b) t
  obtain ⟨a,ha,u⟩ := f i.1
  obtain ⟨v,hv,w⟩ := f i.2.1
  obtain ⟨c,hc,l⟩ := f i.2.2
  obtain ⟨e,he,g⟩ := t.total _ ha _ hv
  obtain ⟨z,hz,m⟩ := t.total _ he _ hc
  exact ⟨z,hz,i,d,a,v,c,e,u,w,l,g,m⟩

include em in
theorem squeezeInj (t : Packs (seg o k.1) p) {x y z}
    (r : squeeze o s k p x z) (l : squeeze o s k p y z) : x = y := by
  obtain ⟨i,d,a,b,c,e,u,v,w,g,m⟩ := r
  obtain ⟨j,d',a',b',c',e',u',v',w',g',m'⟩ := l
  obtain ⟨rfl,rfl⟩ := t.inj m m'
  obtain ⟨rfl,rfl⟩ := t.inj g g'
  obtain ⟨h,f,n⟩ := smallerKey o d
  obtain ⟨h',f',n'⟩ := smallerKey o d'
  have eq : i = j := Prod.ext (shrinkInj em o t h h' u u')
    (Prod.ext (shrinkInj em o t f f' v v') (shrinkInj em o t n n' w w'))
  subst j
  exact greedySingle o d.1 d'.1
end Quasi

namespace Quasi
variable {A : Type} (em : ∀ P : Prop, P ∨ ¬P) (o : OrderData A)
def assemble (s : Set A) (prev : ∀ a, a ∈ s → Plan A) : Plan A :=
  fun x y z =>
    ((¬ ∃ k, k ∈ failKeys o s) ∧ ∃ a, z ∈ greedy o s (a,x,y)) ∨
    ∃ k ∈ first (keyOrd o) (failKeys o s), ∃ h : k.1 ∈ s,
      let p := prev k.1 h
      ∃ u v, squeeze o s k p x u ∧ squeeze o s k p y v ∧ p u v z

include em in
theorem assembles (s : Set A) (low : lowerSet o s)
    (prev : ∀ a, a ∈ s → Plan A)
    (ih : ∀ a h, ¬ Listed (seg o a) → Packs (seg o a) (prev a h))
    (b : ¬ Listed s) : Packs s (assemble o s prev) := by
  constructor
  · intro x hx y hy
    rcases em (∃ k, k ∈ failKeys o s) with ⟨j,g⟩|no
    · obtain ⟨k,d⟩ := hasFirst em (keyOrd o) _ j g
      have hk := d.1.1.1
      have t := ih k.1 hk (largeSeg em o d.1 b)
      obtain ⟨u,hu,r⟩ := squeezeEx em o d.1 b t hx
      obtain ⟨v,hv,l⟩ := squeezeEx em o d.1 b t hy
      obtain ⟨z,hz,q⟩ := t.total _ hu _ hv
      exact ⟨z,low _ hk _ hz,.inr ⟨k,d,hk,u,v,r,l,q⟩⟩
    · have e : ∃ a, valid o s (a,x,y) := by
        rcases o.cmp x y with rfl|g|g
        · exact ⟨x,hx,Or.inl rfl,Or.inl rfl⟩
        · exact ⟨y,hy,Or.inr g,Or.inl rfl⟩
        · exact ⟨x,hx,Or.inl rfl,Or.inr g⟩
      obtain ⟨a,d⟩ := e
      have existsZ : ∃ z, z ∈ greedy o s (a,x,y) :=
        (em _).resolve_right (fun n => no ⟨_,d,n⟩)
      obtain ⟨z,hz⟩ := existsZ
      exact ⟨z,(greedyProps o hz).2.1,.inl ⟨no,a,hz⟩⟩
  · intro a b' c d z r l
    rcases r with ⟨n,x,g⟩|⟨k,h,hk,u,v,q,t,m⟩ <;>
      rcases l with ⟨n',y,g'⟩|⟨j,h',hj,u',v',q',t',m'⟩
    · have eq : (a,b') = (c,d) := congrArg Prod.snd (greedyInj o g g')
      exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    · exact (n ⟨_,h'.1⟩).elim
    · exact (n' ⟨_,h.1⟩).elim
    · have eq := uniqueFirst (keyOrd o) _ h h'
      subst j
      have p := ih _ hk (largeSeg em o h.1 b)
      obtain ⟨rfl,rfl⟩ := p.inj m m'
      exact ⟨squeezeInj em o p q q',squeezeInj em o p t t'⟩

def localPlan : A → Plan A := o.wf.fix (fun a => assemble o (seg o a))
include em in
theorem localOK (a : A) : ¬ Listed (seg o a) → Packs (seg o a) (localPlan o a) := by
  induction a using o.wf.induction with
  | h a ih =>
    have e : localPlan o a = assemble o (seg o a) (fun x _ => localPlan o x) :=
      WellFounded.fix_eq o.wf (fun y => assemble o (seg o y)) a
    rw [e]
    exact assembles em o _ (fun _ g _ l => ordTrans o l g) _ ih

def whole := assemble o Set.univ (fun x _ => localPlan o x)
include em in
theorem wholeOK (h : Endless A) : Packs Set.univ (whole o) :=
  assembles em o _ (fun _ _ _ _ => trivial) _ (fun x _ => localOK em o x) (big em h)

def rawGraph (c : Code A) (z : A) :=
  ∃ v : Prop × A × A, encode v = c ∧ ∃ a b, flag o Set.univ v.1 a ∧
    whole o v.2.1 v.2.2 b ∧ whole o a b z

def uniform : Pairing where
  graph _ r c z := z ∈ first r (rawGraph r c)
  single _ r _ c _ _ h k := uniqueFirst r (rawGraph r c) h k
  total X r h c := by
    have t := wholeOK em r h
    obtain ⟨⟨x,_⟩,_⟩ := two em r (big em h)
    obtain ⟨v,g⟩ := encodeOnto em x c
    obtain ⟨a,_,d⟩ := flagEx em r (big em h) v.1
    obtain ⟨b,_,l⟩ := t.total v.2.1 trivial v.2.2 trivial
    obtain ⟨z,_,m⟩ := t.total a trivial b trivial
    exact hasFirst em r (rawGraph r c) z ⟨v,g,a,b,d,l,m⟩
  inj X r h c d z u v := by
    obtain ⟨⟨p,x,y⟩,rfl,a,b,g,l,m⟩ := u.1
    obtain ⟨⟨q,i,j⟩,rfl,a',b',g',l',m'⟩ := v.1
    have t := wholeOK em r h
    obtain ⟨rfl,rfl⟩ := t.inj m m'
    have xx : x = i := (t.inj l l').1
    have yy : y = j := (t.inj l l').2
    have pp : p = q := propext (flagInj r g g')
    subst i j q
    rfl
include em in
theorem withoutChoice (three : Three A) :
    ¬ ∃ S : Set (Set A), Nonempty (Set A ≃ S) ∧
      ∀ U ∈ S, ∀ V ∈ S, U ≠ V → (U ∩ V).Subsingleton :=
  conditionalFamily em (uniform em) three
end Quasi

namespace Quasi

theorem infiniteFamily (em : ∀ P : Prop, P ∨ ¬P) (X : Type)
    (inf : ∀ l : List X, ∃ x : X, x ∉ l) :
    ¬ ∃ S : Set (Set X), Nonempty (Set X ≃ S) ∧
      ∀ U ∈ S, ∀ V ∈ S, U ≠ V → (U ∩ V).Subsingleton := by
  obtain ⟨a,_⟩ := inf []
  obtain ⟨b,h⟩ := inf [a]
  obtain ⟨c,k⟩ := inf [a,b]
  exact withoutChoice em ⟨a,b,c,fun t => h (List.mem_cons.mpr (.inl t.symm)),
    fun t => k (List.mem_cons.mpr (.inl t.symm)),
    fun t => k (.tail _ (List.mem_cons.mpr (.inl t.symm)))⟩

end Quasi

theorem OMA.solution : type_of% @OMA.S_mo_198950.main := Quasi.infiniteFamily
