import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-! ### Logic -/

namespace ClockTree

inductive Atom
| first
| last
| tag (b : Bool)

structure Frame where
  V : Type
  label : V → Atom → Prop
  edge : V → Bool → V → Prop

inductive Term
| unit
| mark (a : Atom)
| both (s t : Term)
| out (d : Bool) (t : Term)
| inn (d : Bool) (t : Term)

variable {A B : Frame}

def Holds (G : Frame) : Term → G.V → Prop
  | .unit, _ => True
  | .mark a, x => G.label x a
  | .both s t, x => Holds G s x ∧ Holds G t x
  | .out d t, x => ∃ y, G.edge x d y ∧ Holds G t y
  | .inn d t, x => ∃ y, G.edge y d x ∧ Holds G t y

def atoms : Term → ℕ
  | .unit => 0
  | .mark _ => 1
  | .both s t => atoms s + atoms t
  | .out _ t | .inn _ t => atoms t + 1

structure Sim (A B : Frame) (r : A.V → B.V → Prop) : Prop where
  mark : ∀ {x y}, r x y → ∀ {a}, A.label x a → B.label y a
  out : ∀ {x y}, r x y → ∀ {d u}, A.edge x d u → ∃ v, B.edge y d v ∧ r u v
  inn : ∀ {x y}, r x y → ∀ {d u}, A.edge u d x → ∃ v, B.edge v d y ∧ r u v

theorem Sim.holds {r : A.V → B.V → Prop} (h : Sim A B r) (t : Term) {x y}
    (hxy : r x y) (hxt : Holds A t x) : Holds B t y := by
  induction t generalizing x y with
  | unit => trivial
  | mark a => exact h.mark hxy hxt
  | both _ _ ih jh => exact ⟨ih hxy hxt.1, jh hxy hxt.2⟩
  | out d _ ih =>
    obtain ⟨u, hu, ht⟩ := hxt
    obtain ⟨v, hv, hv'⟩ := h.out hxy hu
    exact ⟨v,hv,ih hv' ht⟩
  | inn d _ ih =>
    obtain ⟨u, hu, ht⟩ := hxt
    obtain ⟨v, hv, hv'⟩ := h.inn hxy hu
    exact ⟨v,hv,ih hv' ht⟩

structure Hom (A B : Frame) where
  f : A.V → B.V
  mark : ∀ {x a}, A.label x a → B.label (f x) a
  edge : ∀ {x d y}, A.edge x d y → B.edge (f x) d (f y)

theorem Hom.holds (h : Hom A B) (t : Term) {x} (ht : Holds A t x) :
    Holds B t (h.f x) := by
  have hs : Sim A B (fun u v => h.f u = v) := by
    constructor
    · rintro u _ rfl a ha
      exact h.mark ha
    · rintro u _ rfl d w hw
      exact ⟨_,h.edge hw,rfl⟩
    · rintro u _ rfl d w hw
      exact ⟨_,h.edge hw,rfl⟩
  exact hs.holds t rfl ht

def pair (A B : Frame) : Frame where
  V := A.V × B.V
  label x a := A.label x.1 a ∧ B.label x.2 a
  edge x d y := A.edge x.1 d y.1 ∧ B.edge x.2 d y.2

theorem holds_pair (t : Term) (x : A.V) (y : B.V) :
    Holds (pair A B) t (x,y) ↔ Holds A t x ∧ Holds B t y := by
  induction t generalizing x y with
  | unit => exact ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩
  | mark _ => rfl
  | both s t ih jh =>
    simp only [Holds,ih,jh]
    tauto
  | out d _ ih =>
    constructor
    · rintro ⟨⟨a,b⟩,⟨ea,eb⟩,ht⟩
      exact ⟨⟨a,ea,((ih a b).mp ht).1⟩,⟨b,eb,((ih a b).mp ht).2⟩⟩
    · rintro ⟨⟨a,ea,ha⟩,⟨b,eb,hb⟩⟩
      exact ⟨(a,b),⟨ea,eb⟩,(ih a b).mpr ⟨ha,hb⟩⟩
  | inn d _ ih =>
    constructor
    · rintro ⟨⟨a,b⟩,⟨ea,eb⟩,ht⟩
      exact ⟨⟨a,ea,((ih a b).mp ht).1⟩,⟨b,eb,((ih a b).mp ht).2⟩⟩
    · rintro ⟨⟨a,ea,ha⟩,⟨b,eb,hb⟩⟩
      exact ⟨(a,b),⟨ea,eb⟩,(ih a b).mpr ⟨ha,hb⟩⟩

def pack {I : Type} (F : I → Frame) : Frame where
  V := (i : I) → (F i).V
  label x a := ∀ i, (F i).label (x i) a
  edge x d y := ∀ i, (F i).edge (x i) d (y i)

theorem holds_pack {I : Type} (F : I → Frame) (t : Term) (x : (pack F).V) :
    Holds (pack F) t x ↔ ∀ i, Holds (F i) t (x i) := by
  induction t generalizing x with
  | unit => exact ⟨fun _ _ => trivial,fun _ => trivial⟩
  | mark _ => rfl
  | both s t ih jh =>
    simp only [Holds,ih,jh]
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  | out d s ih =>
    constructor
    · rintro ⟨u,hu,ht⟩ i
      exact ⟨_,hu i,(ih u).mp ht i⟩
    · intro h
      have e : ∀ i, ∃ y, (F i).edge (x i) d y ∧ Holds (F i) s y := h
      choose y hy ty using e
      exact ⟨y,hy,(ih y).mpr ty⟩
  | inn d s ih =>
    constructor
    · rintro ⟨u,hu,ht⟩ i
      exact ⟨_,hu i,(ih u).mp ht i⟩
    · intro h
      have e : ∀ i, ∃ y, (F i).edge y d (x i) ∧ Holds (F i) s y := h
      choose y hy ty using e
      exact ⟨y,hy,(ih y).mpr ty⟩

end ClockTree

/-! ### Layer -/

namespace ClockTree

abbrev Word := List Bool

def line : Frame where
  V := Word × Word
  label x
    | .first => x.1 = []
    | .last => x.2 = []
    | .tag _ => True
  edge x d y := x.2 = d :: y.2 ∧ y.1 = d :: x.1

def paint : Frame where
  V := Option Bool
  label t
    | .first | .last => True
    | .tag a => t = none ∨ t = some a
  edge x _ y := x = none ∨ y ≠ none

abbrev layers := pair line paint

def pos (p s : Word) (a : Option Bool) : layers.V := ((p,s),a)
def root (s : Word) : layers.V := pos [] s (some false)
def tags := Term.both (.mark (.tag false)) (.mark (.tag true))

def left : Word → Term
  | [] => .both tags (.mark .first)
  | d :: p => .both tags (.inn d (left p))

def right : Word → Term
  | [] => .both tags (.mark .last)
  | d :: s => .both tags (.out d (right s))

def hub (p s : Word) : Term := .both (left p) (right s)

def history (s : Word) : Word → Term
  | [] => .mark .first
  | d :: p => .inn d (hub p (d :: s))

def regular (a : Bool) (p : Word) : Word → Term
  | [] => .both (.mark (.tag a)) (.both (history [] p) (.mark .last))
  | d :: s => .both (.mark (.tag a))
      (.both (history (d::s) p)
        (.both (.out d (regular false (d::p) s)) (.out d (regular true (d::p) s))))

def witness (s : Word) := regular false [] s

variable {D : Frame} {p s : Word} {x : D.V} {d : Bool}

theorem left_tags (h : Holds D (left p) x) : Holds D tags x := by
  cases p <;> exact h.1

theorem right_tags (h : Holds D (right s) x) : Holds D tags x := by
  cases s <;> exact h.1

theorem hub_out (h : Holds D (hub p (d::s)) x) :
    ∃ y, D.edge x d y ∧ Holds D (hub (d::p) s) y := by
  obtain ⟨y,e,g⟩ := h.2.2
  exact ⟨y,e,⟨right_tags g, x,e,h.1⟩,g⟩

theorem hub_in (h : Holds D (hub (d::p) s) x) :
    ∃ y, D.edge y d x ∧ Holds D (hub p (d::s)) y := by
  obtain ⟨y,e,g⟩ := h.1.2
  exact ⟨y,e,g,left_tags g,x,e,h.2⟩

theorem regular_in {a : Bool} (h : Holds D (regular a (d::p) s) x) :
    ∃ y, D.edge y d x ∧ Holds D (hub p (d::s)) y := by
  cases s <;> exact h.2.1

theorem regular_out {a : Bool} (h : Holds D (regular a p (d::s)) x) (b : Bool) :
    ∃ y, D.edge x d y ∧ Holds D (regular b (d::p) s) y := by
  cases b
  · exact h.2.2.1
  · exact h.2.2.2

def cover (D : Frame) (v : layers.V) (x : D.V) : Prop :=
  Holds D (hub v.1.1 v.1.2) x ∨
  ∃ a, v.2 = some a ∧ Holds D (regular a v.1.1 v.1.2) x

theorem covered (D : Frame) : Sim layers D (cover D) := by
  constructor
  · rintro ⟨⟨p,s⟩,a⟩ x h c hc
    change Holds D (hub p s) x ∨ ∃ b, a = some b ∧ Holds D (regular b p s) x at h
    cases c with
    | first =>
      have hp : p = [] := hc.1
      subst p
      rcases h with h | ⟨b,_,h⟩
      · exact h.1.2
      · cases s <;> exact h.2.1
    | last =>
      have hs : s = [] := hc.1
      subst s
      rcases h with h | ⟨b,_,h⟩
      · exact h.2.2
      · exact h.2.2
    | tag b =>
      rcases h with h | ⟨c,rfl,h⟩
      · have g := left_tags h.1
        cases b
        · exact g.1
        · exact g.2
      · have he : some c = none ∨ some c = some b := hc.2
        obtain rfl := Option.some.inj (he.resolve_left (by simp))
        cases s <;> exact h.1
  · rintro ⟨⟨p,s⟩,a⟩ x h d ⟨⟨q,r⟩,b⟩ e
    have es : s = d :: r := e.1.1
    have eq : q = d :: p := e.1.2
    subst s q
    change Holds D (hub p (d::r)) x ∨ ∃ c, a = some c ∧ Holds D (regular c p (d::r)) x at h
    rcases h with h | ⟨c,rfl,h⟩
    · obtain ⟨y,u,g⟩ := hub_out h
      exact ⟨y,u,.inl g⟩
    · have hb : some c = none ∨ b ≠ none := e.2
      cases b with
      | none => exact False.elim (hb.elim (by simp) (fun h => h rfl))
      | some b =>
        obtain ⟨y,u,g⟩ := regular_out h b
        exact ⟨y,u,.inr ⟨b,rfl,g⟩⟩
  · rintro ⟨⟨p,s⟩,a⟩ x h d ⟨⟨q,r⟩,b⟩ e
    have er : r = d :: s := e.1.1
    have ep : p = d :: q := e.1.2
    subst p r
    change Holds D (hub (d::q) s) x ∨ ∃ c, a = some c ∧ Holds D (regular c (d::q) s) x at h
    rcases h with h | ⟨c,_,h⟩
    · obtain ⟨y,u,g⟩ := hub_in h
      exact ⟨y,u,.inl g⟩
    · obtain ⟨y,u,g⟩ := regular_in h
      exact ⟨y,u,.inl g⟩

theorem maximal (t : Term) (w : Word) (ht : Holds layers t (root w))
    (h : Holds D (witness w) x) : Holds D t x :=
  (covered D).holds (x:=root w) t (.inr ⟨false,rfl,h⟩) ht

theorem tags_base (p s : Word) : Holds layers tags (pos p s none) :=
  ⟨⟨trivial,.inl rfl⟩,trivial,.inl rfl⟩

theorem left_base (p s : Word) : Holds layers (left p) (pos p s none) := by
  induction p generalizing s with
  | nil => exact ⟨tags_base _ _,rfl,trivial⟩
  | cons d p ih =>
    exact ⟨tags_base _ _,pos p (d::s) none,⟨⟨rfl,rfl⟩,.inl rfl⟩,ih _⟩

theorem right_base (p s : Word) : Holds layers (right s) (pos p s none) := by
  induction s generalizing p with
  | nil => exact ⟨tags_base _ _,rfl,trivial⟩
  | cons d s ih =>
    exact ⟨tags_base _ _,pos (d::p) s none,⟨⟨rfl,rfl⟩,.inl rfl⟩,ih _⟩

theorem history_base (p s : Word) (a : Bool) :
    Holds layers (history s p) (pos p s (some a)) := by
  cases p with
  | nil => exact ⟨rfl,trivial⟩
  | cons d p =>
    exact ⟨pos p (d::s) none,⟨⟨rfl,rfl⟩,.inl rfl⟩,left_base _ _,right_base _ _⟩

theorem regular_base (p s : Word) (a : Bool) :
    Holds layers (regular a p s) (pos p s (some a)) := by
  induction s generalizing p a with
  | nil => exact ⟨⟨trivial,.inr rfl⟩,history_base _ _ _,rfl,trivial⟩
  | cons d s ih =>
    refine ⟨⟨trivial,.inr rfl⟩,history_base _ _ _,?_,?_⟩
    · exact ⟨pos (d::p) s (some false),⟨⟨rfl,rfl⟩,.inr (Option.some_ne_none _)⟩,ih _ _⟩
    · exact ⟨pos (d::p) s (some true),⟨⟨rfl,rfl⟩,.inr (Option.some_ne_none _)⟩,ih _ _⟩

end ClockTree

/-! ### Size -/

namespace ClockTree

def liftHub : Hom layers layers where
  f x := (x.1,none)
  mark := by
    intro x a h
    refine ⟨h.1,?_⟩
    cases a with
    | tag _ => exact .inl rfl
    | _ => trivial
  edge h := ⟨h.1,.inl rfl⟩

def test (w : Word) : Frame where
  V := layers.V × Word
  label x a := layers.label x.1 a ∧ (x.1.2 = none ∨ x.1.1.2 ≠ [] ∨ x.2 ≠ w)
  edge x d y := layers.edge x.1 d y.1 ∧
    (x.1.2 = none ∨ ∃ b, y.1.2 = some b ∧ y.2 = x.2 ++ [b])

theorem lift_out {x y : layers.V} {d : Bool} (e : layers.edge x d y) (z : Word) :
    ∃ u, ∀ w, (test w).edge (x,z) d (y,u) := by
  rcases e.2 with h | h
  · exact ⟨[],fun _ => ⟨e,.inl h⟩⟩
  · obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp h
    exact ⟨z ++ [b],fun _ => ⟨e,.inr ⟨b,hb,rfl⟩⟩⟩

theorem lift_in {x y : layers.V} {d : Bool} (e : layers.edge y d x) (z w : Word) :
    (test w).edge (liftHub.f y,[]) d (x,z) :=
  ⟨⟨e.1,.inl rfl⟩,.inl rfl⟩

theorem follow {w p s z : Word} {a d b : Bool}
    (h : Holds (test w) (regular a p (d::s)) (pos p (d::s) (some a),z)) :
    Holds (test w) (regular b (d::p) s) (pos (d::p) s (some b), z ++ [b]) := by
  obtain ⟨⟨⟨⟨q,r⟩,c⟩,u⟩,e,g⟩ := regular_out h b
  have he : (some a : Option Bool) = none ∨ ∃ t, c = some t ∧ u = z ++ [t] := e.2
  obtain ⟨t,hc,hu⟩ := he.resolve_left (Option.some_ne_none _)
  have eq : q = d :: p := e.1.1.2
  have er : d::s = d::r := e.1.1.1
  have er' := (List.cons.inj er).2
  subst q r c u
  have ht : (some t : Option Bool) = none ∨ some t = some b := by
    cases s <;> exact g.1.1.2
  obtain rfl := Option.some.inj (ht.resolve_left (Option.some_ne_none _))
  exact g

theorem survive {w p s z : Word} {a : Bool}
    (h : Holds (test w) (regular a p s) (pos p s (some a),z))
    (v : Word) (hl : v.length = s.length) : z ++ v ≠ w := by
  induction s generalizing p z a v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp hl
    have ht : (some a : Option Bool) = none ∨ ([] : Word) ≠ [] ∨ z ≠ w := h.1.2
    simpa only [hv,List.append_nil] using
      ((ht.resolve_left (Option.some_ne_none _)).resolve_left (not_not_intro rfl))
  | cons d s ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      have hx := ih (follow (b:=b) h) v (Nat.succ.inj hl)
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hx

def big (t : Term) (w : Word) : Prop :=
  ∀ (M : Frame) (x : M.V), Holds M t x → Holds M (witness w) x

end ClockTree

/-! ### Colors -/

namespace ClockTree

def Past (D : Frame) (x : D.V) := ∃ w, Holds D (left w) x
def Future (D : Frame) (x : D.V) := ∃ w, Holds D (right w) x
def support (D : Frame) (x : D.V) :=
  D.label x .first ∨ ∃ y d, D.edge y d x ∧ Past D y ∧ Future D y

inductive Good (D : Frame) : D.V → Prop
| halt {x} : support D x → D.label x .last → Good D x
| fork {x y z d e} : support D x →
    D.edge x d y → D.label y (.tag false) → Good D y →
    D.edge x e z → D.label z (.tag true) → Good D z → Good D x

abbrev Hue := Fin 12 → Prop
def ident : Atom → Fin 12
  | .first => 0
  | .last => 1
  | .tag false => 2
  | .tag true => 3

def Closed (c : Hue) : Prop :=
  (c 2 → c 3 → c 0 ∨ c 7 → c 4) ∧
  (c 2 → c 3 → c 1 ∨ c 9 → c 5) ∧
  (c 0 ∨ c 8 → c 1 ∨ (c 10 ∧ c 11) → c 6)

def arrow (c b : Hue) : Prop :=
  (c 4 → b 7) ∧ (c 4 → c 5 → b 8) ∧ (b 5 → c 9) ∧
  (b 2 → b 6 → c 10) ∧ (b 3 → b 6 → c 11)

def neg : Frame where
  V := {c : Hue // Closed c}
  label c a := c.1 (ident a)
  edge c _ b := arrow c.1 b.1

theorem neg_finite : Finite neg.V := by
  change Finite {c : Hue // Closed c}
  infer_instance

theorem neg_active (c : neg.V) : ∃ b, neg.edge c false b := by
  let sink : Hue := fun i => i = 7 ∨ i = 8
  have h2 : ¬sink 2 := by decide
  have he : ¬(sink 1 ∨ sink 10 ∧ sink 11) := by decide
  have hc : Closed sink :=
    ⟨fun g => False.elim (h2 g),fun g => False.elim (h2 g),fun _ g => False.elim (he g)⟩
  refine ⟨⟨sink,hc⟩,fun _ => .inl rfl,fun _ _ => .inr rfl,?_,?_,?_⟩
  · exact fun g => False.elim ((show ¬sink 5 by decide) g)
  · exact fun g => False.elim ((show ¬sink 2 by decide) g)
  · exact fun g => False.elim ((show ¬sink 3 by decide) g)

def Allows (t : Term) := ∀ c : neg.V, Holds neg t c → c.1 2 ∧ c.1 6

def color (D : Frame) (x : D.V) : Hue := fun i =>
  match i.val with
  | 0 => D.label x .first
  | 1 => D.label x .last
  | 2 => D.label x (.tag false)
  | 3 => D.label x (.tag true)
  | 4 => Past D x
  | 5 => Future D x
  | 6 => Good D x
  | 7 => ∃ y d, D.edge y d x ∧ Past D y
  | 8 => ∃ y d, D.edge y d x ∧ Past D y ∧ Future D y
  | 9 => ∃ y d, D.edge x d y ∧ Future D y
  | 10 => ∃ y d, D.edge x d y ∧ D.label y (.tag false) ∧ Good D y
  | _ => ∃ y d, D.edge x d y ∧ D.label y (.tag true) ∧ Good D y

theorem color_closed (D : Frame) (x : D.V) : Closed (color D x) := by
  refine ⟨?_,?_,?_⟩
  · intro ha hb h
    rcases h with first | ⟨y,d,e,p,hp⟩
    · exact ⟨[],⟨ha,hb⟩,first⟩
    · exact ⟨d::p,⟨ha,hb⟩,y,e,hp⟩
  · intro ha hb h
    rcases h with last | ⟨y,d,e,q,hq⟩
    · exact ⟨[],⟨ha,hb⟩,last⟩
    · exact ⟨d::q,⟨ha,hb⟩,y,e,hq⟩
  · intro g h
    rcases h with last | ⟨⟨y,d,e,a,y'⟩,⟨z,f,v,b,z'⟩⟩
    · exact Good.halt g last
    · exact Good.fork g e a y' v b z'

def toColor (D : Frame) : Hom D neg where
  f x := ⟨color D x,color_closed D x⟩
  mark := by
    intro x a h
    cases a with
    | tag b => cases b <;> exact h
    | _ => exact h
  edge := by
    intro x d y e
    exact ⟨fun a => ⟨x,d,e,a⟩,fun a b => ⟨x,d,e,a,b⟩,fun b => ⟨y,d,e,b⟩,
      fun a b => ⟨y,d,e,a,b⟩,fun a b => ⟨y,d,e,a,b⟩⟩

theorem closure {t : Term} (ok : Allows t) (D : Frame) (x : D.V) (h : Holds D t x) :
    D.label x (.tag false) ∧ Good D x :=
  ok _ ((toColor D).holds t h)

theorem neg_left {p : Word} {c : neg.V} (h : Holds neg (left p) c) : c.1 4 := by
  induction p generalizing c with
  | nil => exact c.2.1 h.1.1 h.1.2 (.inl h.2)
  | cons d p ih =>
    obtain ⟨y,e,g⟩ := h.2
    exact c.2.1 h.1.1 h.1.2 (.inr (e.1 (ih g)))

theorem neg_right {p : Word} {c : neg.V} (h : Holds neg (right p) c) : c.1 5 := by
  induction p generalizing c with
  | nil => exact c.2.2.1 h.1.1 h.1.2 (.inl h.2)
  | cons d p ih =>
    obtain ⟨y,e,g⟩ := h.2
    exact c.2.2.1 h.1.1 h.1.2 (.inr (e.2.2.1 (ih g)))

theorem neg_hist {p s : Word} {c : neg.V} (h : Holds neg (history s p) c) :
    c.1 0 ∨ c.1 8 := by
  cases p with
  | nil => exact .inl h
  | cons d p =>
    obtain ⟨y,e,g⟩ := h
    exact .inr (e.2.1 (neg_left g.1) (neg_right g.2))

theorem neg_regular {p s : Word} {c : neg.V} {a : Bool}
    (h : Holds neg (regular a p s) c) : neg.label c (.tag a) ∧ c.1 6 := by
  induction s generalizing a p c with
  | nil => exact ⟨h.1,c.2.2.2 (neg_hist h.2.1) (.inl h.2.2)⟩
  | cons d s ih =>
    obtain ⟨y,e,g⟩ := h.2.2.1
    obtain ⟨z,f,k⟩ := h.2.2.2
    have hy := ih g
    have hz := ih k
    exact ⟨h.1,c.2.2.2 (neg_hist h.2.1)
      (.inr ⟨e.2.2.2.1 hy.1 hy.2, f.2.2.2.2 hz.1 hz.2⟩)⟩

theorem allows_witness (w : Word) : Allows (witness w) :=
  fun _ h => neg_regular (p:=[]) (s:=w) (a:=false) h

end ClockTree

/-! ### Force -/

namespace ClockTree

theorem pinL {x : layers.V} {v : Word} (h : Holds layers (left v) x) : x.1.1 = v := by
  induction v generalizing x with
  | nil => exact h.2.1
  | cons d v ih =>
    obtain ⟨y,e,g⟩ := h.2
    exact e.1.2.trans (congrArg (d :: ·) (ih g))

theorem pinR {x : layers.V} {v : Word} (h : Holds layers (right v) x) : x.1.2 = v := by
  induction v generalizing x with
  | nil => exact h.2.1
  | cons d v ih =>
    obtain ⟨y,e,g⟩ := h.2
    exact e.1.1.trans (congrArg (d :: ·) (ih g))

variable {D : Frame}

theorem pinSupport {x : (pair layers D).V} (h : support (pair layers D) x) :
    Holds D (history x.1.1.2 x.1.1.1) x.2 := by
  rcases h with a | ⟨y,d,e,⟨p,hp⟩,⟨s,hs⟩⟩
  · have e : x.1.1.1 = [] := a.1.1
    rw [e]
    exact a.2
  · obtain ⟨hy,hv⟩ := (holds_pair _ y.1 y.2).mp hp
    obtain ⟨hz,hu⟩ := (holds_pair _ y.1 y.2).mp hs
    have ea : x.1.1.1 = d :: p := e.1.1.2.trans (congrArg (d :: ·) (pinL hy))
    have eb : d :: x.1.1.2 = s := e.1.1.1.symm.trans (pinR hz)
    rw [ea]
    refine ⟨y.2,e.2,hv,?_⟩
    rw [eb]
    exact hu

theorem pinGood {x : (pair layers D).V} (g : Good (pair layers D) x) {b : Bool}
    (a : D.label x.2 (.tag b)) : Holds D (regular b x.1.1.1 x.1.1.2) x.2 := by
  induction g generalizing b with
  | @halt x h e =>
    have he : x.1.1.2 = [] := e.1.1
    have hb := pinSupport h
    rw [he] at hb ⊢
    exact ⟨a,hb,e.2⟩
  | @fork x y z d f h e ay _ k az _ iy iz =>
    have he : x.1.1.2 = d::y.1.1.2 := e.1.1.1
    have k' : x.1.1.2 = f::z.1.1.2 := k.1.1.1
    obtain ⟨rfl,hz⟩ := List.cons.inj (he.symm.trans k')
    have ey : y.1.1.1 = d::x.1.1.1 := e.1.1.2
    have ez : z.1.1.1 = d::x.1.1.1 := k.1.1.2
    have hback := pinSupport h
    have hy := iy ay.2
    have hr := iz az.2
    rw [he] at hback ⊢
    rw [ey] at hy
    rw [ez,←hz] at hr
    exact ⟨a,hback,⟨_,e.2,hy⟩,_,k.2,hr⟩

theorem force {t : Term} {w : Word} (ok : Allows t) (h : Holds layers t (root w)) :
    big t w := by
  intro D x hx
  have hp := (holds_pair t (root w) x).mpr ⟨h,hx⟩
  have hc := closure ok _ _ hp
  exact pinGood (D:=D) hc.2 (b:=false) hc.1.2

def Fits (w : Word) (t : Term) := Holds layers t (root w) ∧ Allows t

theorem witness_fits (w : Word) : Fits w (witness w) :=
  ⟨regular_base [] w false, allows_witness w⟩

def Equivalent (t q : Term) :=
  ∀ D : Frame, ∀ x : D.V, Holds D t x ↔ Holds D q x

theorem unique {t : Term} {w : Word} (h : Fits w t) : Equivalent t (witness w) := by
  intro D x
  exact ⟨force h.2 h.1 D x,maximal t w h.1⟩

end ClockTree

/-! ### Trail -/

namespace ClockTree

def revF (D : Frame) : Frame where
  V := D.V
  label := D.label
  edge x d y := D.edge y d x

variable {D : Frame} {a b c l r : D.V} {p s : Word} {d : Bool}

structure Tight (D : Frame) (a : D.V) (d : Bool) (b : D.V) : Prop where
  edge : D.edge a d b
  out : ∀ {e x}, D.edge a e x → e = d ∧ x = b
  inn : ∀ {e x}, D.edge x e b → e = d ∧ x = a

theorem Tight.rev (h : Tight D a d b) : Tight (revF D) b d a := ⟨h.edge,h.inn,h.out⟩

inductive Trail (D : Frame) : D.V → Word → D.V → Prop
| nil (x) : Trail D x [] x
| cons {x b y w z} : Tight D x b y → Trail D y w z → Trail D x (b::w) z

theorem Trail.append (h : Trail D a p b) (k : Trail D b s c) : Trail D a (p ++ s) c := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact .cons e (ih k)

theorem Tight.one (h : Tight D a d b) : Trail D a [d] b := .cons h (.nil b)

theorem Trail.zero (h : Trail D a [] b) : a = b := by cases h; rfl

theorem Trail.pop (h : Trail D a (d::s) b) :
    ∃ x, Tight D a d x ∧ Trail D x s b := by
  cases h with
  | cons e g => exact ⟨_,e,g⟩

structure Ends (D : Frame) (l r : D.V) : Prop where
  fst : D.label l .first
  lst : D.label r .last
  tags : ∀ x b, D.label x (.tag b)
  nolast : ∀ {x b y}, D.edge x b y → ¬D.label x .last
  nofirst : ∀ {x b y}, D.edge x b y → ¬D.label y .first

def cut (D : Frame) (l r x : D.V) (v : line.V) :=
  Trail (revF D) x v.1 l ∧ Trail D x v.2 r

theorem Ends.forward (h : Ends D l r) : Sim D line (cut D l r) := by
  constructor
  · rintro x ⟨p,s⟩ ⟨hp,hs⟩ m ht
    cases m with
    | first =>
      cases p with
      | nil => rfl
      | cons b p =>
        obtain ⟨y,e,_⟩ := hp.pop
        exact (h.nofirst e.edge ht).elim
    | last =>
      cases s with
      | nil => rfl
      | cons b s =>
        obtain ⟨y,e,_⟩ := hs.pop
        exact (h.nolast e.edge ht).elim
    | tag => trivial
  · rintro x ⟨p,s⟩ ⟨hp,hs⟩ b y e
    cases s with
    | nil =>
      have g : x = r := hs.zero
      subst x
      exact (h.nolast e h.lst).elim
    | cons f s =>
      obtain ⟨v,u,hv⟩ := hs.pop
      obtain ⟨rfl,rfl⟩ := u.out e
      exact ⟨(b::p,s),⟨rfl,rfl⟩,.cons u.rev hp,hv⟩
  · rintro x ⟨p,s⟩ ⟨hp,hs⟩ b y e
    cases p with
    | nil =>
      have g : x = l := hp.zero
      subst x
      exact (h.nofirst e h.fst).elim
    | cons f p =>
      obtain ⟨v,u,hv⟩ := hp.pop
      obtain ⟨rfl,rfl⟩ := u.out e
      exact ⟨(p,b::s),⟨rfl,rfl⟩,hv,.cons u.rev hs⟩

theorem Ends.reverse (h : Ends D l r) : Sim line D (fun v x => cut D l r x v) := by
  constructor
  · rintro ⟨p,s⟩ x ⟨hp,hs⟩ m hm
    cases m with
    | first =>
      have e : p = [] := hm
      subst p
      have g : x = l := hp.zero
      exact g.symm ▸ h.fst
    | last =>
      have e : s = [] := hm
      subst s
      have g : x = r := hs.zero
      exact g.symm ▸ h.lst
    | tag => exact h.tags _ _
  · rintro ⟨p,s⟩ x ⟨hp,hs⟩ b ⟨q,u⟩ e
    have es : s = b :: u := e.1
    have eq : q = b :: p := e.2
    subst s q
    obtain ⟨y,g,hy⟩ := hs.pop
    exact ⟨y,g.edge,.cons g.rev hp,hy⟩
  · rintro ⟨p,s⟩ x ⟨hp,hs⟩ b ⟨q,u⟩ e
    have eu : u = b :: s := e.1
    have ep : p = b :: q := e.2
    subst u p
    obtain ⟨y,g,hy⟩ := hp.pop
    exact ⟨y,g.edge,hy,.cons g.rev hs⟩

theorem trace_equiv (h : Ends D l r) (w : Word) (tr : Trail D l w r) (t : Term) :
    Holds D t l ↔ Holds line t ([],w) := by
  have g : cut D l r l ([],w) := ⟨.nil _,tr⟩
  exact ⟨h.forward.holds t g,h.reverse.holds t g⟩

end ClockTree

/-! ### Clock -/

namespace ClockTree

abbrev Bit (k : ℕ) := Fin (k+1)

structure Cell (k : ℕ) where
  carry : Bool
  slot : Fin (k+2)
  value : Bool

variable {k : ℕ}

theorem cell_eq {x y : Cell k} (a : x.carry = y.carry)
    (b : x.slot.val = y.slot.val) (c : x.value = y.value) : x = y := by
  cases x; cases y
  cases a
  cases (Fin.ext b)
  cases c
  rfl

theorem cell_card (k : ℕ) :
    ∃ f : Cell k → Bool × Fin (k+2) × Bool, Function.Injective f := by
  refine ⟨fun x => (x.carry,x.slot,x.value),?_⟩
  intro x y h
  obtain ⟨a,g⟩ := Prod.mk.inj h
  obtain ⟨b,c⟩ := Prod.mk.inj g
  exact cell_eq a (congrArg Fin.val b) c

def move (j : Bit k) (x : Cell k) (d : Bool) (y : Cell k) : Prop :=
  x.slot.val ≤ k ∧
  if x.carry then
    y.carry = !d ∧ y.slot.val = x.slot.val + (if d then 0 else 1) ∧
    (x.slot.val = j.val → x.value = !d) ∧
    y.value = (if x.slot.val = j.val then d else x.value)
  else
    d = false ∧ y.carry = decide (x.slot.val = 0) ∧ y.slot.val = x.slot.val - 1 ∧
    y.value = x.value ∧ (x.slot.val = j.val + 1 → x.value = false)

def slotFrame (j : Bit k) : Frame where
  V := Cell k
  label x
    | .first => x.carry = false ∧ x.slot.val = k ∧ x.value = false
    | .last => x.carry = true ∧ x.slot.val = k+1
    | .tag _ => True
  edge := move j

abbrev timer (k : ℕ) := pack (@slotFrame k)

abbrev Tape := ℕ → Bool

def snap (k : ℕ) (b : Bool) (i : ℕ) (s : Tape) : (timer k).V :=
  fun j => ⟨b, ⟨min i (k+1),by omega⟩, s j.val⟩

def center (k i : ℕ) : Bit k := ⟨min i k,by omega⟩

theorem central (k i : ℕ) (b : Bool) (s : Tape) :
    ((snap k b i s (center k i)) : Cell k).slot.val ≤ k →
      ((snap k b i s (center k i)) : Cell k).slot.val = (center k i).val := by
  change min i (k+1) ≤ k → min i (k+1) = min i k
  omega

variable {j : Bit k} {x y z : Cell k} {d : Bool}

theorem local_out (a : move j x d y) (b : move j x d z) : y = z := by
  unfold move at a b
  split at a <;> rename_i h
  · rw [if_pos h] at b
    exact cell_eq (a.2.1.trans b.2.1.symm) (a.2.2.1.trans b.2.2.1.symm)
      (a.2.2.2.2.trans b.2.2.2.2.symm)
  · rw [if_neg h] at b
    exact cell_eq (a.2.2.1.trans b.2.2.1.symm) (a.2.2.2.1.trans b.2.2.2.1.symm)
      (a.2.2.2.2.1.trans b.2.2.2.2.1.symm)

theorem local_in (a : move j x d y) (b : move j z d y) : x = z := by
  have hc : x.carry = z.carry := by
    by_contra ne
    cases hx : x.carry <;> cases hz : z.carry <;> simp [hx,hz] at ne
    · simp only [move,hx,Bool.false_eq_true,if_false] at a
      simp only [move,hz,if_true] at b
      have hd := a.2.1
      subst d
      have hh := a.2.2.1.symm.trans b.2.1
      simp only [Bool.not_false,decide_eq_true_eq] at hh
      have he := a.2.2.2.1.symm.trans b.2.2.1
      simp at he
      omega
    · simp only [move,hz,Bool.false_eq_true,if_false] at b
      simp only [move,hx,if_true] at a
      have hd := b.2.1
      subst d
      have hh := b.2.2.1.symm.trans a.2.1
      simp only [Bool.not_false,decide_eq_true_eq] at hh
      have he := b.2.2.2.1.symm.trans a.2.2.1
      simp at he
      omega
  cases hx : x.carry
  · simp only [move,←hc,hx,Bool.false_eq_true,if_false] at a b
    have hh := a.2.2.1.symm.trans b.2.2.1
    have he := a.2.2.2.1.symm.trans b.2.2.2.1
    have hm : x.slot.val = 0 ↔ z.slot.val = 0 :=
      ⟨fun u => of_decide_eq_true (hh.symm.trans (decide_eq_true u)),
       fun u => of_decide_eq_true (hh.trans (decide_eq_true u))⟩
    exact cell_eq hc (by omega) (a.2.2.2.2.1.symm.trans b.2.2.2.2.1)
  · simp only [move,←hc,hx,if_true] at a b
    have he := Nat.add_right_cancel (a.2.2.1.symm.trans b.2.2.1)
    apply cell_eq hc he
    by_cases h : x.slot.val = j.val
    · exact (a.2.2.2.1 h).trans (b.2.2.2.1 (he.symm.trans h)).symm
    · have hv := a.2.2.2.2.symm.trans b.2.2.2.2
      simpa only [←he,if_neg h] using hv

theorem out_digit (e : move j x d y) (h : x.slot.val ≤ k → x.slot.val = j.val) :
    d = if x.carry then !x.value else false := by
  have h' := h e.1
  cases hx : x.carry
  · simp only [move,hx,Bool.false_eq_true,if_false] at e ⊢
    exact e.2.1
  · simp only [move,hx,if_true] at e ⊢
    simp [e.2.2.2.1 h']

theorem in_digit (e : move j x d y) (h : y.slot.val ≤ k → y.slot.val = j.val) :
    d = if y.carry then false else y.value := by
  cases hx : x.carry
  · simp only [move,hx,Bool.false_eq_true,if_false] at e
    rw [e.2.1,e.2.2.1]
    split
    · rfl
    · rename_i g
      have z : x.slot.val ≠ 0 := fun a => g (decide_eq_true a)
      have m := e.2.2.2.1
      have u := h (by have := e.1; omega)
      exact (e.2.2.2.2.1.trans (e.2.2.2.2.2 (by omega))).symm
  · simp only [move,hx,if_true] at e
    rw [e.2.1]
    cases d
    · rfl
    · have m : y.slot.val = x.slot.val := by simpa using e.2.2.1
      have u := h (m ▸ e.1)
      simpa only [Bool.not_true,Bool.false_eq_true,if_false,if_pos (m.symm.trans u)]
        using e.2.2.2.2.symm

theorem tight_move {a b : Bool} {i l : ℕ} {s t : Tape}
    (h : (timer k).edge (snap k a i s) d (snap k b l t)) :
    Tight (timer k) (snap k a i s) d (snap k b l t) := by
  refine ⟨h,?_,?_⟩
  · intro e x g
    have hd := (out_digit (g (center k i)) (central k i a s)).trans
      (out_digit (h (center k i)) (central k i a s)).symm
    subst e
    exact ⟨rfl,funext (fun j => local_out (g j) (h j))⟩
  · intro e x g
    have hd := (in_digit (g (center k l)) (central k l b t)).trans
      (in_digit (h (center k l)) (central k l b t)).symm
    subst e
    exact ⟨rfl,funext (fun j => local_in (g j) (h j))⟩

end ClockTree

/-! ### Counter -/

namespace ClockTree

variable {k i : ℕ} {s : Tape}

def start (k : ℕ) := snap k false k (fun _ => false)
def finish (k : ℕ) := snap k true (k+1) (fun _ => false)

theorem first_block {x y : Cell k} {b : Bool} (h : move (Fin.last k) x b y)
    (a : y.carry = false) (e : y.slot.val = k) (f : y.value = false) : False := by
  have t := h.1
  cases hx : x.carry
  · simp only [move,hx,Bool.false_eq_true,if_false] at h
    have g : x.slot.val ≠ 0 := by
      intro z
      have q := h.2.2.1
      simp [a,z] at q
    have q := h.2.2.2.1
    omega
  · simp only [move,hx,if_true] at h
    cases b
    · exact Bool.false_ne_true (a.symm.trans h.2.1)
    · have q : y.slot.val = x.slot.val := by simpa using h.2.2.1
      have v : x.slot.val = (Fin.last k).val := q.symm.trans e
      exact Bool.false_ne_true (f.symm.trans (h.2.2.2.2.trans (if_pos v)))

theorem timer_ends (k : ℕ) : Ends (timer k) (start k) (finish k) := by
  constructor
  · intro j
    exact ⟨rfl,Nat.min_eq_left (by omega),rfl⟩
  · intro j
    exact ⟨rfl,min_self _⟩
  · intro x b j; trivial
  · intro x b y h a
    have q : (x (Fin.last k)).slot.val ≤ k := (h (Fin.last k)).1
    have e : (x (Fin.last k)).slot.val = k+1 := (a (Fin.last k)).2
    omega
  · intro x b y h a
    obtain ⟨q,r,t⟩ := a (Fin.last k)
    exact first_block (h (Fin.last k)) q r t

def setHigh (s : Tape) (i : ℕ) : Tape := fun j => if j = i then true else s j

def zeroThrough (i : ℕ) (s : Tape) := ∀ j, j ≤ i → s j = false

theorem reset (k : ℕ) (s : Tape) :
    Tight (timer k) (snap k false 0 s) false (snap k true 0 s) := by
  apply tight_move
  intro j
  simp [slotFrame,snap,move]

theorem down (hi : i+1 ≤ k) (hs : s i = false) :
    Tight (timer k) (snap k false (i+1) s) false (snap k false i s) := by
  apply tight_move
  intro j
  have ih : i+1 ≤ k+1 := by omega
  have it : i ≤ k+1 := by omega
  simp [slotFrame,snap,move,Nat.min_eq_left ih,Nat.min_eq_left it,hi]
  intro h
  rw [←h,hs]

theorem flip (hi : i ≤ k) (hs : s i = false) :
    Tight (timer k) (snap k true i s) true (snap k false i (setHigh s i)) := by
  apply tight_move
  intro j
  have it : i ≤ k+1 := by omega
  by_cases h : i = j.val
  · simp [slotFrame,snap,move,setHigh,Nat.min_eq_left it,hi,←h,hs]
  · simp [slotFrame,snap,move,setHigh,Nat.min_eq_left it,hi,h,Ne.symm h]

theorem advance (hi : i ≤ k) (hs : s i = false) :
    Tight (timer k) (snap k true i (setHigh s i)) false (snap k true (i+1) s) := by
  apply tight_move
  intro j
  have it : i ≤ k+1 := by omega
  by_cases h : i = j.val
  · simp [slotFrame,snap,move,setHigh,Nat.min_eq_left it,hi,←h,hs]
  · simp [slotFrame,snap,move,setHigh,Nat.min_eq_left it,hi,h,Ne.symm h]


def twice (v : Word) : Word := v ++ (true :: (v ++ [false]))

def journey : ℕ → Word
| 0 => twice [false]
| i+1 => twice (false :: journey i)

theorem doubled (hi : i ≤ k) (hs : s i = false) {w : Word}
    (a : Trail (timer k) (snap k false i s) w (snap k true i s))
    (b : Trail (timer k) (snap k false i (setHigh s i)) w (snap k true i (setHigh s i))) :
    Trail (timer k) (snap k false i s) (twice w) (snap k true (i+1) s) :=
  a.append (.cons (flip hi hs) (b.append (advance hi hs).one))

theorem excursion (hi : i ≤ k) (hs : zeroThrough i s) :
    Trail (timer k) (snap k false i s) (journey i) (snap k true (i+1) s) := by
  induction i generalizing s with
  | zero =>
    exact doubled hi (hs 0 le_rfl) (reset k _).one (reset k _).one
  | succ i ih =>
    apply doubled hi (hs (i+1) le_rfl) (w := false :: journey i)
    · exact .cons (down hi (hs i (by omega))) (ih (by omega) (fun j hj => hs j (by omega)))
    · have g : zeroThrough i (setHigh s (i+1)) := by
        intro j hj
        rw [setHigh,if_neg (show j ≠ i+1 by omega)]
        exact hs j (by omega)
      exact .cons (down hi (g i le_rfl)) (ih (by omega) g)

theorem clock_trail (k : ℕ) : Trail (timer k) (start k) (journey k) (finish k) :=
  excursion le_rfl (fun _ _ => rfl)

theorem clock_length (k : ℕ) : (journey k).length + 4 = 4 * 2^(k+1) := by
  induction k with
  | zero => rfl
  | succ i ih =>
    simp only [journey,twice,List.length_append,List.length_cons,List.length_nil,pow_succ _ (i+1)]
    omega

theorem clock_exp (k : ℕ) : 2^k ≤ (journey k).length := by
  have h := clock_length k
  have g : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  rw [pow_succ] at h
  omega

end ClockTree

/-! ### Final -/

namespace ClockTree

def inputFits (k : ℕ) (t : Term) : Prop :=
  ((∀ j : Bit k, Holds (slotFrame j) t (start k j)) ∧ Holds paint t (some false)) ∧ Allows t

theorem bit_bound (k : ℕ) :
    ∃ f : Cell k → Fin (4 * (k+2)), Function.Injective f := by
  let e : (Bool × Fin (k+2) × Bool) ≃ Fin (4 * (k+2)) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; omega)
  obtain ⟨f,hf⟩ := cell_card k
  exact ⟨e ∘ f,e.injective.comp hf⟩

theorem paint_bound : ∃ f : paint.V → Fin 3, Function.Injective f := by
  let e : Option Bool ≃ Fin 3 := Fintype.equivFinOfCardEq (by simp)
  exact ⟨e,e.injective⟩

theorem neg_bound : ∃ f : neg.V → Fin 4096, Function.Injective f := by
  let e : Hue ≃ Fin 4096 := Fintype.equivFinOfCardEq (by simp [Hue])
  exact ⟨fun c => e c.1, e.injective.comp Subtype.val_injective⟩

theorem input_iff (k : ℕ) (t : Term) : inputFits k t ↔ Fits (journey k) t := by
  have he := trace_equiv (timer_ends k) (journey k) (clock_trail k) t
  unfold inputFits Fits
  change _ ↔ Holds (pair line paint) t (([],journey k),some false) ∧ Allows t
  have h := ((holds_pack (@slotFrame k) t (start k)).symm.trans he)
  exact and_congr ((and_congr h Iff.rfl).trans (holds_pair (A:=line) (B:=paint) t ([],journey k) (some false)).symm) Iff.rfl

end ClockTree

/-! ### Variables -/

namespace ClockTree

def edges : Term → ℕ
| .unit | .mark _ => 0
| .both s t => edges s + edges t
| .out _ t | .inn _ t => edges t + 1

theorem charge_edges (t : Term) (x : layers.V) (h : Holds layers t x) (z : Word) :
    ∃ s : Finset Word, s.card ≤ edges t ∧ ∀ w ∉ s, z ≠ w → Holds (test w) t (x,z) := by
  induction t generalizing x z with
  | unit => exact ⟨∅,le_rfl,fun _ _ _ => trivial⟩
  | mark a =>
    exact ⟨∅,le_rfl,fun _ _ hw => ⟨h,.inr (.inr hw)⟩⟩
  | both l r ih jh =>
    obtain ⟨s,hs,sl⟩ := ih x h.1 z
    obtain ⟨u,hu,ur⟩ := jh x h.2 z
    refine ⟨s ∪ u,(Finset.card_union_le _ _).trans (Nat.add_le_add hs hu),?_⟩
    intro w hw hzw
    exact ⟨sl w (fun h => hw (Finset.mem_union_left _ h)) hzw,
      ur w (fun h => hw (Finset.mem_union_right _ h)) hzw⟩
  | out d l ih =>
    obtain ⟨y,e,hy⟩ := h
    obtain ⟨u,hu⟩ := lift_out e z
    obtain ⟨s,hs,g⟩ := ih y hy u
    refine ⟨insert u s,(Finset.card_insert_le u s).trans (Nat.succ_le_succ hs),?_⟩
    intro w hw _
    obtain ⟨nw,ns⟩ := not_or.mp (mt Finset.mem_insert.mpr hw)
    exact ⟨_,hu w,g w ns (Ne.symm nw)⟩
  | inn d l ih =>
    obtain ⟨y,e,hy⟩ := h
    obtain ⟨s,hs,g⟩ := ih _ (liftHub.holds l hy) []
    refine ⟨insert [] s,(Finset.card_insert_le [] s).trans (Nat.succ_le_succ hs),?_⟩
    intro w hw _
    obtain ⟨nw,ns⟩ := not_or.mp (mt Finset.mem_insert.mpr hw)
    exact ⟨_,lift_in e z w,g w ns (Ne.symm nw)⟩

theorem binary_lower {t : Term} {w : Word} (h : Fits w t) (hw : 0 < w.length) :
    2 ^ w.length ≤ edges t := by
  classical
  obtain ⟨s,hc,hs⟩ := charge_edges t (root w) h.1 []
  let f : (Fin w.length → Bool) → Word := List.ofFn
  have mem (b : Fin w.length → Bool) : f b ∈ s := by
    by_contra nh
    have l : (f b).length = w.length := by simp [f]
    have ne : [] ≠ f b := by
      intro q
      rw [←q,List.length_nil] at l
      omega
    have hx := force h.2 h.1 (test (f b)) (root w,[]) (hs _ nh ne)
    exact survive (w:=f b) (p:=[]) (s:=w) (z:=[]) (a:=false) hx
      (f b) l (by simp)
  have inj : Function.Injective f := by
    intro a b hab
    exact List.ofFn_injective hab
  have hh : Fintype.card (Fin w.length → Bool) ≤ s.card := by
    have sub : Finset.univ.image f ⊆ s := by
      intro a h'
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h'
      exact mem b
    have h' := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ] at h'
    exact h'
  simpa [Fintype.card_fun] using hh.trans hc

theorem edges_le_atoms (t : Term) : edges t ≤ atoms t := by
  induction t with
  | unit => exact le_rfl
  | mark => exact Nat.zero_le _
  | both _ _ ih jh => exact Nat.add_le_add ih jh
  | out _ _ ih | inn _ _ ih => exact Nat.succ_le_succ ih

theorem double_exp (k : ℕ) :
    inputFits k (witness (journey k)) ∧
    ∀ t, inputFits k t →
      Equivalent t (witness (journey k)) ∧ 2^(2^k) ≤ atoms t ∧ 2^(2^k) ≤ edges t := by
  refine ⟨(input_iff k _).mpr (witness_fits _),?_⟩
  intro t h
  have ht := (input_iff k _).mp h
  have hl := (Nat.pow_pos (by decide : 0 < (2:ℕ)) : 0 < 2^k).trans_le (clock_exp k)
  have hb : 2^(2^k) ≤ edges t := (Nat.pow_le_pow_right (by decide) (clock_exp k)).trans
    (binary_lower ht hl)
  exact ⟨unique ht,hb.trans (edges_le_atoms t),hb⟩

end ClockTree

/-! ### Least -/

namespace ClockTree

def positives (k : ℕ) (t : Term) : Prop :=
  (∀ j : Bit k, Holds (slotFrame j) t (start k j)) ∧ Holds paint t (some false)

def mostSpecific (k : ℕ) (t : Term) : Prop :=
  positives k t ∧ ∀ q, positives k q → ∀ D : Frame, ∀ x : D.V, Holds D t x → Holds D q x

theorem positive_iff (k : ℕ) (t : Term) :
    positives k t ↔ Holds layers t (root (journey k)) := by
  have he := trace_equiv (timer_ends k) (journey k) (clock_trail k) t
  have h := ((holds_pack (@slotFrame k) t (start k)).symm.trans he)
  exact (and_congr h Iff.rfl).trans
    (holds_pair (A:=line) (B:=paint) t ([],journey k) (some false)).symm

theorem positives_only (k : ℕ) : mostSpecific k (witness (journey k)) ∧
    ∀ t, mostSpecific k t → 2^(2^k) ≤ edges t := by
  have fit := (double_exp k).1
  have best : mostSpecific k (witness (journey k)) := by
    refine ⟨fit.1,?_⟩
    intro q h D x
    exact maximal q _ ((positive_iff k q).mp h)
  refine ⟨best,?_⟩
  intro t h
  have negOK : Allows t := fun c hc => fit.2 c (h.2 _ fit.1 neg c hc)
  exact ((double_exp k).2 t ⟨h.1,negOK⟩).2.2

end ClockTree

#print axioms ClockTree.Sim.holds
#print axioms ClockTree.Hom.holds
#print axioms ClockTree.holds_pair
#print axioms ClockTree.holds_pack
#print axioms ClockTree.left_tags
#print axioms ClockTree.right_tags
#print axioms ClockTree.hub_out
#print axioms ClockTree.hub_in
#print axioms ClockTree.regular_in
#print axioms ClockTree.regular_out
#print axioms ClockTree.covered
#print axioms ClockTree.maximal
#print axioms ClockTree.tags_base
#print axioms ClockTree.left_base
#print axioms ClockTree.right_base
#print axioms ClockTree.history_base
#print axioms ClockTree.regular_base
#print axioms ClockTree.lift_out
#print axioms ClockTree.lift_in
#print axioms ClockTree.follow
#print axioms ClockTree.survive
#print axioms ClockTree.neg_finite
#print axioms ClockTree.neg_active
#print axioms ClockTree.color_closed
#print axioms ClockTree.closure
#print axioms ClockTree.neg_left
#print axioms ClockTree.neg_right
#print axioms ClockTree.neg_hist
#print axioms ClockTree.neg_regular
#print axioms ClockTree.allows_witness
#print axioms ClockTree.pinL
#print axioms ClockTree.pinR
#print axioms ClockTree.pinSupport
#print axioms ClockTree.pinGood
#print axioms ClockTree.force
#print axioms ClockTree.witness_fits
#print axioms ClockTree.unique
#print axioms ClockTree.Tight.rev
#print axioms ClockTree.Trail.append
#print axioms ClockTree.Tight.one
#print axioms ClockTree.Trail.zero
#print axioms ClockTree.Trail.pop
#print axioms ClockTree.Ends.forward
#print axioms ClockTree.Ends.reverse
#print axioms ClockTree.trace_equiv
#print axioms ClockTree.cell_eq
#print axioms ClockTree.cell_card
#print axioms ClockTree.central
#print axioms ClockTree.local_out
#print axioms ClockTree.local_in
#print axioms ClockTree.out_digit
#print axioms ClockTree.in_digit
#print axioms ClockTree.tight_move
#print axioms ClockTree.first_block
#print axioms ClockTree.timer_ends
#print axioms ClockTree.reset
#print axioms ClockTree.down
#print axioms ClockTree.flip
#print axioms ClockTree.advance
#print axioms ClockTree.doubled
#print axioms ClockTree.excursion
#print axioms ClockTree.clock_trail
#print axioms ClockTree.clock_length
#print axioms ClockTree.clock_exp
#print axioms ClockTree.bit_bound
#print axioms ClockTree.paint_bound
#print axioms ClockTree.neg_bound
#print axioms ClockTree.input_iff
#print axioms ClockTree.charge_edges
#print axioms ClockTree.binary_lower
#print axioms ClockTree.edges_le_atoms
#print axioms ClockTree.double_exp
#print axioms ClockTree.positive_iff
#print axioms ClockTree.positives_only
