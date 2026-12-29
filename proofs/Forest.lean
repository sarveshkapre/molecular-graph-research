import Catalog
namespace Geodesics.Census
open Net
set_option autoImplicit false
variable {n : Nat}

inductive Tree (n : Nat) where
  | one : Card n → Tree n
  | join : Tree n → Tree n → Tree n
open Tree

def shows (G : Net) : Tree n → Prop
  | one c => Fits G c.s
  | join a b => shows G a ∨ shows G b

def allows (m : Mark) : Tree n → Prop
  | one c => m=c.m
  | join a b => allows m a ∨ allows m b

theorem meaning_of_shows (G : Net) (h : G.vertices.length=n) (t : Tree n)
    (a : shows G t) : ∃ m, allows m t ∧ Meaning G m := by
  induction t with
  | one c => exact ⟨c.m,rfl,c.useful G h a⟩
  | join l r il ir =>
    rw [shows] at a
    rcases a with b|b
    · obtain ⟨m,u,v⟩:=il b;exact ⟨m,Or.inl u,v⟩
    · obtain ⟨m,u,v⟩:=ir b;exact ⟨m,Or.inr u,v⟩

def le (a b : Mark) := a.code ≤ b.code ∧ (a.code=b.code → a=b)
instance (a b : Mark) : Decidable (le a b) := by unfold le; infer_instance

theorem reflex (a : Mark) : le a a := ⟨by omega,fun _ => rfl⟩
theorem chain {a b c : Mark} (h : le a b) (k : le b c) : le a c := by
  unfold le at *
  exact ⟨by omega,fun e => (h.2 (by omega)).trans (k.2 (by omega))⟩

def first : Tree n → Mark
  | one c => c.m
  | join a _ => first a
def last : Tree n → Mark
  | one c => c.m
  | join _ b => last b

structure Sorted (t : Tree n) : Prop where
  ends : le (first t) (last t)
  left : ∀ x, allows x t → le (first t) x
  right : ∀ x, allows x t → le x (last t)
  pair : ∀ x y, allows x t → allows y t → le x y ∨ le y x

theorem single (c : Card n) : Sorted (one c) where
  ends := reflex _
  left _ h := by rw [allows] at h;rw [h];exact reflex _
  right _ h := by rw [allows] at h;rw [h];exact reflex _
  pair _ _ h e := by rw [allows] at h e;rw [h,e];exact .inl (reflex _)

theorem merge {l r : Tree n} (a : Sorted l) (b : Sorted r)
    (m : le (last l) (first r)) : Sorted (join l r) where
  ends := chain a.ends (chain m b.ends)
  left x hx := by
    rw [allows] at hx
    exact hx.elim (a.left x) (fun h => chain a.ends (chain m (b.left x h)))
  right x hx := by
    rw [allows] at hx
    exact hx.elim (fun h => chain (a.right x h) (chain m b.ends)) (b.right x)
  pair x y hx hy := by
    rw [allows] at hx hy
    rcases hx with ax|bx <;> rcases hy with ay|by'
    · exact a.pair x y ax ay
    · exact .inl (chain (a.right _ ax) (chain m (b.left _ by')))
    · exact .inr (chain (a.right _ ay) (chain m (b.left _ bx)))
    · exact b.pair x y bx by'

def exception (G H : Net) := G.vertices.length=9 ∧
  ((Cages.A.Iso G ∧ Cages.B.Iso H) ∨ (Cages.B.Iso G ∧ Cages.A.Iso H))

theorem classify (G H : Net) (hg : G.vertices.length=n) (hh : H.vertices.length=n)
    (h : low G H) (t : Tree n) (s : Sorted t) (a : shows G t) (b : shows H t) :
    same G H ∨ exception G H := by
  obtain ⟨x,hx,hx'⟩:=meaning_of_shows G hg t a
  obtain ⟨y,hy,hy'⟩:=meaning_of_shows H hh t b
  have eq := hx'.1.symm.trans ((rank_eq _ _ h).trans hy'.1)
  have em : x=y := (s.pair x y hx hy).elim (fun v => v.2 eq) (fun v => (v.2 eq.symm).symm)
  subst y
  have u:=hx'.2
  have v:=hy'.2
  cases hp : x.payload with
  | some z =>
    rw [hp] at u v
    exact .inl (all_moments _ _ (fun d e => (u d e).trans (v d e).symm))
  | none =>
    rw [hp] at u v
    have sz := u.1
    have sz' := v.1
    have coincide (T : Net) (k : T.vertices.length=9) (i : T.Iso G) (j : T.Iso H) :
        same G H := all_moments _ _ (fun d e =>
      (invariant_at_distance i (k.trans sz.symm) e d).symm.trans
      (invariant_at_distance j (k.trans sz'.symm) e d))
    rcases u.2 with ai|bi <;> rcases v.2 with aj|bj
    · exact .inl (coincide _ rfl ai aj)
    · exact .inr ⟨sz,.inl ⟨ai,bj⟩⟩
    · exact .inr ⟨sz,.inr ⟨bi,aj⟩⟩
    · exact .inl (coincide _ rfl bi bj)

def seek : Tree n → Nat → Card n
  | one c, _ => c
  | join a b, k => if k%2=0 then seek a (k/2) else seek b (k/2)

theorem seek_ok (G : Net) (t : Tree n) (k : Nat) (h : Fits G (seek t k).s) :
    shows G t := by
  induction t generalizing k with
  | one c => exact h
  | join a b ia ib =>
    rw [seek] at h
    rw [shows]
    split at h
    · exact .inl (ia _ h)
    · exact .inr (ib _ h)

abbrev Code (n : Nat) := Nat × List (Fin (n+1))
def lookup (c : Code n) (i : Fin (n+1)) := c.2.getD i.val 0

def batch (S : Shape n) (t : Tree (n+1)) :
    List (List (Fin n)) → List (Code n) → Bool
  | [],[] => true
  | l::ls,c::cs => decide (substitute (seek t c.1).s (grow S l) (lookup c)) && batch S t ls cs
  | _,_ => false

theorem batch_ok (G : Net) (S : Shape n) (t : Tree (n+1)) (ls : List (List (Fin n)))
    (cs : List (Code n)) (h : batch S t ls cs=true)
    (l : List (Fin n)) (hl : l∈ls) (fit : Fits G (grow S l)) : shows G t := by
  induction ls generalizing cs with
  | nil => simp at hl
  | cons a ls ih =>
    cases cs with
    | nil => simp [batch] at h
    | cons c cs =>
      rw [batch,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases List.mem_cons.mp hl with e|m
      · subst a;exact seek_ok G t c.1 (compose _ _ _ _ h.1 fit)
      · exact ih cs h.2 m

def advances (s : Tree n) (t : Tree (n+1)) :=
  ∀ G : Net, G.Subcubic → n<G.vertices.length → shows G s → shows G t

theorem stepOne (c : Card n) (t : Tree (n+1)) (cs : List (Code n))
    (p : 0<n) (d : ∀ i, (c.s i).Nodup)
    (h : batch c.s t (moves c.s) cs=true) : advances (one c) t := by
  intro G b less a
  obtain ⟨l,hl,fit⟩ := extend G b p less c.s d a
  exact batch_ok G c.s t _ cs h l hl fit

theorem stepJoin {a b : Tree n} {t : Tree (n+1)} (p : advances a t) (q : advances b t) :
    advances (join a b) t := by
  intro G bound less h
  rw [shows] at h
  exact h.elim (p G bound less) (q G bound less)

def full (s : Tree n) :=
  ∀ G : Net, G.Subcubic → n≤G.vertices.length → shows G s

theorem root (c : Card 1) (base : c.s 0 = []) : full (one c) := by
  intro G _ h
  have ex : ∃ v : G.V, True := by
    cases a : G.vertices with
    | nil => rw [a] at h;contradiction
    | cons v vs => exact ⟨v,trivial⟩
  obtain ⟨v,_⟩ := ex
  rw [shows]
  refine ⟨fun _ => v,fun a b _ => Subsingleton.elim a b,?_⟩
  intro i j
  rw [show i=0 from Subsingleton.elim i 0,base]
  simp [G.ok.noLoops]

theorem advance {s : Tree n} {t : Tree (n+1)} (h : full s) (k : advances s t) :
    full t := fun G b l => k G b l (h G b (by omega))

def checked (n : Nat) :=
  ∀ G H : Net, G.Subcubic → H.Subcubic → G.vertices.length=n → H.vertices.length=n →
    low G H → same G H ∨ exception G H

theorem check {t : Tree n} (s : Sorted t) (f : full t) : checked n :=
  fun G H a b g h u => classify G H g h u t s (f G a (by omega)) (f H b (by omega))
end Geodesics.Census
