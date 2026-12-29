import Compact
namespace Geodesics.Packed
open Net Synthesis Pyrene
set_option autoImplicit false
noncomputable section

def tally (s l : List Nat) (f : Nat → Int) :=
  (s.map fun q => (l.count q:Int)*f q).sum

theorem tally_increment (s l : List Nat) (f : Nat → Int) (z : Nat) (nd : s.Nodup) :
    tally s (z::l) f=tally s l f + if z∈s then f z else 0 := by
  induction s with
  | nil => simp [tally]
  | cons a s ih =>
    obtain ⟨out,d⟩:=List.nodup_cons.mp nd
    change ((z::l).count a:Int)*f a+tally s (z::l) f=
      ((l.count a:Int)*f a+tally s l f)+_
    rw [ih d,List.count_cons]
    by_cases h : z=a
    · subst z; simp [out,Int.add_mul];omega
    · simp [h];omega

theorem tally_exact (s l : List Nat) (f : Nat → Int) (nd : s.Nodup) (sub : l⊆s) :
    tally s l f=(l.map f).sum := by
  induction l with
  | nil =>
    clear sub nd
    induction s with
    | nil => rfl
    | cons a t ih =>
      change (([].count a:Int)*f a+tally t [] f)=_
      rw [ih];simp
  | cons z t ih =>
    rw [tally_increment s t f z nd,if_pos (sub (by simp)),
      ih (fun _ h => sub (List.mem_cons_of_mem _ h)),List.map_cons,List.sum_cons,Int.add_comm]

theorem tally_ones (s l : List Nat) (nd : s.Nodup) (sub : l⊆s) :
    tally s l (fun _ => 1)=l.length := by
  rw [tally_exact s l _ nd sub]
  clear sub
  induction l with
  | nil => rfl
  | cons z t ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons];omega

def orient (l r : List Nat) (q : Nat) : Item :=
  if r.count q≤l.count q then (q,1) else (1,q)

def magnitude (l r : List Nat) : Weight :=
  fun p => let q:=max p.1 p.2; (l.count q-r.count q)+(r.count q-l.count q)

theorem oriented_weight (l r : List Nat) (q : Nat) (p : 0<q) :
    magnitude l r (orient l r q)=(l.count q-r.count q)+(r.count q-l.count q) := by
  unfold magnitude orient
  split <;> simp [Nat.max_eq_left p,Nat.max_eq_right p]

theorem weight_bound (s l r : List Nat) (valid : ∀ v∈s, 0<v) :
    (mass (s.map (orient l r)) (magnitude l r):Int)≤
      tally s l (fun _ => 1)+tally s r (fun _ => 1) := by
  induction s with
  | nil => exact Int.le_refl 0
  | cons v s ih =>
    have t:=ih (fun u a => valid u (List.mem_cons_of_mem _ a))
    change ((magnitude l r (orient l r v)+mass (s.map (orient l r)) (magnitude l r):Nat):Int) ≤
      (l.count v:Int)*1+tally s l (fun _ => 1)+
      ((r.count v:Int)*1+tally s r (fun _ => 1))
    rw [oriented_weight l r v (valid v (by simp))];omega

theorem balance (l r : List Nat) (q e : Nat) (p : 0<q) :
    move (orient l r q).1 (orient l r q).2 (magnitude l r (orient l r q)) e=
    ((l.count q:Int)-(r.count q:Int))*((q:Int)^e-1) := by
  rw [oriented_weight l r q p,move]
  unfold orient
  split
  · rw [show (((l.count q-r.count q)+(r.count q-l.count q):Nat):Int)=
      (l.count q:Int)-(r.count q:Int) by omega]
    simp [Int.one_pow]
  · rw [show (((l.count q-r.count q)+(r.count q-l.count q):Nat):Int)=
      -((l.count q:Int)-(r.count q:Int)) by omega]
    simp [Int.one_pow];grind

def monomial (e n : Nat) := (n:Int)^e - 1

theorem agree (s l r : List Nat) (e : Nat) (valid : ∀ v∈s, 0<v) :
    value (s.map (orient l r)) (magnitude l r) e =
    tally s l (monomial e) - tally s r (monomial e) := by
  induction s with
  | nil => rfl
  | cons v s ih =>
    have t:=ih (fun u a => valid u (List.mem_cons_of_mem _ a))
    change move (orient l r v).1 (orient l r v).2 (magnitude l r (orient l r v)) e+
      value (s.map (orient l r)) (magnitude l r) e=
      (l.count v:Int)*monomial e v+tally s l (monomial e)-
        ((r.count v:Int)*monomial e v+tally s r (monomial e))
    rw [t,balance l r v e (valid v (by simp)),Int.sub_mul]
    unfold monomial;omega

theorem old (l : List Nat) (e : Nat) : (l.map (monomial e)).sum=normalized l e := by
  induction l with
  | nil => rfl
  | cons q t ih =>
    rw [List.map_cons,List.sum_cons,ih,normalized,normalized]
    change _=(moment (((q:Int),1)::points t) e-_)
    rw [moment_cons,List.length_cons];simp [monomial];omega

theorem apply_compressed (k L i : Nat) (s l r : List Nat)
    (p : 1<2^k) (h : 0<L) (b : s.length≤2^i) (g : l.length+r.length≤2^L*2^L)
    (u : ∀ q∈s, 0<q ∧ q<2^k) (nd : s.Nodup) (a : l⊆s) (c : r⊆s)
    (eq : l.length=r.length) :
    Packet (shell k L i) (bound k L i) (transfer l r) := by
  have v (q : Nat) (e : q∈s) := (u q e).1
  have total:=weight_bound s l r v
  rw [tally_ones s l nd a,tally_ones s r nd c] at total
  have allow : valid k (s.map (orient l r)) := by
    intro z mem
    obtain ⟨q,x,rfl⟩:=List.mem_map.mp mem
    obtain ⟨lo,hi⟩:=u q x
    unfold orient
    split <;> simp [lo,hi,p]
  have d:=compile k L i (s.map (orient l r)) (magnitude l r) p h allow
    (by rwa [List.length_map]) (by omega)
  apply d.change
  intro e
  rw [agree s l r e v,tally_exact s l _ nd a,tally_exact s r _ nd c,old,old,
    transfer,normalized,normalized,eq];omega

end
end Geodesics.Packed
