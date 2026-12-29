import Rate

/- An elementary bounded-height collision. Consecutive integer inputs
are used here only as a source of unequal sets of equal power sums. -/
namespace Geodesics.Tarry
open Pyrene Synthesis Packed
set_option autoImplicit false

def subsets : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => subsets n ++ (subsets n).map (List.cons (n+1))

theorem width (n : Nat) : (subsets n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [subsets,List.length_append,List.length_map,ih,Nat.pow_succ];omega

def ordered (l : List Nat) := l.Pairwise (fun a b => b<a)
theorem bounded (n : Nat) (l : List Nat) (h : l∈subsets n) :
    l.length≤n ∧ allowed n l ∧ ordered l := by
  induction n generalizing l with
  | zero =>
    simp [subsets] at h
    subst l;simp [allowed,ordered]
  | succ n ih =>
    rw [subsets,List.mem_append,List.mem_map] at h
    rcases h with p|⟨v,p,rfl⟩
    · obtain ⟨x,y,z⟩:=ih l p
      exact ⟨by omega,fun q a => by have:=y q a;omega,z⟩
    · obtain ⟨x,y,z⟩:=ih v p
      refine ⟨by simp [x],?_,List.pairwise_cons.mpr ⟨?_,z⟩⟩
      · intro q a
        rcases List.mem_cons.mp a with rfl|a
        · exact ⟨Nat.succ_pos _,Nat.le_refl _⟩
        · have:=y q a;omega
      · intro q a;have:=y q a;omega

theorem once (n : Nat) : (subsets n).Nodup := by
  induction n with
  | zero => simp [subsets]
  | succ n ih =>
    rw [subsets,List.nodup_append]
    refine ⟨ih,Census.nodup_map (fun _ _ e => (List.cons.inj e).2) ih,?_⟩
    intro a m b f e
    obtain ⟨t,_,rfl⟩:=List.mem_map.mp f
    subst a
    have h:=(bounded n _ m).2.1 (n+1) (by simp)
    omega

theorem duplicate {α : Type} (s : List α) (nd : s.Nodup)
    (f : α → Nat) (m : Nat) (small : ∀ a∈s, f a<m) (long : m<s.length) :
    ∃ a∈s, ∃ b∈s, a≠b ∧ f a=f b := by
  apply Classical.byContradiction
  intro no
  have good : (s.map f).Nodup := by
    have aux (l : List α) (sub : l⊆s) (d : l.Nodup) : (l.map f).Nodup := by
      induction l with
      | nil => simp
      | cons a l ih =>
        obtain ⟨absent,u⟩:=List.nodup_cons.mp d
        rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,ih (fun _ h => sub (List.mem_cons_of_mem _ h)) u⟩
        intro p
        obtain ⟨b,h,e⟩:=List.mem_map.mp p
        exact no ⟨a,sub (by simp),b,sub (List.mem_cons_of_mem _ h),
          fun eq => absent (eq.symm ▸ h),e.symm⟩
    exact aux s (fun _ h => h) nd
  have le:=good.length_le_of_subset (l₂:=List.range m) (by
    intro n e
    obtain ⟨a,h,rfl⟩:=List.mem_map.mp e
    exact List.mem_range.mpr (small a h))
  rw [List.length_map,List.length_range] at le;omega

def powers (l : List Nat) (e : Nat) := (l.map fun q => q^e).sum

theorem cast_power (l : List Nat) (e : Nat) : (powers l e:Int)=moment (points l) e := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change ((z^e+powers l e:Nat):Int)=moment (((z:Int),1)::points l) e
    rw [Int.natCast_add,Int.natCast_pow,moment_cons,ih];simp

theorem powers_bound (l : List Nat) (e n : Nat) (h : allowed n l) :
    powers l e≤l.length*n^e := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have r:=ih (fun _ p => h _ (List.mem_cons_of_mem _ p))
    have p:=Nat.pow_le_pow_left (h a (by simp)).2 e
    change a^e+powers t e≤_
    rw [List.length_cons,Nat.succ_mul];omega

def pack (B : Nat) (l : List Nat) : Nat → Nat
  | 0 => 0
  | h+1 => powers l h+B*pack B l h

theorem short (B : Nat) (l : List Nat) (h : Nat) (_p : 0<B)
    (v : ∀ j, j<h → powers l j<B) : pack B l h<B^h := by
  induction h with
  | zero => simp [pack]
  | succ h ih =>
    have t:=ih (fun i j => v i (by omega))
    have b:=Nat.mul_le_mul_left B (Nat.succ_le_of_lt t)
    rw [Nat.mul_succ] at b
    have y:=v h (by omega)
    rw [pack,Nat.pow_succ,Nat.mul_comm (B^h)];omega

theorem unpack (B : Nat) (l r : List Nat) (h : Nat) (p : 0<B)
    (v : ∀ j, j<h → powers l j<B) (w : ∀ j, j<h → powers r j<B)
    (z : pack B l h=pack B r h) :
    ∀ j, j<h → powers l j=powers r j := by
  induction h with
  | zero => intro i g;omega
  | succ h ih =>
    rw [pack,pack] at z
    have a:=congrArg (· % B) z
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (v h (by omega)),Nat.mod_eq_of_lt (w h (by omega))] at a
    have q:=Nat.mul_left_cancel p (show B*pack B l h=B*pack B r h by omega)
    intro i l
    by_cases t : i=h
    · exact t.symm ▸ a
    · exact ih (fun j x => v j (by omega)) (fun j x => w j (by omega)) q i (by omega)

def horizon (h : Nat) := 8*level h*(h*h)
theorem room (h : Nat) (p : 0<h) :
    ((horizon h+1)^h)^h < 2^horizon h := by
  let b:=level h
  have q : 0<b:=Nat.succ_pos _
  have u : h<2^b := Nat.lt_log2_self
  have v : horizon h+1≤2^(6*b) := by
    have t : 8*b<8*2^b:=Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide)
    have e:=Nat.mul_lt_mul_of_pos_right t (Nat.mul_pos p p)
    have j:=Nat.mul_le_mul_left (8*2^b) (Nat.mul_le_mul (Nat.le_of_lt u) (Nat.le_of_lt u))
    have r : 8*(2^b)*(2^b*2^b)≤2^(6*b) := by
      rw [show (8:Nat)=2^3 by rfl,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans (Nat.succ_le_of_lt e) (Nat.le_trans j r)
  rw [←Nat.pow_mul]
  have y:=Nat.pow_le_pow_left v (h*h)
  rw [←Nat.pow_mul] at y
  apply Nat.lt_of_le_of_lt y
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right
    (show 6*b<8*b by omega) (Nat.mul_pos p p))

theorem collision (h : Nat) (p : 0<h) :
    ∃ l∈subsets (horizon h), ∃ r∈subsets (horizon h),
       l≠r ∧ (∀ i, i<h → transfer l r i=0) := by
  let n:=horizon h
  let B:=(n+1)^h
  have good (l : List Nat) (u : l∈subsets n) (i : Nat) (z : i<h) : powers l i<B := by
    obtain ⟨le,a,_⟩:=bounded _ _ u
    have t:=Nat.le_trans (powers_bound _ i n a) (Nat.mul_le_mul_right (n^i) le)
    rw [Nat.mul_comm,←Nat.pow_succ] at t
    apply Nat.lt_of_le_of_lt t
    have q:=Nat.pow_lt_pow_left (Nat.lt_succ_self n) (Nat.succ_ne_zero i)
    exact Nat.lt_of_lt_of_le q (Nat.pow_le_pow_right (Nat.succ_pos _) z)
  have small (l : List Nat) (u : l∈subsets n) : pack B l h<B^h :=
    short B l h (Nat.pow_pos (Nat.succ_pos _)) (good l u)
  obtain ⟨l,a,r,b,d,e⟩:=duplicate (subsets n) (once n) (fun l => pack B l h) (B^h)
    small (by rw [width]; exact room h p)
  refine ⟨l,a,r,b,d,?_⟩
  intro i z
  have g:=unpack B l r h (Nat.pow_pos (Nat.succ_pos _)) (good _ a) (good _ b) e i z
  rw [transfer,←cast_power,←cast_power,g];omega

/-- The pigeonhole argument only gives an order *at least* h. Extract
the actual first index and a bound on it; no assumption it equals h. -/
theorem overshoot (h : Nat) (p : 0<h) :
    ∃ l r : List Nat, l.length≤horizon h ∧ r.length≤horizon h ∧
      allowed (horizon h) l ∧ allowed (horizon h) r ∧
      ∃ j : Nat, h≤j ∧ j<2*horizon h ∧ transfer l r j≠0 ∧
        ∀ i, i<j → transfer l r i=0 := by
  obtain ⟨l,a,r,b,d,e⟩:=collision h p
  obtain ⟨u,f,g⟩:=bounded _ _ a
  obtain ⟨v,w,t⟩:=bounded _ _ b
  have notzero : ∃ j, transfer l r j≠0 := by
    apply Classical.byContradiction
    intro none
    have allzero (i : Nat) : moment (difference l r) i=0 := by
      rw [difference_moment];exact Classical.byContradiction fun hn => none ⟨i,hn⟩
    apply d
    apply List.Perm.eq_of_pairwise (fun x y _ _ (h : y<x) (m : x<y) => by omega) g t
    apply List.perm_iff_count.mpr
    intro q
    have m:=Pyrene.recover (difference l r) q allzero
    rw [difference_coeff,count_points,count_points] at m;omega
  obtain ⟨j,y,z⟩:=least (fun j => transfer l r j≠0) notzero
  have low (i : Nat) (q : i<j) : transfer l r i=0:=Classical.byContradiction (z i q)
  have len:=bins_needed (difference l r) j (fun i q => by rw [difference_moment];exact low i q)
    (by rw [difference_moment]; exact y)
  simp only [difference,points,opposite,List.length_append,List.length_map] at len
  exact ⟨l,r,u,v,f,w,j,by exact Nat.le_of_not_gt (fun t => y (e j t)),by omega,y,low⟩
end Geodesics.Tarry
