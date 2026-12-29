import Perfect

/-!
The integer all-path identity is classical. This proof uses only the
two possible expansions at an endpoint, including odd residual sets.
Each simple path is weighted by the square of its residual matching count.
-/
namespace Geodesics.Kekule
open Classical
set_option autoImplicit false
noncomputable section
variable (G : Net) [DecidableEq G.V]

theorem odd (us : List G.V) (h : us.length%2=1) : count G us=0 := by
  induction us using (measure (fun l : List G.V => l.length)).wf.induction with
  | h us ih =>
    cases us with
    | nil => simp at h
    | cons v us =>
      rw [count]
      apply none
      intro x
      split
      next hit =>
        rw [List.length_cons] at h
        have p:=List.length_pos_of_mem hit
        have sz:=List.length_erase_of_mem hit
        apply ih (us.erase x)
        · change (us.erase x).length < (v::us).length;rw [List.length_cons];omega
        · omega
      next => rfl

def response (us : List G.V) (s t : G.V) : Nat :=
  if s=t then (count G (us.erase s))^2
  else count G us * count G ((us.erase s).erase t) +
    count G (us.erase t) * count G (us.erase s)

theorem peel (us : List G.V) (h : us.Nodup) (s t : G.V)
    (a : s∈us) (b : t∈us) (st : s≠t) :
    response G us s t =
      total (G.near s) (fun x => if x∈us.erase s then response G (us.erase s) x t else 0) := by
  have p:=h.erase s
  have bt : t∈us.erase s := h.mem_erase_iff.mpr ⟨Ne.symm st,b⟩
  have x := pivot G us h s a
  have y := pivot G (us.erase t) (h.erase t) s (h.mem_erase_iff.mpr ⟨st,a⟩)
  rw [response,if_neg st,x,y,expand,expand,List.erase_comm t s,mul,mul,←plus]
  apply same
  intro w _
  by_cases e : w=t
  · subst w
    rw [if_pos bt,if_pos bt,if_neg p.not_mem_erase,response,if_pos rfl,Nat.pow_two,Nat.zero_mul,
      Nat.add_zero]
  by_cases f : w∈us.erase s
  · have g : w∈(us.erase s).erase t := p.mem_erase_iff.mpr ⟨e,f⟩
    rw [if_pos f,if_pos g,if_pos f,response,if_neg e,List.erase_comm w t]
    ac_rfl
  · have g : w∉(us.erase s).erase t := fun z => f (List.mem_of_mem_erase z)
    rw [if_neg f,if_neg g,if_neg f,Nat.zero_mul,Nat.zero_mul]

abbrev Term := Nat × Nat
def advance (z : Term) := (z.1+1,z.2)
def paths : Nat → List G.V → G.V → G.V → List Term
 | 0,_,_,_ => []
 | n+1,us,s,t =>
   if s=t then [(0,(count G (us.erase s))^2)] else
   (G.near s).flatMap fun x =>
     if x∈us.erase s then (paths n (us.erase s) x t).map advance else []

def mass (a : List Term) := total a Prod.snd

theorem concat {V : Type} (us : List V) (f : V → List Term) :
    mass (us.flatMap f) = total us (fun x => mass (f x)) := by
  unfold mass total
  induction us with
  | nil => rfl
  | cons x us ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem all_paths (n : Nat) (us : List G.V) (h : us.Nodup) (len : us.length≤n)
    (s t : G.V) (a : s∈us) (b : t∈us) :
    mass (paths G n us s t)=response G us s t := by
  induction n generalizing us s with
  | zero => have:=List.length_pos_of_mem a;omega
  | succ n ih =>
    rw [paths]
    by_cases e:s=t
    · simp [e,response,mass,total]
    rw [if_neg e,concat,peel G us h s t a b e]
    apply same
    intro x _
    by_cases f:x∈us.erase s
    · rw [if_pos f,if_pos f]
      have adv (p : List Term) : mass (p.map advance)=mass p := by
        unfold mass total;rw [List.map_map];rfl
      rw [adv]
      apply ih _ (h.erase _) _ _ f (h.mem_erase_iff.mpr ⟨Ne.symm e,b⟩)
      rw [List.length_erase_of_mem a];omega
    · rw [if_neg f,if_neg f];rfl

theorem path_identity (us : List G.V) (h : us.Nodup) (even : us.length%2=0)
    (s t : G.V) (a : s∈us) (b : t∈us) (ne : s≠t) :
    mass (paths G us.length us s t) = count G us * count G ((us.erase s).erase t) := by
  rw [all_paths G _ us h (Nat.le_refl _) _ _ a b,response,if_neg ne,odd G (us.erase s),
      Nat.mul_zero,Nat.add_zero]
  have :=List.length_pos_of_mem a
  rw [List.length_erase_of_mem a];omega

end
end Geodesics.Kekule
