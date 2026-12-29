import Bare
/-!
Perfect matchings via vertex deletion. Count uses the first available
vertex. Pivot proves the same recurrence about every vertex. The list is an
induced vertex set, never a multiset. Residual graphs may be disconnected.
-/
namespace Geodesics.Kekule
open Classical
set_option autoImplicit false
noncomputable section

def total {V : Type} (us : List V) (p : V → Nat) : Nat := (us.map p).sum

theorem same {V : Type} (us : List V) {p q : V → Nat}
    (e : ∀ a∈us, p a=q a) : total us p=total us q := by
  exact congrArg List.sum (List.map_congr_left e)
theorem plus {V : Type} (us : List V) (p q : V → Nat) :
    total us (fun u => p u + q u) = total us p + total us q := by
  unfold total
  induction us with
  | nil => rfl
  | cons u us ih => simp only [List.map_cons,List.sum_cons,ih];omega

theorem mul {V : Type} (us : List V) (p : V → Nat) (c : Nat) :
    total us p * c = total us (fun u => p u * c) := by
  unfold total
  induction us with
  | nil => simp
  | cons u us ih => simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]

theorem one {V : Type} [DecidableEq V] (vs : List V) (h : vs.Nodup) (y : V) (c : Nat) :
    total vs (fun x => if y=x then c else 0) = if y∈vs then c else 0 := by
  unfold total
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.sum_cons,ih h.2]
    by_cases e : y=v
    · subst y;simp [h.1]
    · simp [e]

theorem none {V : Type} (l : List V) (p : V → Nat) (zero : ∀ v, p v=0) :
    total l p=0 := by
  unfold total
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.map_cons,List.sum_cons,zero,ih]

variable (G : Net) [DecidableEq G.V]
def count : List G.V → Nat
 | [] => 1
 | v::us => total (G.near v) fun x => if x ∈ us then count (us.erase x) else 0
termination_by us => us.length
decreasing_by exact Nat.lt_succ_of_le List.length_erase_le

def expand (us : List G.V) (v : G.V) : Nat :=
  total (G.near v) fun x => if x ∈ us.erase v then count G ((us.erase v).erase x) else 0

def tile (pool : List G.V) (x y : G.V) :=
  if x∈pool ∧ y∈pool ∧ x≠y then count G ((pool.erase x).erase y) else 0

theorem symmetric (pool : List G.V) (x y : G.V) :
    tile G pool x y = tile G pool y x := by
  unfold tile
  rw [List.erase_comm x y]
  simp [and_comm (a:=x∈pool),and_assoc,ne_comm (a:=x) (b:=y)]

def paired (pool : List G.V) (s t : G.V) :=
    (if t ∈ G.near s then count G pool else 0) +
    total (G.near s) (fun x => total (G.near t) (tile G pool x))

theorem flip (pool : List G.V) (s t : G.V) : paired G pool s t = paired G pool t s := by
  unfold paired
  simp only [G.ok.undirected s t]
  apply congrArg (Nat.add _)
  unfold total
  rw [interchange (G.near s) (G.near t) (tile G pool)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  exact symmetric G pool y x

theorem both (us : List G.V) (s t : G.V) (h : us.Nodup) (ht : t∈us.erase s)
    (ih : ∀ l : List G.V, l.length < us.length → l.Nodup → ∀ y∈l, count G l=expand G l y) :
    expand G us s = paired G ((us.erase s).erase t) s t := by
  let pool:=(us.erase s).erase t
  have m:=(h.erase s).erase t
  have terms (x : G.V) :
      (if x∈us.erase s then count G ((us.erase s).erase x) else 0) =
      (if t=x then count G pool else 0) + total (G.near t) (tile G pool x) := by
    by_cases same' : t=x
    · subst x
      have w : t∉pool := (h.erase s).not_mem_erase
      rw [if_pos ht, if_pos rfl, none _ _ (fun y => by simp [tile,w]), Nat.add_zero]
    rw [if_neg same',Nat.zero_add]
    by_cases hit : x∈us.erase s
    · have px : x∈pool := (h.erase s).mem_erase_iff.mpr ⟨Ne.symm same',hit⟩
      have len:=List.length_erase_of_mem hit
      have n:=List.length_pos_of_mem hit
      have b:=List.length_erase_le (l:=us) (a:=s)
      rw [if_pos hit,ih _ (by omega) ((h.erase s).erase x) t
        ((h.erase s).mem_erase_iff.mpr ⟨same',ht⟩)]
      unfold expand
      rw [List.erase_comm x t]
      apply same
      intro y _
      change (if y∈pool.erase x then count G ((pool.erase x).erase y) else 0)=_
      have po:pool.Nodup:=m
      simp only [tile,po.mem_erase_iff,px,true_and,ne_comm (a:=y) (b:=x),and_comm]
    · have no : x∉pool:=fun e=>hit (List.mem_of_mem_erase e)
      rw [if_neg hit]
      exact (none _ _ (fun y => by simp [tile,no])).symm
  unfold expand paired
  rw [same _ (fun x _ => terms x),plus,one _ (G.ok.simple s)]

theorem pivot (us : List G.V) (h : us.Nodup) (s : G.V) (hs : s∈us) :
    count G us = expand G us s := by
  induction us using (measure (fun l : List G.V => l.length)).wf.induction generalizing s with
  | h us ih =>
    cases us with
    | nil => contradiction
    | cons u us =>
      have root : count G (u::us) = expand G (u::us) u := by
        rw [count,expand,List.erase_cons_head]
      by_cases ne:s=u
      · exact ne.symm ▸ root
      rw [root,both G _ u s h (h.mem_erase_iff.mpr ⟨ne,hs⟩) ih,
          both G _ s u h (h.mem_erase_iff.mpr ⟨Ne.symm ne,by simp⟩) ih,
          List.erase_comm s u,flip G _ u s]

end
end Geodesics.Kekule
