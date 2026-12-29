import Parallel
namespace Geodesics.Binary
open Net Port
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

/- k full 2 by 2 transitions, each followed by a matching. -/
abbrev I (k : Nat) := Fin (2*k+1)
abbrev V (k : Nat) := Port (I k) (I k)
def first (k : Nat) : I k := ⟨0,by omega⟩
def last (k : Nat) : I k := ⟨2*k,by omega⟩
variable {k : Nat}
def lane (f g : I k → V k) (i : I k) : List (V k) :=
  (if h : i.val=0 then [source] else
      let j : I k := ⟨i.val-1,by omega⟩
      if i.val%2=1 then [f j,g j] else [f j]) ++
  (if h : i.val=2*k then [sink] else
      let j : I k := ⟨i.val+1,by omega⟩
      if i.val%2=0 then [f j,g j] else [f j])

def near (k : Nat) : V k → List (V k)
  | source => [west (first k),east (first k)]
  | sink => [west (last k),east (last k)]
  | west i => lane west east i
  | east i => lane east west i

def depth (k : Nat) : V k → Nat
  | source => 0
  | sink => 2*k+2
  | west i | east i => i.val+1

def number (k : Nat) : V k → Nat
  | source => 1
  | sink => 2^(k+1)
  | west i | east i => 2^((i.val+1)/2)

def vertices (k : Nat) : List (V k) :=
  source::sink::((List.finRange (2*k+1)).map west ++ (List.finRange (2*k+1)).map east)

theorem order (k : Nat) : (vertices k).length=4*(k+1) := by
  simp [vertices];omega
theorem every (v : V k) : v∈vertices k := by
  cases v <;> simp [vertices]
theorem once (k : Nat) : (vertices k).Nodup := by
  have a := Census.nodup_map (f:=west (β:=I k)) (fun _ _ => west.inj)
    (List.nodup_finRange (2*k+1))
  have b := Census.nodup_map (f:=east (α:=I k)) (fun _ _ => east.inj)
    (List.nodup_finRange (2*k+1))
  simp [vertices,List.nodup_append,a,b]

theorem degree (v : V k) : (near k v).length≤3 := by
  cases v <;> simp only [near,lane] <;> (repeat (any_goals split)) <;>
    simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
theorem simple (v : V k) : (near k v).Nodup := by
  cases v <;> simp only [near,lane] <;> (repeat (any_goals split)) <;>
    simp [List.nodup_cons,Fin.ext_iff] <;> omega

theorem member {α : Type} (x : α) (p : Prop) [Decidable p] (a : p → List α)
    (b : ¬p → List α) :
    x ∈ (if h : p then a h else b h) ↔ (∃ h, x∈a h) ∨ (∃ h, x∈b h) := by
  by_cases hp : p <;> simp [hp]
theorem either {α : Type} (x : α) (p : Prop) [Decidable p] (a b : List α) :
    x ∈ (if p then a else b) ↔ (p ∧ x∈a) ∨ (¬p ∧ x∈b) := by
  by_cases hp : p <;> simp [hp]

theorem adjacency (v w : V k) : w∈near k v ↔ v∈near k w := by
  cases v <;> cases w <;> simp only [near,lane] <;>
    simp only [List.mem_append,member,either,List.mem_cons,List.not_mem_nil] <;> simp [first,last,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

theorem slope (k : Nat) : Rapid (near k) (depth k) := by
  intro v w
  cases v <;> cases w <;> simp only [near,lane,depth] <;>
    simp only [List.mem_append,member,either,List.mem_cons,List.not_mem_nil] <;> simp [first,last,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

theorem noLoops (v : V k) : v∉near k v := by
  intro a;have:=slope k v v a;omega
abbrev graph (k : Nat) : Bare :=
  ⟨V k,vertices k,near k,every,once k,simple,noLoops,adjacency⟩

end
end Geodesics.Binary
