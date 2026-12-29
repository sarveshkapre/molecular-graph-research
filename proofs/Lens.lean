import Shoulders

/-!
A half-turn exchanges two parallel copies of an asymmetric rooted graph.
The four-edge middle path keeps a spare gate fixed under this half-turn.
-/
namespace Geodesics
open Net Double
set_option autoImplicit false
noncomputable section

inductive Hub (α : Type) where
  | start
  | finish
  | left
  | gate
  | right
  | west (x : α)
  | east (x : α)

namespace Lens
open Hub
variable (H : Shoulders)
abbrev V := Hub H.g.V

def near : V H → List (V H)
  | start => [left,west H.a,east H.b]
  | finish => [right,west H.b,east H.a]
  | left => [start,gate]
  | gate => [left,right]
  | right => [finish,gate]
  | west x => arm H.toSectionPair west start finish x
  | east x => arm H.flip east start finish x

def vertices : List (V H) := start :: finish :: left :: gate :: right ::
  (H.g.vertices.map west ++ H.g.vertices.map east)
theorem order : (vertices H).length=2*H.size+5 := by
  simp [vertices,Shoulders.size];omega
theorem every (x : V H) : x∈vertices H := by
  cases x <;> simp [vertices,H.g.ok.all]
theorem once : (vertices H).Nodup := by
  have hx := Census.nodup_map (f:=west) (fun a b => west.inj) H.g.ok.once
  have hy := Census.nodup_map (f:=east) (fun a b => east.inj) H.g.ok.once
  simp [vertices,List.nodup_append,hx,hy]
theorem simple (v : V H) : (near H v).Nodup := by
  cases v with
  | west x => exact arm_simple _ _ _ _ _ (fun a b => west.inj) (by simp) (by simp) (by simp)
  | east x =>
    exact arm_simple H.flip east start finish x (fun a b => east.inj)
      (by intro t e;cases e) (by intro t e;cases e) (by intro e;cases e)
  | _ => simp [near]

theorem no_loops (v : V H) : v ∉ near H v := by
  cases v <;> simp [near,arm,Shoulders.flip,H.g.ok.noLoops]

theorem sym (v w : V H) : w∈near H v ↔ v∈near H w := by
  cases v <;> cases w <;> simp [near,arm,Shoulders.flip,H.g.ok.zero] <;>
    first | exact H.g.ok.undirected _ _ | exact eq_comm

abbrev bare : Bare :=
  ⟨V H,vertices H,near H,every H,once H,simple H,no_loops H,sym H⟩
def rank : V H → Nat
  | west x => H.g.D H.m x
  | east x => H.height+2+H.g.D H.b x
  | start | finish => H.height+1
  | left | right => H.height+2
  | gate => H.height+3

theorem connected : (bare H).Connected := by
  apply (bare H).descend (west H.m) (rank H)
  intro v ne
  change ∃ w∈near H v, rank H w<rank H v
  cases v with
  | west x =>
    obtain ⟨u,mem,l⟩:=Census.precursor H.g H.m x (fun e => ne (by rw [e]))
    exact ⟨west u,by simp [near,arm,mem],l⟩
  | east x =>
    by_cases eq : H.b=x
    · subst x;exact ⟨start,by simp [near,arm,Shoulders.flip,selfD],by simp [rank,selfD]⟩
    obtain ⟨u,mem,l⟩:=Census.precursor H.g H.b x eq
    exact ⟨east u,by simp [near,arm,Shoulders.flip,mem],by simp [rank,l]⟩
  | start => exact ⟨west H.a,by simp [near],Nat.lt_succ_self _⟩
  | finish => exact ⟨west H.b,by simp [near],by rw [rank,rank,Shoulders.height,H.equal];omega⟩
  | left => exact ⟨start,by simp [near],Nat.lt_succ_self _⟩
  | right => exact ⟨finish,by simp [near],Nat.lt_succ_self _⟩
  | gate => exact ⟨left,by simp [near],Nat.lt_succ_self _⟩

abbrev graph := (bare H).net (connected H)
theorem degree : (graph H).Subcubic := by
  intro u
  change (near H u).length≤3
  cases u with
  | west x => exact arm_degree _ _ _ _ _
  | east x => exact arm_degree _ _ _ _ _
  | _ => simp [near]

def tint : V H → Nat
  | west x | east x => H.g.D H.m x
  | start | finish => H.height+1
  | left | right => H.height+2
  | gate => H.height+3
theorem bip : (graph H).Alternating := by
  apply coloring _ (tint H)
  intro v w
  have h:=H.equal
  have ok:=H.alt H.m
  change w ∈ near H v → _
  cases v <;> cases w <;> simp [near,arm,tint,Shoulders.flip,Shoulders.height,H.g.ok.zero] <;>
    first | apply ok | grind

def turn : V H → V H
  | west x => east x
  | east x => west x
  | start => finish
  | finish => start
  | left => right
  | right => left
  | gate => gate
theorem twice (u : V H) : turn H (turn H u)=u := by cases u <;> rfl
theorem mirror (u v : V H) : v∈near H u ↔ turn H v∈near H (turn H u) := by
  cases u <;> cases v <;> simp [near,arm,turn,Shoulders.flip]
theorem readyLeft : (graph H).Free left := Nat.le_refl _
theorem readyRight : (graph H).Free right := Nat.le_refl _
theorem readyGate : (graph H).Free gate := Nat.le_refl _
theorem readyMarker : (graph H).Free (west H.m) := by
  change (near H (west H.m)).length≤2
  have l:=H.slot
  unfold Free at l
  have a : H.g.D H.a H.m≠0 := fun e => H.ma ((H.g.ok.zero _ _).mp e)
  have b : H.g.D H.b H.m≠0 := fun e => H.mb ((H.g.ok.zero _ _).mp e)
  simp [near,arm,link,a,b,l]
end Lens
end
end Geodesics
