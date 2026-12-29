import Beam
/-!
Linear-size binary counter, using a running sum and a separate unit line.
Each bit doubles the accumulator via a diamond. It can inject one path from
the unit line into the second branch before merging. Both lines advance by
three. The extra matching edge preserves one spare port on both terminals.
-/
namespace Geodesics.Abacus
open Sum
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Classical

structure State where
  B : Bare
  s : B.V
  a : B.V
  b : B.V
  ab : a ≠ b
  d : B.V → Nat
  w : B.V → Nat
  cert : B.Root s d w
  rise : Rapid B.near d
  deg : ∀ v, (B.near v).length≤3
  start : (B.near s).length≤2
  accept : (B.near a).length≤1
  supply : (B.near b).length≤1
  unit : w b=1
  sync : d b=d a
  diff : 0<d a
  last : ∀ v, d v≤d a

inductive Seed where | src | left | right
open Seed
def initN : Seed → List Seed
 | src => [left,right]
 | left | right => [src]
def initD : Seed → Nat | src => 0 | _ => 1
def initB : Bare where
  V := Seed
  vertices := [src,left,right]
  near := initN
  all := by intro v; cases v <;> simp
  once := by simp
  simple := by intro v; cases v <;> simp [initN]
  noLoops := by intro v;cases v <;> simp [initN]
  undirected := by intro v u;cases v <;> cases u <;> simp [initN]

def start : State where
  B := initB
  s := src
  a := left
  b := right
  ab := by intro e;cases e
  d := initD
  w := fun _ => 1
  cert := by
    constructor
    · intro v;cases v <;> simp [initB,initD] <;> rfl
    · intro v u; cases v <;> cases u <;> simp [initB,initN,initD]
    · intro;exact Nat.le_refl 1
    · intro v;cases v <;> rfl
  rise := by change Rapid initN initD; intro u v;cases u <;> cases v <;> simp [initN,initD]
  deg := by intro v;cases v <;> decide +kernel
  start := Nat.le_refl _
  accept := Nat.le_refl _
  supply := Nat.le_refl _
  unit := rfl
  sync := rfl
  diff := Nat.le_refl _
  last := by intro v;cases v <;> simp [initD]

inductive Node where | top | bottom | joint | acc | j | l | wire
open Node
variable (A : State) (c : Bool)
abbrev V := A.B.V ⊕ Node
def fresh : List Node := [top,bottom,joint,acc,j,l,wire]
def tail (v : A.B.V) : List (V A) :=
  if v=A.a then [inr top,inr bottom] else
  if v=A.b then if c then [inr j,inr bottom] else [inr j] else []
def near : V A → List (V A)
 | inl v => (A.B.near v).map inl ++ tail A c v
 | inr top => [inl A.a,inr joint]
 | inr bottom => [inl A.a,inr joint] ++ if c then [inl A.b] else []
 | inr joint => [inr top,inr bottom,inr acc]
 | inr acc => [inr joint]
 | inr j => [inl A.b,inr l]
 | inr l => [inr j,inr wire]
 | inr wire => [inr l]

def depth : V A → Nat
 | inl v => A.d v
 | inr top | inr bottom | inr j => A.d A.a + 1
 | inr joint | inr l => A.d A.a + 2
 | inr acc | inr wire => A.d A.a + 3

def ways : V A → Nat
 | inl v => A.w v
 | inr top => A.w A.a
 | inr bottom => A.w A.a + c.toNat
 | inr joint | inr acc => 2 * A.w A.a + c.toNat
 | inr j | inr l | inr wire => 1

theorem same (v u : A.B.V) : inl u∈near A c (inl v) ↔ u∈A.B.near v := by
  simp only [near,List.mem_append,tail]
  repeat' first | split | simp

theorem link (v : A.B.V) (u : Node) :
    inr u∈near A c (inl v) ↔ inl v∈near A c (inr u) := by
  have ab:=A.ab
  cases c <;> cases u <;> simp [near,tail] <;> split <;> simp_all <;>
    split <;> simp_all

theorem flip (v u : V A) : u∈near A c v ↔ v∈near A c u := by
  rcases v with v|v <;> rcases u with u|u
  · rw [same,same,A.B.undirected]
  · exact link A c v u
  · exact (link A c u v).symm
  · cases v <;> cases u <;> simp [near] <;> cases c <;> simp

theorem slope (v u : V A) (a : u∈near A c v) :
    depth A v=depth A u+1 ∨ depth A u=depth A v+1 := by
  have cross (x : A.B.V) (y : Node) (h : inl x ∈ near A c (inr y)) :
      depth A (inr y) = A.d x+1 := by
    cases c <;> cases y <;> simp [near] at h <;> simp [depth,h,A.sync] <;>
      rcases h with rfl|rfl <;> simp [A.sync]
  rcases v with v|v <;> rcases u with u|u
  · exact A.rise _ _ ((same A c _ _).mp a)
  · exact Or.inr (cross v u ((flip A c _ _).mp a))
  · exact Or.inl (cross u v a)
  · cases v <;> cases u <;> simp [near,depth] at a ⊢ <;> cases c <;> simp at a

theorem simple (v : V A) : (near A c v).Nodup := by
  rcases v with v|v
  · have o := Census.nodup_map (f:=inl (β:=Node)) (fun _ _ => Sum.inl.inj) (A.B.simple v)
    rw [near,List.nodup_append]
    refine ⟨o,?_,?_⟩
    · unfold tail; repeat' first | split | simp
    · intro x hx y hy
      obtain ⟨w,_,rfl⟩:=List.mem_map.mp hx
      intro e;subst y
      unfold tail at hy
      repeat' first | split at hy | simp at hy
  · have h:=A.ab
    cases c <;> cases v <;> simp [near,h]

theorem degree (v : V A) : (near A c v).length ≤ 3 := by
  rcases v with v|v
  · rw [near,List.length_append,List.length_map]
    unfold tail
    split
    next h => rw [h];have := A.accept;simp;omega
    next =>
      split
      next h => rw [h];have := A.supply;cases c <;> simp <;> omega
      next => simpa using A.deg v
  · cases c <;> cases v <;> simp [near]

def graph : Bare where
  V := V A
  vertices := A.B.vertices.map inl ++ fresh.map inr
  near := near A c
  all := by
    rintro (v|v)
    · simp [A.B.all]
    · cases v <;> simp [fresh]
  once := by
    have o := Census.nodup_map (f:=inl (β:=Node)) (fun _ _ => Sum.inl.inj) A.B.once
    rw [List.nodup_append]
    refine ⟨o,by simp [fresh],?_⟩
    intro x hx y hy
    obtain ⟨w,_,rfl⟩:=List.mem_map.mp hx
    obtain ⟨t,_,rfl⟩:=List.mem_map.mp hy
    simp
  simple := simple A c
  noLoops := by intro v a;have := slope A c v v a;omega
  undirected := flip A c

end
end Geodesics.Abacus
