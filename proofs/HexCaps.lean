import Networks
/-!
Two four-cell patches. All adjacency, shortest-walk and lattice tables below
are independently checked by the kernel. Cells use axial coordinates.
-/
namespace Geodesics.HexCaps
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

abbrev Point := Int × Int
abbrev Cell := Int × Int

def corners (p : Cell) : List Point :=
  let x := 2*p.1+p.2
  let y := 3*p.2
  [(x+1,y+1),(x,y+2),(x-1,y+1),(x-1,y-1),(x,y-2),(x+1,y-1)]

def bond (p q : Point) : Prop :=
  (p.1-q.1)^2*3 + (p.2-q.2)^2=4
instance (p q : Point) : Decidable (bond p q) := by unfold bond;infer_instance

def drawn (G : Raw) (f : G.V → Point) (ps : List Cell) :=
  (G.vertices.map f).Nodup ∧
  (∀ t, t ∈ (ps.flatMap corners) → t ∈ (G.vertices.map f)) ∧
  (∀ v, f v ∈ ps.flatMap corners) ∧
  (∀ v w, v ∈ G.near w ↔ bond (f v) (f w))

def profile (G : Net) (u v : G.V) : List (Nat × Nat × Nat × Nat) :=
  G.vertices.map fun x => (G.D u x, G.W u x, G.D v x, G.W v x)

abbrev ARaw : Raw where
  V := Fin 18
  vertices := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
  near := fun i => ([[1,4],
    [0,5],
    [3,6],
    [2,7],
    [0,9],
    [1,6,10],
    [2,5,11],
    [3,8,12],
    [7,13],
    [4,10],
    [5,9,14],
    [6,12,15],
    [7,11,16],
    [8,17],
    [10,15],
    [11,14],
    [12,17],
    [13,16]] : List (List (Fin 18)))[i.val]!
  D := fun i j => (([[0,1,4,5,1,2,3,6,7,2,3,4,5,8,4,5,6,7],
    [1,0,3,4,2,1,2,5,6,3,2,3,4,7,3,4,5,6],
    [4,3,0,1,5,2,1,2,3,4,3,2,3,4,4,3,4,5],
    [5,4,1,0,6,3,2,1,2,5,4,3,2,3,5,4,3,4],
    [1,2,5,6,0,3,4,7,8,1,2,5,6,9,3,4,7,8],
    [2,1,2,3,3,0,1,4,5,2,1,2,3,6,2,3,4,5],
    [3,2,1,2,4,1,0,3,4,3,2,1,2,5,3,2,3,4],
    [6,5,2,1,7,4,3,0,1,6,5,2,1,2,4,3,2,3],
    [7,6,3,2,8,5,4,1,0,7,6,3,2,1,5,4,3,2],
    [2,3,4,5,1,2,3,6,7,0,1,4,5,8,2,3,6,7],
    [3,2,3,4,2,1,2,5,6,1,0,3,4,7,1,2,5,6],
    [4,3,2,3,5,2,1,2,3,4,3,0,1,4,2,1,2,3],
    [5,4,3,2,6,3,2,1,2,5,4,1,0,3,3,2,1,2],
    [8,7,4,3,9,6,5,2,1,8,7,4,3,0,6,5,2,1],
    [4,3,4,5,3,2,3,4,5,2,1,2,3,6,0,1,4,5],
    [5,4,3,4,4,3,2,3,4,3,2,1,2,5,1,0,3,4],
    [6,5,4,3,7,4,3,2,3,6,5,2,1,2,4,3,0,1],
    [7,6,5,4,8,5,4,3,2,7,6,3,2,1,5,4,1,0]] : List (List Nat))[i.val]!)[j.val]!
  W := fun i j => (([[1,1,1,1,1,1,1,2,2,1,2,1,1,3,2,3,1,1],
    [1,1,1,1,1,1,1,2,2,2,1,1,1,3,1,2,1,1],
    [1,1,1,1,2,1,1,1,1,1,1,1,2,1,2,1,2,3],
    [1,1,1,1,2,1,1,1,1,1,1,2,1,1,3,2,1,2],
    [1,1,2,2,1,2,2,5,5,1,1,3,3,8,1,1,3,3],
    [1,1,1,1,2,1,1,2,2,1,1,1,1,3,1,2,1,1],
    [1,1,1,1,2,1,1,2,2,1,1,1,1,3,2,1,1,1],
    [2,2,1,1,5,2,2,1,1,3,3,1,1,1,1,1,1,2],
    [2,2,1,1,5,2,2,1,1,3,3,1,1,1,1,1,2,1],
    [1,2,1,1,1,1,1,3,3,1,1,2,2,5,1,1,2,2],
    [2,1,1,1,1,1,1,3,3,1,1,2,2,5,1,1,2,2],
    [1,1,1,2,3,1,1,1,1,2,2,1,1,2,1,1,1,1],
    [1,1,2,1,3,1,1,1,1,2,2,1,1,2,1,1,1,1],
    [3,3,1,1,8,3,3,1,1,5,5,2,2,1,2,2,1,1],
    [2,1,2,3,1,1,2,1,1,1,1,1,1,2,1,1,1,1],
    [3,2,1,2,1,2,1,1,1,1,1,1,1,2,1,1,1,1],
    [1,1,2,1,3,1,1,1,2,2,2,1,1,1,1,1,1,1],
    [1,1,3,2,3,1,1,2,1,2,2,1,1,1,1,1,1,1]] : List (List Nat))[i.val]!)[j.val]!

theorem AValid : Valid ARaw := by
  constructor <;> decide +kernel

abbrev A : Net := ⟨ARaw,AValid⟩
abbrev AXY : Fin 18 → Point := fun i => ([(-1, -1), (-1, 1), (-1, 5), (-1, 7), (0, -2), (0, 2), (0, 4), (0, 8), (0, 10), (1, -1), (1, 1), (1, 5), (1, 7), (1, 11), (2, 2), (2, 4), (2, 8), (2, 10)] : List Point)[i.val]!
abbrev ACells : List Cell := [(0, 0), (0, 1), (-1, 2), (-1, 3)]

def AW : Fin 18 := 1
def AV : Fin 18 := 0
def AP : Fin 18 := 9
def AQ : Fin 18 := 4

theorem AEmbedding : drawn ARaw AXY ACells ∧
    AXY AW=(-1,1) ∧ AXY AV=(-1,-1) ∧
    AXY AP=(1,-1) ∧ AXY AQ=(0,-2) := by
  unfold drawn
  repeat' apply And.intro
  all_goals decide +kernel

theorem ADegree : A.Subcubic ∧ A.Free AV ∧ A.Free AW ∧
    A.Free AP ∧ A.Free AQ ∧ AV ∈ A.near AW ∧ AQ ∈ A.near AP := by
  unfold Net.Subcubic Net.Free
  repeat' apply And.intro
  all_goals decide +kernel

abbrev BRaw : Raw where
  V := Fin 18
  vertices := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
  near := fun i => ([[1,5],
    [0,6],
    [3,7],
    [2,8],
    [5,9],
    [0,4,10],
    [1,11],
    [2,12],
    [3,9,13],
    [4,8,14],
    [5,11,15],
    [6,10],
    [7,13],
    [8,12,16],
    [9,15,17],
    [10,14],
    [13,17],
    [14,16]] : List (List (Fin 18)))[i.val]!
  D := fun i j => (([[0,1,6,5,2,1,2,7,4,3,2,3,6,5,4,3,6,5],
    [1,0,7,6,3,2,1,8,5,4,3,2,7,6,5,4,7,6],
    [6,7,0,1,4,5,8,1,2,3,6,7,2,3,4,5,4,5],
    [5,6,1,0,3,4,7,2,1,2,5,6,3,2,3,4,3,4],
    [2,3,4,3,0,1,4,5,2,1,2,3,4,3,2,3,4,3],
    [1,2,5,4,1,0,3,6,3,2,1,2,5,4,3,2,5,4],
    [2,1,8,7,4,3,0,9,6,5,2,1,8,7,4,3,6,5],
    [7,8,1,2,5,6,9,0,3,4,7,8,1,2,5,6,3,4],
    [4,5,2,1,2,3,6,3,0,1,4,5,2,1,2,3,2,3],
    [3,4,3,2,1,2,5,4,1,0,3,4,3,2,1,2,3,2],
    [2,3,6,5,2,1,2,7,4,3,0,1,6,5,2,1,4,3],
    [3,2,7,6,3,2,1,8,5,4,1,0,7,6,3,2,5,4],
    [6,7,2,3,4,5,8,1,2,3,6,7,0,1,4,5,2,3],
    [5,6,3,2,3,4,7,2,1,2,5,6,1,0,3,4,1,2],
    [4,5,4,3,2,3,4,5,2,1,2,3,4,3,0,1,2,1],
    [3,4,5,4,3,2,3,6,3,2,1,2,5,4,1,0,3,2],
    [6,7,4,3,4,5,6,3,2,3,4,5,2,1,2,3,0,1],
    [5,6,5,4,3,4,5,4,3,2,3,4,3,2,1,2,1,0]] : List (List Nat))[i.val]!)[j.val]!
  W := fun i j => (([[1,1,1,1,1,1,1,2,1,1,1,2,1,1,2,1,3,2],
    [1,1,1,1,1,1,1,2,1,1,2,1,1,1,3,2,4,3],
    [1,1,1,1,1,1,3,1,1,1,2,2,1,2,1,1,2,3],
    [1,1,1,1,1,1,3,1,1,1,2,2,2,1,1,1,1,2],
    [1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,2,2,1],
    [1,1,1,1,1,1,2,2,1,1,1,1,1,1,2,1,3,2],
    [1,1,3,3,2,2,1,7,3,3,1,1,4,4,1,1,1,1],
    [2,2,1,1,2,2,7,1,2,2,5,5,1,1,3,3,1,1],
    [1,1,1,1,1,1,3,2,1,1,2,2,1,1,1,1,1,2],
    [1,1,1,1,1,1,3,2,1,1,2,2,1,1,1,1,2,1],
    [1,2,2,2,1,1,1,5,2,2,1,1,3,3,1,1,1,1],
    [2,1,2,2,1,1,1,5,2,2,1,1,3,3,1,1,1,1],
    [1,1,1,2,1,1,4,1,1,1,3,3,1,1,2,2,1,1],
    [1,1,2,1,1,1,4,1,1,1,3,3,1,1,2,2,1,1],
    [2,3,1,1,1,2,1,3,1,1,1,1,2,2,1,1,1,1],
    [1,2,1,1,2,1,1,3,1,1,1,1,2,2,1,1,1,1],
    [3,4,2,1,2,3,1,1,1,2,1,1,1,1,1,1,1,1],
    [2,3,3,2,1,2,1,1,2,1,1,1,1,1,1,1,1,1]] : List (List Nat))[i.val]!)[j.val]!

theorem BValid : Valid BRaw := by
  constructor <;> decide +kernel

abbrev B : Net := ⟨BRaw,BValid⟩
abbrev BXY : Fin 18 → Point := fun i => ([(-2, 8), (-2, 10), (-1, -1), (-1, 1), (-1, 5), (-1, 7), (-1, 11), (0, -2), (0, 2), (0, 4), (0, 8), (0, 10), (1, -1), (1, 1), (1, 5), (1, 7), (2, 2), (2, 4)] : List Point)[i.val]!
abbrev BCells : List Cell := [(0, 0), (0, 1), (-1, 2), (-2, 3)]

def BW : Fin 18 := 3
def BV : Fin 18 := 2
def BP : Fin 18 := 12
def BQ : Fin 18 := 7

theorem BEmbedding : drawn BRaw BXY BCells ∧
    BXY BW=(-1,1) ∧ BXY BV=(-1,-1) ∧
    BXY BP=(1,-1) ∧ BXY BQ=(0,-2) := by
  unfold drawn
  repeat' apply And.intro
  all_goals decide +kernel

theorem BDegree : B.Subcubic ∧ B.Free BV ∧ B.Free BW ∧
    B.Free BP ∧ B.Free BQ ∧ BV ∈ B.near BW ∧ BQ ∈ B.near BP := by
  unfold Net.Subcubic Net.Free
  repeat' apply And.intro
  all_goals decide +kernel

theorem sameOutlet : (profile A AW AV).Perm (profile B BW BV) := by decide +kernel

def surplus : List (Nat × Nat × Nat × Nat) := [(6,2,7,3),(7,2,8,3),(8,5,9,8)]
def deficit : List (Nat × Nat × Nat × Nat) := [(6,1,7,2),(7,1,8,2),(8,4,9,7)]

theorem probeChange :
    (profile A AP AQ ++ deficit).Perm (profile B BP BQ ++ surplus) := by decide +kernel

#print axioms AEmbedding
#print axioms BEmbedding
#print axioms sameOutlet
#print axioms probeChange
#check A.certified
#check B.certified

end Geodesics.HexCaps
