import HexPass
/-! A hexagon and arbitrary free-edge joins. No pre-assembled cap as a base case. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

inductive Built : Net → Prop where
| ring : Built Six
| join {E F : Edge} (J : Join E F) (a : E.Free) (b : F.Free) :
    Built E.g → Built F.g → Built J.net

theorem Built.mosaic {G : Net} (e : Built G) : Mosaic G := by
  induction e with
  | ring => exact .unit
  | join J a b _ _ c d => exact .fuse J a b c d

def OpenSide (G : Net) (x y : G.V) := y ∈ G.near x ∧ G.Free x ∧ G.Free y
def Apart {α : Type} (x y a b : α) := (a≠x ∧ a≠y) ∧ b≠x ∧ b≠y
structure Law (G : Net) : Prop where
  hit : ∀ x y, Allowed (value G x y)
  ray : ∀ u v, OpenSide G u v → ∀ x, Live (read G u v x)
  two : ∀ u v a b, OpenSide G u v → OpenSide G a b → Apart u v a b →
    Dual (run G u v a b) (run G a b u v)

abbrev Block := Ray × Ray
def drive (b : Block) := transf b.1 b.2
def back (b : Block) : Block :=
  ((b.1.1,b.1.2.1,b.2.1,b.2.2.1),(b.1.2.2.1,b.1.2.2.2,b.2.2.2))
def swap (b : Block) : Block := (b.2,b.1)
def mirror (b : Block) : Block := (reflect b.1,reflect b.2)
def Stable (b : Block) := Dual (drive b) (drive (back b))

theorem driveMirror (b : Block) (x : Ray) (h : Live x) :
    drive (mirror b) x=drive b (reflect x) := by
  obtain ⟨d,p,q,_,rfl|rfl⟩:=h
  all_goals simp [drive,mirror,transf,cross,reflect,beam,show ¬d+1<d by omega]

theorem Stable.swap {b : Block} (s : Stable b) : Stable (Paths.swap b) := by
  refine (Dual.comp s Dual.flip).congr (fun _ _ => rfl) ?_
  intro x p
  exact (driveMirror (back b) x p).symm

theorem Stable.mirror {b : Block} (s : Stable b) : Stable (Paths.mirror b) := by
  refine (Dual.flip.comp s).congr ?_ (fun _ _ => rfl)
  intro x p
  exact (driveMirror b x p).symm

def arc : Block := (r1,r2)
def via : Block := (r2,r3)
def patterns : List Block := [arc,swap arc,mirror arc,swap (mirror arc),via,swap via]
theorem fixed {b : Block} (p : b ∈ patterns) : Stable b := by
  have a : Stable arc := turnDual
  have c : Stable via := straightDual
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact a.swap
  · exact a.mirror
  · exact a.mirror.swap
  · exact c
  · exact c.swap

def panel (G : Net) (u v a b : G.V) : Block := (read G u v a,read G u v b)
theorem panelBack (G : Net) (u v a b : G.V) : panel G a b u v=back (panel G u v a b) := by
  simp only [panel,read,back,G.ok.symD a u,G.ok.symD b u,G.ok.symD a v,G.ok.symD b v,
    G.ok.symW a u,G.ok.symW b u,G.ok.symW a v,G.ok.symW b v]

theorem lawSix : Law Six := by
  have all : ∀ u v : Six.V, v ∈ Six.near u → ∀ x,
      read Six u v x ∈ [beam 0 1 1,reflect (beam 0 1 1),r1,r2,r3,r4] := by decide +kernel
  have ok : ∀ u v : Six.V, v ∈ Six.near u → ∀ x, Live (read Six u v x) := by
    intro u v s x
    have p:=all u v s x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at p
    have a:=State.base
    rcases p with z|z|z|z|z|z <;> rw [z]
    · exact a.live
    · exact a.live.flip
    · exact a.turn.live
    · exact a.straight.live
    · exact a.straight.live.flip
    · exact a.turn.live.flip
  constructor
  · intro x y
    have ne : ∀ a : Six.V, ∃ b, b∈Six.near a := by decide +kernel
    obtain ⟨t,z⟩:=ne x
    exact (ok x t z y).see
  · exact fun u v z => ok _ _ z.1
  · intro u v a b x y z
    have list : ∀ i j c d : Six.V, j ∈ Six.near i → d ∈ Six.near c →
        (c≠i ∧ c≠j) ∧ d≠i ∧ d≠j → panel Six i j c d ∈ patterns := by decide +kernel
    have r:=fixed (list _ _ _ _ x.1 y.1 z)
    unfold Stable at r
    rw [←panelBack] at r
    exact r
#print axioms lawSix

end
end Geodesics.Hex.Paths
