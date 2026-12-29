import HexLate
import HexFaces
/-! Legal seam states and the adjoint identity for two-way transfer. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

inductive State : Nat → Nat → Nat → Prop
| base : State 0 1 1
| straight {h a b} : State h a b → State (h+2) a (a+b)
| away {h a b} : State h a b → State (h+2) b (a+b)
| turn {h a b} : State h a b → State (h+1) a a

theorem State.ord {h a b : Nat} (s : State h a b) : 0<a ∧ a≤b := by
  induction s <;> omega

def Live (t : Ray) :=
  ∃ h a b, State h a b ∧ (t=beam h a b ∨ t=reflect (beam h a b))
def Hit (d q : Nat) :=
  ∃ h a b, State h a b ∧ ((d=h ∧ q=a) ∨ (d=h+1 ∧ q=b))
abbrev Allowed (p : Cell) := Hit p.1 p.2

theorem State.live {h a b : Nat} (s : State h a b) : Live (beam h a b) :=
  ⟨_,_,_,s,Or.inl rfl⟩
theorem Live.flip {r : Ray} (p : Live r) : Live (reflect r) := by
  obtain ⟨h,a,b,v,rfl|rfl⟩:=p
  · exact ⟨_,_,_,v,Or.inr rfl⟩
  · exact v.live
theorem Live.see {r : Ray} (p : Live r) : Hit r.1 r.2.1 := by
  obtain ⟨h,a,b,v,rfl|rfl⟩:=p
  · exact ⟨_,_,_,v,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,_,_,v,Or.inr ⟨rfl,rfl⟩⟩

theorem Live.caseOf {r : Ray} (p : Live r) :
    ∃ h a t, State h a (a+t) ∧ (r=beam h a (a+t) ∨ r=reflect (beam h a (a+t))) := by
  obtain ⟨h,a,b,u,j⟩:=p
  exact ⟨h,a,b-a,by rw [Nat.add_sub_of_le u.ord.2];exact ⟨u,j⟩⟩

def value (G : Net) (u v : G.V) : Cell := (G.D u v,G.W u v)
def read (G : Net) (u v x : G.V) : Ray :=
  (G.D u x,G.W u x,G.D v x,G.W v x)
def transf (r s x : Ray) : Ray := ((cross x r).1,(cross x r).2,cross x s)
def run (G : Net) (u v a b : G.V) := transf (read G u v a) (read G u v b)

structure Dual (f g : Ray → Ray) : Prop where
  left : ∀ {x}, Live x → Live (f x)
  right : ∀ {x}, Live x → Live (g x)
  dual : ∀ {x y}, Live x → Live y → cross (f x) y = cross x (g y)

theorem symmetric {x y : Ray} (a : Live x) (b : Live y) : cross x y = cross y x := by
  obtain ⟨h,p,m,_,rfl|rfl⟩:=a.caseOf <;>
    obtain ⟨d,q,n,_,rfl|rfl⟩:=b.caseOf <;>
    simp [cross,extend,beam,reflect,show ¬h+1<h by omega,show ¬d+1<d by omega] <;> grind

theorem sameSide {x y : Ray} (a : Live x) (_b : Live y) :
    cross (reflect x) (reflect y)=cross x y := by
  obtain ⟨h,p,m,_,rfl|rfl⟩:=a.caseOf <;>
    simp [cross,beam,reflect,show ¬h+1<h by omega]

namespace Dual
variable {f g u v : Ray → Ray}
theorem rev (a : Dual f g) : Dual g f :=
  ⟨a.right,a.left,fun p q => (symmetric (a.right p) q).trans
    ((a.dual q p).symm.trans (symmetric (a.left q) p))⟩

theorem comp (a : Dual f g) (b : Dual u v) : Dual (u ∘ f) (g ∘ v) :=
  ⟨fun p => b.left (a.left p),fun q => a.right (b.right q),
    fun p q => (b.dual (a.left p) q).trans (a.dual p (b.right q))⟩

theorem congr (a : Dual f g) (c : ∀ x, Live x → f x=u x) (d : ∀ x, Live x → g x=v x) :
    Dual u v := by
  constructor
  · intro x p;rw [←c x p];exact a.left p
  · intro y q;rw [←d y q];exact a.right q
  · intro x y p q;rw [←c x p,←d y q];exact a.dual p q

theorem flip : Dual reflect reflect :=
  ⟨Live.flip,Live.flip,fun p q => sameSide p q.flip⟩
end Dual
#print axioms symmetric

end
end Geodesics.Hex.Paths
