import ShellLead
/-! Triangular columns for the first three distances from a highest signal. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

/-- At height h the pair (x,y) belongs to the highest of four aligned
signals after one turn. Carry the one-cell extension at the start as well. -/
def Peak (h x y : Nat) := ∃ a b c e i, h=i+2 ∧ x=a+c ∧ y=b+e ∧
  0<a ∧ a≤b ∧ c≤e ∧ a≤c ∧ b≤e ∧ Board i a b c e ∧ Board (i+2) a b (a+c) (b+e)

namespace Peak
variable {h x y : Nat}
theorem beginAt (j : Nat) : Peak (2*j+4) (j+2) (j+3) := by
  refine ⟨1,1,j+1,j+2,2*j+2,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,launch j,?_⟩
  rw [show 2*j+2+2=2*(j+1)+2 by omega,show 1+(j+1)=j+1+1 by omega,
      show 1+(j+2)=j+1+2 by omega]
  exact launch (j+1)

theorem straight (w : Peak h x y) : Peak (h+2) x (x+y) := by
  obtain ⟨a,b,c,e,i,rfl,rfl,rfl,p,r,s,y,z,g,t⟩:=w
  refine ⟨a,a+b,c,c+e,i+2,rfl,rfl,by omega,p,by omega,by omega,y,by omega,
    g.straight r s,?_⟩
  rw [show a+b+(c+e)=a+c+(b+e) by omega]
  exact t.straight r (by omega)

theorem away (w : Peak h x y) : Peak (h+2) y (x+y) := by
  obtain ⟨a,b,c,e,i,rfl,rfl,rfl,p,r,s,y,z,g,t⟩:=w
  refine ⟨b,a+b,e,c+e,i+2,rfl,rfl,by omega,by omega,by omega,by omega,z,by omega,
    g.away r s,?_⟩
  rw [show a+b+(c+e)=a+c+(b+e) by omega]
  exact t.away r (by omega)

theorem turn (w : Peak h x y) : Peak (h+1) x x := by
  obtain ⟨a,b,c,e,i,rfl,rfl,rfl,p,r,s,y,z,g,t⟩:=w
  refine ⟨a,a,c,c,i+1,by omega,rfl,rfl,p,by omega,by omega,y,y,g.turn,?_⟩
  rw [show i+1+2=i+2+1 by omega]
  exact t.turn

theorem covers (w : Peak h x y) :
    Leading (h+3) (x+y) ∧ Leading (h+4) (x+y) ∧ Leading (h+5) (x+y) := by
  obtain ⟨a,b,c,e,i,rfl,rfl,rfl,p,r,s,y,z,g,t⟩:=w
  refine ⟨g.top r s,?_,t.both p r s y z⟩
  by_cases d : b<a+c
  · exact t.extraStart r s d
  · exact g.extraEnd r s y z (by omega)

end Peak
#print axioms Peak.covers

end
end Geodesics.Hex.Paths
