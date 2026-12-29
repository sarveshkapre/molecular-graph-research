import HexSignal
/-! Changing a single terminal cell gives four terms. The dependence on
the second endpoint disappears when both old signals point the same way. -/
namespace Geodesics.Hex
open Edge
set_option autoImplicit false
noncomputable section

def mark (d a : Nat) (f : Test) :=
  f (d+6,2*a)-f (d+6,a)+ (f (d+7,2*a)-f (d+7,a))+
  (f (d+8,5*a)-f (d+8,4*a))

theorem markEq (d a b : Nat) (f : Test) : changeBy [beam d a b] f = mark d a f := by
  have y : ¬d+1+1=d := by omega
  simp [mark,changeBy,interact,HexCaps.surplus,HexCaps.deficit,beam,cross,extend,y,
    Nat.add_comm 6 d,Nat.add_comm 7 d,Nat.add_comm 8 d]
  omega

theorem single (z : Ray) (l : List Ray) (f : Test) :
    changeBy (z::l) f = changeBy [z] f+changeBy l f := change_append [z] l f

def terminal (h a b : Nat) (f : Test) :=
  mark (h+1) a f + mark (h+2) a f + mark (h+2) b f + mark (h+3) (a+b) f

theorem Along.finish {n h a b : Nat} (p : Along n h a b) (l : a≤b) :
    Found (2*n+9) (terminal h a b) := by
  obtain ⟨c,d,k,s⟩:=p
  apply s.reach.congr
  intro f
  have t₂ : carry (beam h a b) (beam (h+1) c d) (2,1,1,1)=beam (h+2) b d := by
    simp [beam,carry,cross,extend,Nat.add_sub_of_le l,Nat.add_sub_of_le k]
  have t₃ : carry (beam h a b) (beam (h+1) c d) (3,2,2,1)=beam (h+3) (a+b) (c+d) := by
    simp [beam,carry,cross,extend]
    omega
  have t₄ : carry (beam h a b) (beam (h+1) c d) (2,1,3,2)=beam (h+2) a c := by
    simp [beam,carry,cross,extend]
  have t₅ : carry (beam h a b) (beam (h+1) c d) (1,1,2,1)=beam (h+1) a c := by
    simp [beam,carry,cross,extend]
  simp only [List.map_cons,List.map_nil,t₂,t₃,t₄,t₅]
  rw [single,single _ [_,_],single _ [_],markEq,markEq,markEq,markEq]
  unfold terminal
  omega

theorem trial {k t : Nat} (pos : 0<t) (le : t≤k+1) :
    Found (2*k+13) (terminal (2*k+1) 1 t) := by
  have z:=(launch k t pos le).finish pos
  rw [show 2*(k+2)+9=2*k+13 by omega] at z
  exact z

#print axioms trial
end
end Geodesics.Hex
