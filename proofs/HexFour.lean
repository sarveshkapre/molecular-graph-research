import HexDouble
/-! The two varying final profiles give a product of four-term
histograms. Keep the order of the rays in the fixed six-cycle. -/
namespace Geodesics.Hex
open Edge
set_option autoImplicit false
noncomputable section

def fourRays (h a b c d : Nat) :=
  [beam (h+2) b d,beam (h+3) (a+b) (c+d),beam (h+2) a c,beam (h+1) a c]

theorem asFour (h a b c d : Nat) (l : a≤b) (k : c≤d) :
    (fresh (beam h a b) (beam (h+1) c d)).Perm (fourRays h a b c d) := by
  apply (ringRead.map _).trans
  have t₂ : carry (beam h a b) (beam (h+1) c d) (2,1,1,1)=beam (h+2) b d := by
    simp [beam,carry,cross,extend,Nat.add_sub_of_le l,Nat.add_sub_of_le k]
  have t₃ : carry (beam h a b) (beam (h+1) c d) (3,2,2,1)=beam (h+3) (a+b) (c+d) := by
    simp [beam,carry,cross,extend]
    omega
  have t₄ : carry (beam h a b) (beam (h+1) c d) (2,1,3,2)=beam (h+2) a c := by
    simp [beam,carry,cross,extend]
  have t₅ : carry (beam h a b) (beam (h+1) c d) (1,1,2,1)=beam (h+1) a c := by
    simp [beam,carry,cross,extend]
  simp only [List.map_cons,List.map_nil,t₂,t₃,t₄,t₅,fourRays]
  exact List.Perm.refl _

def rowLamp (h a b : Nat) : Lamp := fun d m f =>
  f (h+1+d,a*m)+f (h+2+d,a*m)+f (h+2+d,b*m)+f (h+3+d,(a+b)*m)

theorem fourBeam (h a b c d m n e : Nat) (f : Test) :
    sum (fourRays h a b c d) (fun x => f (cross x (beam e m n))) =
      rowLamp h a b e m f := by
  simp only [fourRays,rowLamp,sum_cons,sum_nil,beam,cross,Edge.extend,
    show ¬e+1+1=e by omega]
  simp
  <;> omega

theorem matrix (h a b c d u v w i j : Nat) (f : Test) :
    interact (fourRays h a b c d) (fourRays u v w i j) f =
      packet (rowLamp h a b) v w (u+1) f := by
  rw [interact,sum_switch]
  change sum [beam (u+2) w j,beam (u+3) (v+w) (i+j),beam (u+2) v i,beam (u+1) v i] _=_
  simp only [sum_cons,sum_nil,fourBeam,packet,show u+1+1=u+2 by rfl,show u+1+2=u+3 by rfl]
  omega

theorem Frame.Pointing.read {P : Frame} {h a b : Nat} (p : P.Pointing h a b)
    (u v w i j : Nat) (f : Test) :
    double P (fourRays u v w i j) f=packet (rowLamp h a b) v w (u+1) f := by
  obtain ⟨x,l,c,d,m,y⟩:=p
  rw [double,x,y,interact_perm (asFour _ _ _ _ _ l m) (List.Perm.refl _),matrix]

def forkLamp (h a b m n : Nat) : Lamp := fun d q f =>
  rowLamp h a b d q f - rowLamp h m n d q f

theorem Frame.Forked.live {h a b m n : Nat} (p : Frame.Forked h a b m n) :
    Active (forkLamp h a b m n) := by
  obtain ⟨P,Q,s,u,v⟩:=p
  intro x y r
  obtain ⟨l,d,z⟩:=r
  refine ⟨d+1,?_⟩
  intro j t
  obtain ⟨k,c,g,e,w⟩:=z (j-1) (by omega)
  apply (s.two w).eq
  intro f
  have g₁ (B : Frame) :
      double B (fresh (beam (j-1) x y) (beam (j-1+1) c g)) f =
      double B (fourRays (j-1) x y c g) f := interact_perm (List.Perm.refl _) (asFour _ _ _ _ _ l e) f
  rw [g₁,g₁,u.read,v.read,Nat.sub_add_cancel (show 1≤j by omega)]
  simp only [packet,forkLamp]
  omega

#print axioms Frame.Forked.live
end
end Geodesics.Hex
