import HexFrame

/-! The two choices at a fork have identical outlet data and different
inputs. A continuation of either choice can use the same moves. -/
namespace Geodesics.Hex.Frame
open Edge
set_option autoImplicit false
noncomputable section

structure Matched (P Q : Frame) : Prop where
  surface : P.Surface Q
  u : P.U=Q.U
  v : P.V=Q.V

theorem Matched.step {P Q : Frame} (p : Matched P Q) (r : Port ring) :
    Matched (P.extend r) (Q.extend r) :=
  ⟨p.surface.step p.u p.v r r,by rw [newU,newU,p.u],by rw [newV,newV,p.v]⟩

def Pointing (P : Frame) (h a b : Nat) :=
  P.X=beam h a b ∧ a≤b ∧ ∃ c d, c≤d ∧ P.Y=beam (h+1) c d

theorem Pointing.next {P : Frame} {h a b : Nat} (p : Pointing P h a b) :
    Pointing (P.extend line) (h+2) a (a+b) := by
  obtain ⟨x,l,c,d,m,y⟩:=p
  refine ⟨by rw [newX,x,projLine _ _ _ l],by omega,c,c+d,by omega,?_⟩
  rw [newY,y,projLine _ _ _ m,show h+1+2=h+2+1 by omega]

theorem Pointing.swap {P : Frame} {h a b : Nat} (p : Pointing P h a b) :
    Pointing (P.extend far) (h+2) b (a+b) := by
  obtain ⟨x,l,c,d,m,y⟩:=p
  refine ⟨by rw [newX,x,projectFar _ _ _ l],by omega,d,c+d,by omega,?_⟩
  rw [newY,y,projectFar _ _ _ m,show h+1+2=h+2+1 by omega]

theorem stem (i : Nat) :
    ∃ P : Frame, P.U=beam (2*i+1) 1 (i+1) ∧ P.V=beam (2*i+2) 1 (i+2) ∧
      P.X=reflect (beam (2*i+1) 1 (i+1)) ∧ P.Y=reflect (beam (2*i+2) 1 (i+2)) := by
  induction i with
  | zero =>
    refine ⟨base,?_,?_,?_,?_⟩ <;> decide +kernel
  | succ i ih =>
    obtain ⟨P,u,v,x,y⟩:=ih
    refine ⟨P.extend line,?_,?_,?_,?_⟩ <;>
      simp only [newX,newY,newU,newV,u,v,x,y,projLine _ _ _ (show 1≤i+1 by omega),
        projLine _ _ _ (show 1≤i+2 by omega),projOther _ _ _ (show 1≤i+1 by omega),
        projOther _ _ _ (show 1≤i+2 by omega),show 2*i+1+2=2*(i+1)+1 by omega,
        show 2*i+2+2=2*(i+1)+2 by omega,show 1+(i+1)=i+1+1 by omega,
        show 1+(i+2)=i+1+2 by omega]

def Forked (h a b m n : Nat) :=
  ∃ P Q : Frame, Matched P Q ∧ Pointing P h a b ∧ Pointing Q h m n

theorem Forked.lineStep {h a b m n : Nat} (p : Forked h a b m n) :
    Forked (h+2) a (a+b) m (m+n) := by
  obtain ⟨P,Q,s,u,v⟩:=p
  exact ⟨_,_,s.step line,u.next,v.next⟩

theorem Forked.farStep {h a b m n : Nat} (p : Forked h a b m n) :
    Forked (h+2) b (a+b) n (m+n) := by
  obtain ⟨P,Q,s,u,v⟩:=p
  exact ⟨_,_,s.step far,u.swap,v.swap⟩

theorem startFork (t : Nat) (ht : 0<t) :
    Forked (2*t+3) (t+1) (2*t+1) t (2*t+1) := by
  cases t with
  | zero => omega
  | succ i =>
    obtain ⟨P,u,v,x,y⟩:=stem i
    let T:=P.extend turn
    have h : Pointing T (2*i+3) (i+1) (i+2) := by
      refine ⟨?_,by omega,i+2,i+3,by omega,?_⟩
      · unfold T
        rw [newX,x,projOtherTurn _ _ _ (by omega)]
        congr 1 <;> omega
      · unfold T
        rw [newY,y,projOtherTurn _ _ _ (by omega)]
        congr 1 <;> omega
    have e : T.Surface T := ⟨List.Perm.refl _,rfl,rfl⟩
    have s : Matched (T.extend far) (T.extend line) := by
      refine ⟨e.step rfl rfl _ _,?_,?_⟩
      · simp only [T,newU,u,projTurn,projectFar _ _ _ (Nat.le_refl _),projLine _ _ _ (Nat.le_refl _)]
      · simp only [T,newV,v,projTurn,projectFar _ _ _ (Nat.le_refl _),projLine _ _ _ (Nat.le_refl _)]
    rw [show 2*(i+1)+3=2*i+3+2 by omega,show 2*(i+1)+1=(i+1)+(i+2) by omega]
    exact ⟨_,_,s,h.swap,h.next⟩

def idx (t j : Nat) := t+j*(2*t+1)

theorem longer (t j : Nat) (ht : 0<t) :
    Forked (2*t+5+2*j) (2*t+1) (idx t (j+1)+1) (2*t+1) (idx t (j+1)) := by
  induction j with
  | zero =>
    have f:=(startFork t ht).farStep
    simp only [idx,Nat.zero_add,Nat.one_mul,Nat.mul_zero,Nat.add_zero]
    rw [show t+(2*t+1)+1=t+1+(2*t+1) by omega]
    exact f
  | succ j ih =>
    have r : idx t (j+1+1)=2*t+1+idx t (j+1) := by unfold idx;rw [Nat.succ_mul];omega
    rw [r,show 2*t+5+2*(j+1)=2*t+5+2*j+2 by omega,Nat.add_assoc (2*t+1) (idx t (j+1)) 1]
    exact ih.lineStep

#print axioms startFork
#print axioms longer
end
end Geodesics.Hex.Frame
