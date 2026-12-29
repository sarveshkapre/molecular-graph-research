import HexSwitch
/-! Transport two distance and count readings from the old edge of a chain
to its current exposed edge. No global lattice assumption is used. -/
namespace Geodesics.Hex
set_option autoImplicit false
open Edge
noncomputable section

def Signal (n : Nat) (x y : Ray) : Prop :=
  ∃ S : Tile, ∃ p : Port S.e, Cost S n ∧ S.e.ray p.x=x ∧ S.e.ray p.y=y

def project (r : Port ring) (x : Ray) : Ray :=
  ((cross x (ring.ray r.x)).1,(cross x (ring.ray r.x)).2,cross x (ring.ray r.y))

namespace Signal
variable {n : Nat} {x y : Ray}

theorem up (h : Signal n x y) (r : Port ring) :
    Signal (n+1) (project r x) (project r y) := by
  obtain ⟨S,p,t,rfl,rfl⟩:=h
  let J := Join.join S.e ring
  let u : Tile := ⟨r.move J.swap, .fuse J S.free hexagon.free S.form .unit,r.moveFree J.swap⟩
  refine ⟨u,r.across J.swap p,?_,?_,?_⟩
  · have a:=pasteCost S hexagon p n 2 t (by rfl)
    rw [show n+2-1=n+1 by omega] at a
    exact a
  all_goals
    have z (v : S.e.g.V) : u.e.ray (J.i v)=project r (S.e.ray v) := by
      have a:=J.through v r.x
      have b:=J.through v r.y
      have c:=congrArg Prod.fst a
      have d:=congrArg Prod.snd a
      have z := (val_comm J.net (J.j r.y) (J.i v)).trans b
      exact Prod.ext ((J.net.ok.symD (J.j r.x) (J.i v)).trans c)
        (Prod.ext ((J.net.ok.symW (J.j r.x) (J.i v)).trans d) z)
    first | exact z p.x | exact z p.y

theorem reach (h : Signal n x y) :
    Found (2*n+9) (changeBy ([(2,1,1,1),(3,2,2,1),(2,1,3,2),(1,1,2,1)].map (carry x y))) := by
  obtain ⟨S,p,t,rfl,rfl⟩:=h
  let T : Tile := ⟨p.edge,S.form,p.free⟩
  have a:=pasteCost S hexagon p n 2 t (by rfl)
  rw [show n+2-1=n+1 by omega] at a
  have c : Cost T n:=t
  apply increment c a
  exact (S.pasteRead hexagon p).trans ((ringRead.map _).append_left _)

end Signal

def beam (h a b : Nat) : Ray := (h,a,h+1,b)

theorem projLine (h a b : Nat) (le : a≤b) :
    project line (beam h a b) = beam (h+2) a (a+b) := by
  have x : ring.ray line.x=(2,1,3,2) := by decide +kernel
  have y : ring.ray line.y=(3,2,2,1) := by decide +kernel
  simp [project,x,y,cross,extend,beam]
  omega

theorem projOther (h a b : Nat) (le : a≤b) :
    project line (reflect (beam h a b)) = reflect (beam (h+2) a (a+b)) := by
  have x : ring.ray line.x=(2,1,3,2) := by decide +kernel
  have y : ring.ray line.y=(3,2,2,1) := by decide +kernel
  simp [project,x,y,cross,extend,beam,reflect,show ¬h+1<h by omega]
  omega

theorem projTurn (h a b : Nat) :
    project turn (beam h a b) = beam (h+1) a a := by
  have x : ring.ray turn.x=(1,1,2,1) := by decide +kernel
  have y : ring.ray turn.y=(2,1,3,2) := by decide +kernel
  simp [project,x,y,cross,extend,beam]

theorem projOtherTurn (h a b : Nat) (le : a≤b) :
    project turn (reflect (beam h a b)) = beam (h+2) b (a+b) := by
  have x : ring.ray turn.x=(1,1,2,1) := by decide +kernel
  have y : ring.ray turn.y=(2,1,3,2) := by decide +kernel
  simp [project,x,y,cross,extend,beam,reflect,show ¬h+1<h by omega]
  omega

theorem rail (i : Nat) : Signal (i+2) (beam (2*i+2) 1 (i+2))
    (reflect (beam (2*i+2) 1 (i+2))) := by
  induction i with
  | zero =>
    let T : Tile:=⟨line.edge,.unit,line.free⟩
    exact ⟨T,line.flip hexagon.free,rfl,by decide +kernel,by decide +kernel⟩
  | succ i ih =>
    have z:=ih.up line
    rw [projLine _ _ _ (by omega),projOther _ _ _ (by omega)] at z
    rw [show 2*i+2+2=2*(i+1)+2 by omega,show 1+(i+2)=i+1+2 by omega] at z
    exact z

theorem elbow (i : Nat) :
    Signal (i+2) (beam (2*i+1) 1 1) (beam (2*i+2) (i+1) (i+2)) := by
  cases i with
  | zero =>
    let T : Tile:=⟨turn.edge,.unit,turn.free⟩
    exact ⟨T,turn.flip hexagon.free,rfl,by decide +kernel,by decide +kernel⟩
  | succ i =>
    have z:=(rail i).up turn
    rw [projTurn,projOtherTurn _ _ _ (by omega)] at z
    rw [show 2*i+2+1=2*(i+1)+1 by omega,show 2*i+2+2=2*(i+1)+2 by omega,
      show 1+(i+2)=i+1+2 by omega] at z
    exact z


def Along (n h a b : Nat) :=
  ∃ c d, c≤d ∧ Signal n (beam h a b) (beam (h+1) c d)

theorem Along.line {n h a b : Nat} (p : Along n h a b) (l : a≤b) :
    Along (n+1) (h+2) a (a+b) := by
  obtain ⟨c,d,k,s⟩:=p
  have g:=s.up Geodesics.Hex.line
  rw [projLine h _ _ l,projLine (h+1) _ _ k,show h+1+2=h+2+1 by omega] at g
  exact ⟨c,c+d,Nat.le_add_right ..,g⟩

theorem leftLaunch (i t : Nat) :
    Along (i+2+t) (2*(i+t)+1) 1 (t+1) := by
  induction t with
  | zero => exact ⟨i+1,i+2,by omega,elbow i⟩
  | succ t ih =>
    have g:=ih.line (by omega)
    rw [show 2*(i+t)+1+2=2*(i+(t+1))+1 by omega,show 1+(t+1)=t+1+1 by omega] at g
    exact g

theorem launch (k t : Nat) (pos : 0<t) (le : t≤k+1) :
    Along (k+2) (2*k+1) 1 t := by
  have g:=leftLaunch (k+1-t) (t-1)
  rw [show k+1-t+2+(t-1)=k+2 by omega,
    show k+1-t+(t-1)=k by omega,show t-1+1=t by omega] at g
  exact g

#print axioms launch
end
end Geodesics.Hex
