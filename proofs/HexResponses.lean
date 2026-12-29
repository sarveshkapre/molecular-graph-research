import HexLate
namespace Geodesics.Hex
open Edge
set_option autoImplicit false
noncomputable section

theorem Signal.reach5 {n : Nat} {x y : Ray} (h : Signal n x y) :
    Found (2*n+11) (changeBy5 ([(2,1,1,1),(3,2,2,1),(2,1,3,2),(1,1,2,1)].map (carry x y))) := by
  obtain ⟨S,p,t,rfl,rfl⟩:=h
  let T : Tile := ⟨p.edge,S.form,p.free⟩
  have a:=pasteCost S hexagon p n 2 t (by rfl)
  rw [show n+2-1=n+1 by omega] at a
  have c : Cost T n:=t
  apply increment5 c a
  exact (S.pasteRead hexagon p).trans ((ringRead.map _).append_left _)


def mark5 (d a : Nat) (f : Test) :=
  f (d+6,2*a)-f (d+6,a)+ (f (d+7,2*a)-f (d+7,a))+
  (f (d+8,5*a)-f (d+8,4*a))+
  (f (d+9,5*a)-f (d+9,4*a))+(f (d+10,8*a)-f (d+10,7*a))

theorem markEq5 (d a b : Nat) (f : Test) : changeBy5 [beam d a b] f = mark5 d a f := by
  have y : ¬d+1+1=d := by omega
  simp [mark5,changeBy5,interact,HexCaps.surplus5,HexCaps.deficit5,HexCaps.surplus,HexCaps.deficit,beam,cross,extend,y,
    Nat.add_comm 6 d,Nat.add_comm 7 d,Nat.add_comm 8 d,Nat.add_comm 9 d,Nat.add_comm 10 d]
  omega

theorem single5 (z : Ray) (l : List Ray) (f : Test) :
    changeBy5 (z::l) f = changeBy5 [z] f+changeBy5 l f := change_append5 [z] l f

def terminal5 (h a b : Nat) (f : Test) :=
  mark5 (h+1) a f + mark5 (h+2) a f + mark5 (h+2) b f + mark5 (h+3) (a+b) f

theorem Along.finish5 {n h a b : Nat} (p : Along n h a b) (l : a≤b) :
    Found (2*n+11) (terminal5 h a b) := by
  obtain ⟨c,d,k,s⟩:=p
  apply s.reach5.congr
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
  rw [single5,single5 _ [_,_],single5 _ [_],markEq5,markEq5,markEq5,markEq5]
  unfold terminal5
  omega


abbrev Lamp := Nat → Nat → Test → Int
def packet (z : Lamp) (a b h : Nat) (f : Test) :=
  z h a f + z (h+1) a f + z (h+1) b f + z (h+2) (a+b) f

def Active (z : Lamp) := ∀ a b, Reach a b → Late (packet z a b)

theorem active : Active mark := by
  rintro a b ⟨le,r,u⟩
  apply Late.earlier (P:=packet mark a b) 1
  refine ⟨r,fun h l => ?_⟩
  obtain ⟨n,w⟩:=u h l
  exact ⟨_,w.finish le⟩

theorem active5 : Active mark5 := by
  rintro a b ⟨le,r,u⟩
  apply Late.earlier (P:=packet mark5 a b) 1
  refine ⟨r,fun h l => ?_⟩
  obtain ⟨n,w⟩:=u h l
  exact ⟨_,w.finish5 le⟩

/-- Six terminal edges, arranged so that all delayed terms cancel. -/
theorem sixStates (z : Lamp) (m : Active z) (q : Nat) (l : 0<q) :
    Late (fun d f => z d (3*q) f-z d (2*q) f) := by
  have u:=Reach.level q l
  have v:Reach (2*q) (2*q):=Reach.level _ (by omega)
  have w:Reach (3*q) (3*q):=Reach.level _ (by omega)
  have s:Reach q (3*q):=by simpa only [show q+(q+q)=3*q by omega] using u.next.next
  have r:Reach (2*q) (3*q):=by
    rw [show 2*q=q+q by omega,show 3*q=q+(q+q) by omega]
    exact u.next.rev
  have a:Reach (2*q) (4*q):=by rw [show 4*q=2*q+2*q by omega];exact v.next
  have b:Reach q (4*q):=by rw [show 4*q=q+3*q by omega];exact s.next
  have c:=(((((m _ _ w).sub (m _ _ a)).sub (m _ _ s)).sub (m _ _ r)).add (m _ _ b)).add (m _ _ v)
  apply c.congr
  intro d f
  simp only [packet,show 3*q+3*q=2*q+4*q by omega,show q+3*q=2*q+2*q by omega,
    show 2*q+3*q=q+4*q by omega]
  omega

#print axioms active5
#print axioms sixStates
end
end Geodesics.Hex
