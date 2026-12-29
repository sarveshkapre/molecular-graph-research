import Reversal
namespace Geodesics.Packed
open Net Sum Bundle
set_option autoImplicit false
noncomputable section

/-- A full row signal on two terminals cancels the response of every
    internal route counter. -/
def post (H : Shoulders) (A : Twig) (alt : A.g.Alternating) : SectionPair where
  g := bridge H.g A.g H.m A.v
  a := inl H.a
  b := inl H.b
  diff := fun h => H.diff (inl.inj h)
  small := subcubic_bridge _ _ _ _ H.small A.ok H.slot A.slot
  front := free_next _ _ _ _ _ H.front H.ma.symm
  back := free_next _ _ _ _ _ H.back H.mb.symm
  alt := alternating_bridge _ _ _ _ H.alt alt

theorem post_response (H : Shoulders) (A : Twig) (a : A.g.Alternating) (e : Nat) (x : Int) :
    (post H A a).response e x = H.toSectionPair.response e x +
      x^(H.height+1)*((H.hi:Int)^e-(H.lo:Int)^e)*A.row e x := by
  change (bridge H.g A.g H.m A.v).row (inl H.a) e x -
    (bridge H.g A.g H.m A.v).row (inl H.b) e x=_
  rw [row_left,row_left,weight,weight,←H.equal]
  change H.g.row H.a e x+x^H.height*(H.hi:Int)^e*(x*A.row e x)-
    (H.g.row H.b e x+x^H.height*(H.lo:Int)^e*(x*A.row e x))=
    H.g.row H.a e x-H.g.row H.b e x+_
  have alg (s t y p q z : Int) : s+y*p*(x*z)-(t+y*q*(x*z))=s-t+y*x*(p-q)*z := by grind
  rw [Int.pow_succ x H.height];exact alg ..

theorem full_counter (k q r : Nat) (p : 0<q) (b : q<2^k) (t : 0<r) (g : r<2^k) :
    ∃ H : Shoulders, H.height=2*k+3 ∧ H.hi=q ∧ H.lo=r ∧ H.size≤1+2*Binary.capacity k ∧
      H.toSectionPair.span = 2*(2*k+3) := by
  obtain ⟨A,i,j,l⟩:=Binary.represent k q p b
  obtain ⟨B,s,u,v⟩:=Binary.represent k r t g
  have eq:=i.trans s.symm
  obtain ⟨a,h,o,w⟩:=Shoulders.specifications A B eq
  refine ⟨Shoulders.glue A B eq,by omega,by omega,by omega,by omega,?_⟩
  change A.g.D A.b A.a+1+dot.D 0 0+1+B.span=_
  rw [A.g.ok.symD,selfD]
  change A.span+1+0+1+B.span=_
  omega

def unitCost (k L : Nat) := 4*Binary.capacity k+2*L+6
def radius (k i : Nat) := 2*k+4+i
def Signal (k L i budget : Nat) (f : Nat → Int) :=
  ∃ A : SectionPair, A.span=2*radius k i ∧ A.size+2≤budget ∧
    ∀ e x, A.response e x=x^(radius k i+1+L)*f e

theorem single (k L q r c : Nat) (l : 0<L)
    (p : 0<q) (u : q<2^k) (t : 0<r) (v : r<2^k) (b : c≤2^L) :
    Signal k L 0 (unitCost k L+3*c) (move q r c) := by
  obtain ⟨H,s,y,z,n,span⟩:=full_counter k q r p u t v
  obtain ⟨A,B,i,j,_,w,x⟩:=Leaves.realize L c l b
  have same : (post H A i).span=(post H B j).rev.span := (SectionPair.rev_span _).symm
  refine ⟨fuse _ _ same,?_,?_,?_⟩
  · rw [middle]
    change H.toSectionPair.span+2=2*radius k 0
    unfold radius;omega
  · rw [count]
    change (bridge H.g A.g H.m A.v).vertices.length +
      (bridge H.g B.g H.m B.v).vertices.length+2+2≤_
    rw [vertex_count,vertex_count]
    unfold Shoulders.size at n;unfold unitCost;omega
  · intro e X
    have alg (r a b y : Int) : X*(r+y*a+ -(r+y*b))=X*y*(a-b) := by grind
    rw [add_response,SectionPair.rev_resp,post_response,post_response,alg,x,y,z,move]
    have d : radius k 0+1+L = (H.height+1+1)+L := by unfold radius;omega
    rw [d,Int.pow_add X (H.height+1+1) L,Int.pow_succ X (H.height+1)];ac_rfl

theorem Signal.add {k L i a b : Nat} {f g : Nat → Int}
    (h : Signal k L i a f) (j : Signal k L i b g) :
    Signal k L (i+1) (a+b) (fun e => f e+g e) := by
  obtain ⟨A,p,q,r⟩:=h
  obtain ⟨B,t,u,v⟩:=j
  have same:=p.trans t.symm
  refine ⟨fuse _ _ same,?_,?_,?_⟩
  · rw [middle,p];unfold radius;omega
  · rw [count];omega
  · intro e x
    have d : radius k (i+1)+1+L = radius k i+1+L+1 := by unfold radius;omega
    rw [add_response,r,v,d,Int.pow_succ x (radius k i+1+L),Int.mul_comm _ x,Int.mul_assoc,Int.mul_add (x^(radius k i+1+L)) (f e) (g e)]

end
end Geodesics.Packed
