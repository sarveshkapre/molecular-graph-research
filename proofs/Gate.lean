import Lane
namespace Geodesics.Packed
open Net Sum Bundle Port Shoulders
set_option autoImplicit false
noncomputable section

theorem reflected (A : Tube) (e : Nat) (x : Int) :
    (glue A A rfl).toSectionPair.response e x=0 := by
  change (arms A A).row (inl (inr A.b)) e x - (arms A A).row (inr A.b) e x=0
  unfold Shoulders.arms
  rw [row_left,row_right]
  unfold Shoulders.pre
  rw [row_right,weight_cross,row_left,weight_self]
  have alg (a b y z : Int) :
      a+b*(x*y)+(1*x*b)*(x*z)-(a+b*(x*(y+1*(x*z))))=0 := by grind
  exact alg ..

theorem line (R : Nat) (p : 2≤R) :
    ∃ H : Shoulders, H.toSectionPair.span=2*R ∧ H.size=2*R+1 ∧
     (∀ e x, H.toSectionPair.response e x=0) ∧
     (∀ e x, H.g.weight H.a H.m e x=H.g.weight H.b H.m e x) := by
  let A:=Tube.line (R-2)
  obtain ⟨s,_,u⟩:=Tube.line_spec (R-2)
  obtain ⟨_,y,z,n⟩:=Shoulders.specifications A A rfl
  change A.span=R-2+1 at s
  change A.size=R-2+2 at u
  refine ⟨glue A A rfl,?_,by omega,reflected A,?_⟩
  · change A.g.D A.b A.a+1+dot.D 0 0+1+A.span=_
    rw [A.g.ok.symD,selfD]
    change A.span+1+0+1+A.span=_
    omega
  · intro e x
    let H:=glue A A rfl
    have m : H.hi=H.lo := y.trans z.symm
    change H.g.weight H.a H.m e x=H.g.weight H.b H.m e x
    rw [weight_sym,weight_sym H.g H.b,weight,weight,←H.equal]
    unfold hi lo at m;rw [m]

structure Outlet extends SectionPair where
  m : g.V
  ready : g.Free m
  l : a≠m
  r : b≠m
  eq : ∀ e x, g.weight a m e x=g.weight b m e x

theorem close (A : SectionPair) (R : Nat) (p : 2≤R) (h : A.span=2*R) :
    ∃ D : Outlet, D.toSectionPair.size=A.size+2*R+3 ∧
       ∀ e x, D.toSectionPair.response e x=x*A.response e x := by
  obtain ⟨H,s,n,t,y⟩:=line R p
  let B:=H.toSectionPair
  have same : A.span=B.span := h.trans s.symm
  let F:=Bundle.fuse A B same
  have j : F.g.Free (east H.m) := by
    have a : H.g.D H.a H.m≠0 := fun e => H.ma ((H.g.ok.zero _ _).mp e)
    have b : H.g.D H.b H.m≠0 := fun e => H.mb ((H.g.ok.zero _ _).mp e)
    have sl:=H.slot;unfold Free at sl
    change (Double.near A H.toSectionPair (east H.m)).length≤2
    simp [Double.near,Double.arm,link,a,b,sl]
  have eq (e : Nat) (x : Int) : F.g.weight F.a (east H.m) e x=F.g.weight F.b (east H.m) e x := by
    refine (sourceWeight A B same e x (east H.m)).trans
      (Eq.trans ?_ (sinkWeight A B same e x (east H.m)).symm)
    change x^(H.g.D H.a H.m+1)*(H.g.W H.a H.m:Int)^e=
      x^(H.g.D H.b H.m+1)*(H.g.W H.b H.m:Int)^e
    rw [Int.pow_succ,Int.pow_succ x (H.g.D H.b H.m),Int.mul_comm _ x,
      Int.mul_comm (x^(H.g.D H.b H.m)) x,Int.mul_assoc,Int.mul_assoc]
    exact congrArg (x*·) (y e x)
  refine ⟨⟨F,east H.m,j,(fun e => by cases e),(fun e => by cases e),eq⟩,?_,?_⟩
  · change F.size=_
    have q:=Bundle.count A B same
    change F.size=A.size+H.size+2 at q;omega
  · intro e x
    have g:=Bundle.add_response A B same e x
    rw [show B.response e x=0 from t e x,Int.add_zero] at g
    exact g

namespace Outlet
open Exchange
variable (D : Outlet) (U V : Twig)
def plug : Twig where
  g:=both D.g D.a D.b (Lens.root U) (Lens.root V)
  v:=inl (inl D.m)
  ok:=subcubic_bridge _ _ _ _ (subcubic_bridge _ _ _ _ D.small U.ok D.front U.slot) V.ok
    (free_next _ _ _ _ _ D.back D.diff) V.slot
  slot:=free_next _ _ _ _ _ (free_next _ _ _ _ _ D.ready D.l) (fun e => D.r (inl.inj e))

theorem size : (D.plug U V).g.vertices.length =
    D.toSectionPair.size + U.g.vertices.length + V.g.vertices.length := by
  change (bridge (bridge D.g U.g D.a U.v) V.g (inl D.b) V.v).vertices.length=_
  rw [vertex_count,vertex_count];rfl

theorem alt_plug (u : U.g.Alternating) (v : V.g.Alternating) :
    (D.plug U V).g.Alternating :=
  alternating_bridge _ _ _ _ (alternating_bridge _ _ _ _ D.alt u) v

theorem rows (e : Nat) (x : Int) : (D.plug U V).row e x=(D.plug V U).row e x := by
  change (both D.g D.a D.b (Lens.root U) (Lens.root V)).row (inl (inl D.m)) e x=
    (both D.g D.a D.b (Lens.root V) (Lens.root U)).row (inl (inl D.m)) e x
  unfold both
  rw [add_row,add_row,add_row,add_row]
  unfold add
  rw [weight_left,weight_left,D.eq];omega
end Outlet

def shell (k L i : Nat) := radius k i + 3 + 2*L

theorem Signal.scaleUp {k L i m : Nat} {f : Nat → Int} (h : Signal k L i m f)
    (b : Nat) (p : 0<L) (u : b≤2^L) :
    Packet (shell k L i) (m+2*radius k i+1+3*b+2*L) (fun e => (b:Int)*f e) := by
  obtain ⟨A,s,n,t⟩:=h
  obtain ⟨D,j,w⟩:=close A (radius k i) (by unfold radius;omega) s
  obtain ⟨U,V,a,c,_,z,v⟩:=Leaves.realize L b p u
  refine ⟨D.plug U V,D.plug V U,D.alt_plug _ _ a c,D.alt_plug _ _ c a,?_,?_,D.rows _ _,?_⟩
  · rw [Outlet.size,Outlet.size];omega
  · rw [Outlet.size];omega
  · intro e x
    have r := Exchange.swap D.g D.a D.b (Lens.root U) (Lens.root V) e x
    change (D.plug U V).g.index e x-(D.plug V U).g.index e x=
       x*D.toSectionPair.response e x*(U.row e x-V.row e x) at r
    have level : shell k L i = (radius k i+1+L+1+1)+L := by unfold shell;omega
    rw [r,w,t,v,level,Int.pow_add x (radius k i+1+L+1+1) L,
      Int.pow_succ x (radius k i+1+L+1),Int.pow_succ x (radius k i+1+L)]
    dsimp only
    ac_rfl
end
end Geodesics.Packed
