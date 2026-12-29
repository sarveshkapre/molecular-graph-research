import ShellLocal
/-! An effect is a signed difference attainable in every prescribed finite distance window. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

def Effect (p : Test → Int) := ∀ d, ∃ S T : Tile,
    ValidTile S ∧ ValidTile T ∧ S.e.g.vertices.length=T.e.g.vertices.length ∧
    Near d S T ∧ ∀ f, Scoped d f → score S.e.g f-score T.e.g f=p f

namespace Effect
variable {p q : Test → Int}
theorem zero : Effect (fun _ => 0) :=
  fun _ => ⟨hexagon,hexagon,pureRing,pureRing,rfl,Same.refl _,fun _ _ => Int.sub_self _⟩
theorem neg (h : Effect p) : Effect (fun f => -p f) := by
  intro d
  obtain ⟨S,T,s,t,a,e,v⟩:=h d
  exact ⟨T,S,t,s,a.symm,fun g l => (e g l).symm,fun f m => by change _ = -p f;have :=v f m;omega⟩
theorem add (h : Effect p) (z : Effect q) : Effect (fun f => p f+q f) := by
  intro d
  obtain ⟨S,T,s,t,a,e,v⟩:=h d
  obtain ⟨U,V,u,w,b,j,c⟩:=z d
  refine ⟨fork S U,fork T V,s.forked u,t.forked w,?_,e.forked j,?_⟩
  · rw [forkLength,forkLength,a,b]
  · intro f m;rw [e.joinScore j f m,v f m,c f m]
theorem sub (h : Effect p) (z : Effect q) : Effect (fun f => p f-q f) := by
  simpa only [Int.sub_eq_add_neg] using h.add z.neg
theorem scale (h : Effect p) (n : Nat) : Effect (fun f => (n:Int)*p f) := by
  induction n with
  | zero => simpa using zero
  | succ n ih =>
    simpa only [Int.natCast_succ,Int.add_mul,Int.one_mul] using ih.add h
theorem times (h : Effect p) (n : Int) : Effect (fun f => n*p f) := by
  cases n with
  | ofNat n => exact h.scale n
  | negSucc n =>
    have a : Int.negSucc n = -((n+1:Nat):Int) := rfl
    simpa only [a,Int.neg_mul] using (h.scale (n+1)).neg
theorem congr (h : Effect p) (e : ∀ f, p f=q f) : Effect q := funext e ▸ h
end Effect

def jacket (P : Tile) : Tile := hexagon.paste P line
def buffer : Nat → Tile → Tile
| 0,P => P
| k+1,P => jacket (buffer k P)

theorem buffered {P : Tile} (p : ValidTile P) (d : Nat) : ValidTile (buffer d P) := by
  induction d with
  | zero => exact p
  | succ d ih => exact pureRing.paste ih line

theorem farther (x y : Ray) (d : Nat) (a : 1≤x.1) (b : 1≤x.2.2.1)
    (h : d≤y.1) (l : d≤y.2.2.1) : d+1≤(cross x y).1 := by
  unfold cross extend
  split <;> simp [reflect] <;> omega

theorem allNear (P Q : Tile) (d : Nat) : Near d (buffer d P) (buffer d Q) := by
  induction d with
  | zero =>
    intro g l
    have e (x : Ray) :=l x (Nat.zero_le _) (Nat.zero_le _)
    rw [sum_zero _ _ e,sum_zero _ _ e]
  | succ d ih =>
    intro g l
    simp only [buffer,jacket]
    rw [sum_permute (hexagon.pasteRead (buffer d P) line),
        sum_permute (hexagon.pasteRead (buffer d Q) line)]
    simp only [sum_append,sum_map]
    apply congrArg (fun t => sum line.edge.readings g+t)
    apply ih
    intro y h r
    exact l _ (farther (ring.ray line.x) y d (by decide +kernel) (by decide +kernel) h r)
      (farther (ring.ray line.y) y d (by decide +kernel) (by decide +kernel) h r)

def Balanced (P Q R U : Tile) := ∀ g : Ray → Int,
    sum P.e.readings g-sum Q.e.readings g = sum R.e.readings g-sum U.e.readings g
variable {P Q R U : Tile}

theorem Balanced.up (p : Balanced P Q R U) :
    Balanced (jacket P) (jacket Q) (jacket R) (jacket U) := by
  intro g
  unfold jacket
  rw [sum_permute (hexagon.pasteRead P line),sum_permute (hexagon.pasteRead Q line),
      sum_permute (hexagon.pasteRead R line),sum_permute (hexagon.pasteRead U line)]
  simp only [sum_append,sum_map]
  have :=p (fun x => g (carry (hexagon.e.ray line.x) (hexagon.e.ray line.y) x))
  omega

theorem Balanced.all (p : Balanced P Q R U) (d : Nat) :
    Balanced (buffer d P) (buffer d Q) (buffer d R) (buffer d U) := by
  induction d with
  | zero => exact p
  | succ d ih => exact ih.up

theorem Balanced.length (p : Balanced P Q R U) :
    P.e.g.vertices.length+U.e.g.vertices.length=Q.e.g.vertices.length+R.e.g.vertices.length := by
  have sizes (S : Tile) :
      sum S.e.readings (fun _ => 1)+2=(S.e.g.vertices.length:Int) := by
    have z (a : List Ray) : sum a (fun _ => 1)=(a.length:Int) := by
      induction a with
      | nil => rfl
      | cons x xs ih => rw [sum_cons,List.length_cons,ih];omega
    rw [z,S.e.size,readings,List.length_map];omega
  have :=p (fun _ => 1)
  have a:=sizes P;have b:=sizes Q;have c:=sizes R;have e:=sizes U
  omega
#print axioms allNear

end
end Geodesics.Hex.Paths
