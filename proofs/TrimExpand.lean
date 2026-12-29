import TrimWitness
/-! Encode signed integers by honest lists of positive multiplicities. -/
namespace Geodesics.Trim
open Synthesis Pyrene
set_option autoImplicit false
set_option maxHeartbeats 1000000

def node (b r i : Nat) := (i+1+b)^r
def side (x : Vec) (b r : Nat) : Nat → List Nat
 | 0 => []
 | i+1 => side x b r i ++ List.replicate (x i).toNat (node b r i)
def other (x : Vec) : Vec := fun i => -(x i)
def places (b r n : Nat) := (List.range n).map (node b r)

theorem shorter_list (x : Vec) (b r n : Nat) :
    side x b r n⊆places b r n := by
  induction n with
  | zero => intro i v;cases v
  | succ n ih =>
    intro i hi
    rw [side,List.mem_append] at hi
    rw [places,List.range_succ,List.map_append,List.mem_append]
    rcases hi with a|a
    · exact Or.inl (ih a)
    · have j:=(List.mem_replicate.mp a).2
      exact Or.inr (by simp [j])

theorem single_step (x : Vec) (b r n e : Nat) :
    moment (points (side x b r (n+1))) e=
      moment (points (side x b r n)) e+(x n).toNat*((node b r n:Int)^e) := by
  rw [side,points,List.map_append,mom_add]
  have h (k a : Nat) : moment (points (List.replicate k a)) e=(k:Int)*(a:Int)^e := by
    induction k with
    | zero => simp [points,moment]
    | succ k ih =>
      rw [List.replicate_succ]
      change moment (((a:Int),1)::points (List.replicate k a)) e=_
      rw [moment_cons,ih,Int.natCast_succ,Int.add_mul,Int.one_mul];omega
  exact congrArg (fun y => moment (points (side x b r n)) e+y) (h _ _)

theorem expand (x : Vec) (b r n e : Nat) :
    transfer (side x b r n) (side (other x) b r n) e =pm n x ((b:Int)+1) (r*e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [transfer,single_step,single_step]
    have f : (node b r n:Int)^e=((n:Int)+((b:Int)+1))^(r*e) := by
      rw [node,Int.natCast_pow,←Int.pow_mul,Int.natCast_add,Int.natCast_succ,
          show (n:Int)+1+b=n+((b:Int)+1) by omega]
    have k : ((x n).toNat:Int)-((other x n).toNat:Int)=x n := by unfold other;omega
    have j:=congrArg (fun t => t*((node b r n:Int)^e)) k
    rw [Int.sub_mul] at j
    unfold transfer at ih
    change _=pm n x ((b:Int)+1) (r*e)+x n*((n:Int)+((b:Int)+1))^(r*e)
    rw [←f];omega

theorem cardinal (x : Vec) (b r n : Nat) :
    (((side x b r n).length+(side (other x) b r n).length:Nat):Int)=mass n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [side,List.length_append,List.length_replicate]
    change _=mass n x+mag (x n)
    unfold other mag at *
    omega

theorem equal_length (l r : List Nat) (t : transfer l r 0=0) : l.length=r.length := by
  have a (s : List Nat) : moment (points s) 0=(s.length:Int) := by
    induction s with
    | nil => rfl
    | cons p s ih =>
      change moment (((p:Int),1)::points s) 0=_
      rw [moment_cons,ih,List.length_cons];simp;omega
  rw [transfer,a,a] at t;omega

theorem exact_list (n k r b : Nat) (x : Vec) (p : 0<r)
    (h : ∀ s, Exact (pm n x s) (r*k)) :
    Exact (transfer (side x b r n) (side (other x) b r n)) k := by
  refine ⟨fun e u => ?_,?_⟩
  · rw [expand];exact (h _).1 _ (Nat.mul_lt_mul_of_pos_left u p)
  rw [expand];exact (h _).2

#print axioms exact_list
end Geodesics.Trim
