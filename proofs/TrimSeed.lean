import TrimRoot
import ChDetect
/-! The subset collision from the public proof has coefficients 0, 1 or -1.
We retain this fact when extracting the first inequality. -/
namespace Geodesics.Trim
open Synthesis Tarry
set_option autoImplicit false
set_option maxHeartbeats 1400000

def indicator (l : List Nat) : Vec := fun i => (l.count i : Int)
theorem sum_range (n : Nat) (f : Vec) :
    tot n f=((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tot,List.range_succ,ih]

theorem count_values (l : List Nat) (i : Nat) (h : ordered l) :
    l.count i≤1 := by
  induction l with
  | nil => simp
  | cons x s ih =>
    obtain ⟨lt,p⟩:=List.pairwise_cons.mp h
    by_cases b : x=i
    · subst x
      have n : i∉s := fun q => Nat.lt_irrefl _ (lt i q)
      simp [List.count_eq_zero_of_not_mem n]
    simpa [List.count_cons,b] using ih p

theorem region (l : List Nat) (N : Nat) (h : allowed N l) :
    Fits (N+1) (indicator l) := by
  intro i t
  have v : i∉l := fun q => by have:=h i q;omega
  simp [indicator,List.count_eq_zero_of_not_mem v]

theorem record (l : List Nat) (N e : Nat) (h : allowed N l) :
    pm (N+1) (indicator l) 0 e=Pyrene.moment (points l) e := by
  have u : l⊆List.range (N+1) := by
    intro i a;apply List.mem_range.mpr;have:=h i a;omega
  have t:=Packed.tally_exact _ _ (fun i : Nat => (i:Int)^e) List.nodup_range u
  simp only [pm,sum_range,indicator,Int.add_zero]
  rw [show ((List.range (N+1)).map (fun i : Nat => (l.count i:Int)*(i:Int)^e)).sum=
          Packed.tally (List.range (N+1)) l (fun i : Nat => (i:Int)^e) from rfl,t]
  simp [Pyrene.moment,points,Function.comp_def]

theorem record_sub (l r : List Nat) (N e : Nat) (h : allowed N l) (v : allowed N r) :
    pm (N+1) (sub (indicator l) (indicator r)) 0 e=transfer l r e := by
  rw [transfer,←record l N e h,←record r N e v]
  have q (n : Nat) : pm n (sub (indicator l) (indicator r)) 0 e=
      pm n (indicator l) 0 e-pm n (indicator r) 0 e := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [pm,tot,sub,Int.sub_mul] at ih ⊢;omega
  exact q _

theorem seed (h n : Nat) (p : 0<h) (z : 2*horizon h≤n^2) :
    ∃ x m, h≤m ∧ m≤4*n ∧ m<horizon h+1 ∧
      Flat (horizon h+1) x ∧ Exact (pm (horizon h+1) x 0) m := by
  obtain ⟨l,a,r,b,d,e⟩:=collision h p
  obtain ⟨_,f,g⟩:=bounded _ _ a
  obtain ⟨_,w,t⟩:=bounded _ _ b
  have notzero : ∃ i, i≤4*n ∧ transfer l r i≠0 := by
    apply Classical.byContradiction
    intro none
    have pos : 0<horizon h := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.mul_pos p p)
    exact d (Peak.distinguish_subsets pos z l r f w g t
      (fun i q => Classical.byContradiction (fun ne => none ⟨i,q,ne⟩)))
  obtain ⟨j,⟨ub,y⟩,zz⟩:=least (fun i => i≤4*n ∧ transfer l r i≠0) notzero
  have low (i : Nat) (q : i<j) : transfer l r i=0:=
    Classical.byContradiction fun ne => zz i q ⟨by omega,ne⟩
  let x:=sub (indicator l) (indicator r)
  have size : Flat (horizon h+1) x := by
    refine ⟨(region l _ f).minus (region r _ w),?_⟩
    intro i
    have :=count_values l i g
    have :=count_values r i t
    unfold x sub indicator mag;omega
  have val : pm (horizon h+1) x 0=transfer l r := funext fun i => record_sub _ _ _ i f w
  have good : Exact (pm (horizon h+1) x 0) j := by rw [val];exact ⟨low,y⟩
  refine ⟨x,j,Nat.le_of_not_gt (fun s => y (e j s)),ub,?_,size,good⟩
  obtain ⟨u,_,_,k⟩:=source size.1 ((match_exact ..).mp good)
  apply Nat.lt_of_not_ge
  intro b'
  rw [Nat.sub_eq_zero_of_le b'] at k
  exact k rfl

#print axioms seed
end Geodesics.Trim
