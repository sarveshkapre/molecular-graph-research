import Factorial

namespace Geodesics.FiniteDiff
open Pyrene Synthesis
set_option autoImplicit false

/-- Two unsigned lists representing an iterated first difference. -/
def stencil : Nat → Nat → List Nat × List Nat
  | 0,t => ([t],[])
  | k+1,t =>
    let (a,b) := stencil k (t+1)
    let (c,d) := stencil k t
    (a++d,b++c)

theorem width (k t : Nat) :
    (stencil k t).1.length + (stencil k t).2.length = 2^k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [stencil,List.length_append,Nat.pow_succ]
    have h := ih t
    have g := ih (t+1)
    omega

theorem balanced (k t : Nat) :
    (stencil (k+1) t).1.length = (stencil (k+1) t).2.length := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have a := ih (t+1)
    have b := ih t
    rw [stencil]
    simp only [List.length_append]
    omega

theorem range (k t p : Nat) (h : p ∈ (stencil k t).1 ∨ p ∈ (stencil k t).2) :
    t ≤ p ∧ p ≤ t+k := by
  induction k generalizing t with
  | zero => simp [stencil] at h; omega
  | succ k ih =>
    simp only [stencil,List.mem_append] at h
    rcases h with (h|h)|(h|h)
    · have := ih (t+1) (.inl h); omega
    · have := ih t (.inr h); omega
    · have := ih (t+1) (.inr h); omega
    · have := ih t (.inl h); omega

def test (f : Nat → Int) (k t : Nat) :=
  (((stencil k t).1).map f).sum - (((stencil k t).2).map f).sum

theorem test_step (f : Nat → Int) (k t : Nat) :
    test f (k+1) t = test f k (t+1) - test f k t := by
  unfold test
  rw [stencil]
  simp only [List.map_append,List.sum_append]
  omega

theorem shift (f : Nat → Int) (k t : Nat) :
    test f (k+1) t = test (fun n => f (n+1) - f n) k t := by
  induction k generalizing t with
  | zero => simp [test,stencil]
  | succ k ih =>
    rw [test_step,ih,ih,test_step (fun n => f (n+1) - f n)]

theorem multiply (f : Nat → Int) (c : Int) (k t : Nat) :
    test (fun n => c * f n) k t = c * test f k t := by
  rw [test,test,scale _ f c,scale _ f c,Int.mul_sub]

theorem constant (k t : Nat) (c : Int) : test (fun _ => c) (k+1) t = 0 := by
  induction k generalizing t with
  | zero => simp [test,stencil]
  | succ k ih => rw [test_step,ih,ih]; omega

theorem diagonal (k t e : Nat) (h : e ≤ k) :
    test (fun n : Nat => fall n e) k t = if e=k then fac k else 0 := by
  induction k generalizing e with
  | zero =>
    have : e=0 := by omega
    subst e; simp [test,stencil,fall,fac]
  | succ k ih =>
    cases e with
    | zero =>
      simp only [fall]
      rw [constant,if_neg (by omega)]
    | succ e =>
      rw [shift]
      have hd : (fun n : Nat => fall (n+1 : Nat) (e+1) - fall n (e+1)) =
          (fun n : Nat => ((e:Int)+1)*fall n e) := by
        funext n; rw [Int.natCast_succ,delta]
      rw [hd,multiply (fun n : Nat => fall n e),ih e (by omega)]
      by_cases he : e=k
      · subst e; simp [fac]
      · simp [he]

theorem weighted (a b : List Nat) (e : Nat) :
    falling (difference a b) e =
      (a.map (fun n : Nat => fall n e)).sum - (b.map (fun n : Nat => fall n e)).sum := by
  have h : ((b.map fun n : Nat => -fall n e)).sum = -(b.map fun n : Nat => fall n e).sum := by
    induction b with
    | nil => simp
    | cons x t ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  simp only [falling,difference,points,opposite,List.map_append,List.map_map,Function.comp_def,
    List.sum_append,Int.one_mul,Int.neg_mul]
  rw [h]; rfl

theorem stencil_moment (k t e : Nat) (h : e ≤ k) :
    transfer (stencil k t).1 (stencil k t).2 e =
      if e=k then fac k else 0 := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    let s := difference (stencil k t).1 (stencil k t).2
    have lo : ∀ i, i<e → moment s i = 0 := by
      intro i hi
      rw [show s = difference _ _ from rfl,difference_moment,ih i hi (by omega),if_neg (by omega)]
    have hw : falling s e = test (fun n : Nat => fall n e) k t := weighted ..
    rw [← difference_moment,← triangular s e lo,hw]
    exact diagonal k t e h

/-- The stencil gives the least possible nonzero change, while using only
    k+1 different multiplicities. The two graphs have equal order. -/
theorem raw_sharp (k t : Nat) (hk : 0 < k) (ht : 0 < t) :
    ∃ G H : Net, Admissible (1+2^k*(6*(t+k)+12)) G H ∧
      (∀ d e, e ≤ k → G.atDistance d e - H.atDistance d e =
          if (d=t+k+5 ∧ e=k) then fac k else 0) ∧
      (∀ d z : Nat, G.cell d z ≠ H.cell d z → d=t+k+5 ∧ t≤z ∧ z≤t+k) := by
  have eq : (stencil k t).1.length = (stencil k t).2.length := by
    cases k with
    | zero => omega
    | succ n => exact balanced n t
  have ha : allowed (t+k) (stencil k t).1 := by
    intro z hz
    have := range k t z (.inl hz); omega
  have hb : allowed (t+k) (stencil k t).2 := by
    intro z hz
    have := range k t z (.inr hz); omega
  obtain ⟨G,H,ad,vals,cells⟩ := realization _ _ ha hb eq
  rw [width] at ad
  refine ⟨G,H,ad,?_,?_⟩
  · intro d e he
    rw [vals,stencil_moment k t e he]
    (repeat' split) <;> omega
  · intro d z ne
    have cv := cells d z
    have hd : d=t+k+5 := by
      apply Classical.byContradiction
      intro hn
      rw [if_neg hn] at cv
      omega
    refine ⟨hd,range k t z ?_⟩
    by_cases a : z ∈ (stencil k t).1
    · exact .inl a
    by_cases b : z ∈ (stencil k t).2
    · exact .inr b
    rw [if_pos hd,List.count_eq_zero.mpr a,List.count_eq_zero.mpr b] at cv
    omega

end Geodesics.FiniteDiff
