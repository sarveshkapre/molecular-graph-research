import Divide

/-!
The least sufficient moment order under a one-sided support constraint.
The greedy rule pairs the largest remaining allowed loss with its predecessor.
At the boundary 1 a single linear factor suffices.
-/
namespace Geodesics.Recovery
open Net Synthesis
set_option autoImplicit false

def order (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | 1 => if s 1 then 1 else 0
  | m+2 => if s (m+2) then order s m + 2 else order s (m+1)

def marked (s : Nat → Bool) (m q : Nat) : Prop := 1 ≤ q ∧ q ≤ m ∧ s q = true

def covered (s : Nat → Bool) (m k : Nat) : Prop :=
  ∃ b ps, k = 2*List.length ps+Bool.toNat b ∧
    ∀ q, marked s m q → (q:Int) ∈ roots b ps

def packed (s : Nat → Bool) (m k : Nat) : Prop :=
  ∃ xs : List Nat, xs.length=k ∧ xs.Pairwise (· > ·) ∧ allowed m xs ∧
      pattern xs (marked s m) (fun _ => True)

theorem mono (l : List Nat) (P N U V : Nat → Prop)
    (p : ∀ q, P q → U q) (n : ∀ q, N q → V q) (h : pattern l P N) : pattern l U V := by
  induction l generalizing P N U V with
  | nil => trivial
  | cons a xs ih =>
    rw [pattern] at h ⊢
    exact ⟨p _ h.1,ih N P V U n p h.2⟩

theorem skip (s : Nat → Bool) (m k : Nat) (h : s (m+1) = false)
    (prev : covered s m k ∧ packed s m k) : covered s (m+1) k ∧ packed s (m+1) k := by
  obtain ⟨⟨b,p,r,c⟩,⟨xs,e,w,a,g⟩⟩ := prev
  refine ⟨⟨b,p,r,?_⟩,⟨xs,e,w,Lattice.lift_allowed a,?_⟩⟩
  · rintro q ⟨l,u,t⟩
    have ne : q ≠ m+1 := fun he => by rw [he,h] at t;contradiction
    exact c q ⟨l,by omega,t⟩
  · exact mono _ _ _ _ _ (fun _ v => ⟨v.1,by have := v.2.1; omega,v.2.2⟩)
        (fun _ _ => trivial) g

theorem usePair (s : Nat → Bool) (m k : Nat) (h : s (m+2) = true)
    (prev : covered s m k ∧ packed s m k) : covered s (m+2) (k+2) ∧ packed s (m+2) (k+2) := by
  obtain ⟨⟨b,p,r,c⟩,⟨xs,e,w,a,g⟩⟩ := prev
  refine ⟨⟨b,((m:Int)+1)::p,by simp only [List.length_cons];omega,?_⟩,
      ⟨(m+2)::(m+1)::xs,by simp [e],?_,?_,?_⟩⟩
  · rintro q ⟨l,u,t⟩
    by_cases hq : q≤m
    · have hp := c q ⟨l,hq,t⟩
      cases b <;> simp [roots,pairRoots] at hp ⊢ <;> grind
    have he : (q:Int)=(m:Int)+1 ∨ (q:Int)=(m:Int)+1+1 := by omega
    cases b <;> simp [roots,pairRoots] <;> grind
  · simp only [List.pairwise_cons,List.mem_cons]
    refine ⟨?_,?_,w⟩
    · rintro q (rfl|v)
      · omega
      have := a q v;omega
    · intro q v;have := a q v;omega
  · intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with hq|hq|hq
    · omega
    · omega
    have := a q hq;omega
  · rw [pattern,pattern]
    exact ⟨⟨by omega,by omega,h⟩,trivial,mono _ _ _ _ _
      (fun _ v => ⟨v.1,by have := v.2.1; omega,v.2.2⟩) (fun _ _ => trivial) g⟩

theorem cover_pack (s : Nat → Bool) (m : Nat) :
    covered s m (order s m) ∧ packed s m (order s m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      refine ⟨⟨false,[],rfl,?_⟩,⟨[],rfl,by simp,by simp [allowed],True.intro⟩⟩
      rintro q ⟨h,h',_⟩;omega
    | succ m =>
      cases m with
      | zero =>
        cases h : s 1 with
        | false =>
          rw [order,h]
          exact skip s 0 _ h (ih _ (by omega))
        | true =>
          rw [order,h]
          refine ⟨⟨true,[],rfl,?_⟩,⟨[1],rfl,by simp,by simp [allowed],?_⟩⟩
          · rintro q ⟨a,b,_⟩
            have : q=1 := by omega
            simp [this,roots]
          · exact ⟨⟨by decide,by decide,h⟩,True.intro⟩
      | succ n =>
        rw [order]
        cases h : s (n+2) with
        | false => exact skip s (n+1) _ h (ih _ (by omega))
        | true => exact usePair s n _ h (ih _ (by omega))

/-- For a fixed finite set of possible lost multiplicities this computes the
    exact minimax order, even though the gains and the masses are unbounded. -/
theorem threshold (s : Nat → Bool) (m k : Nat) :
    sufficient (marked s m) k ↔ order s m ≤ k := by
  obtain ⟨⟨b,ps,sz,cv⟩,⟨xs,len,ord,ok,col⟩⟩ := cover_pack s m
  constructor
  · intro hs
    apply Classical.byContradiction
    intro h
    have descent : ((m+1)::xs).Pairwise (· > ·) :=
      List.pairwise_cons.mpr ⟨fun q hq => by have := ok q hq;omega,ord⟩
    have val : allowed (m+1) ((m+1)::xs) := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl|u
      · omega
      exact Lattice.lift_allowed ok _ u
    exact optimal_order (N:=marked s m) (m+1) (order s m) (m+1) xs
      (by omega) len descent val ⟨trivial,col⟩ k (by omega) hs
  · intro h G H d losses eq
    exact upper b ps (marked s m) cv G H d losses
      (fun i hi => eq i (by omega))

/-- Failure one degree earlier can always be exposed by two equally sized,
    connected bipartite graphs of maximum degree three at just d=m+6. -/
theorem threshold_witness (s : Nat → Bool) (m : Nat) (h : 0 < order s m) :
    ∃ G H : Net, (∃ n, Admissible n G H) ∧ ¬G.Iso H ∧
      (∀ d, losses G H d (marked s m)) ∧
      (∀ d : Nat, d ≠ m+6 → ∀ q : Nat, G.cell d q = H.cell d q) ∧
      (∀ d e, e < order s m → G.atDistance d e = H.atDistance d e) ∧
      H.atDistance (m+6) (order s m) < G.atDistance (m+6) (order s m) := by
  obtain ⟨xs,len,ord,ok,col⟩ := (cover_pack s m).2
  have descent : ((m+1)::xs).Pairwise (· > ·) :=
    List.pairwise_cons.mpr ⟨fun q hq => by have := ok q hq;omega,ord⟩
  have val : allowed (m+1) ((m+1)::xs) := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl|u
    · omega
    exact Lattice.lift_allowed ok _ u
  obtain ⟨G,H,ad,ne,sg,same,lo,hi⟩ := alternating_pair (m+1) (order s m) (m+1) xs
    (fun _ => True) (marked s m) h len descent val ⟨trivial,col⟩
  exact ⟨G,H,ad,ne,fun d => (sg d).1,same,lo,hi⟩

example : order (fun q => [1,2,4].contains q) 4 = 4 := by decide
example : order (fun q => [1,2,3].contains q) 3 = 3 := by decide
example : order (fun q => [1,4,8].contains q) 8 = 5 := by decide
example : order (fun q => [2,4,8].contains q) 8 = 6 := by decide

end Geodesics.Recovery
