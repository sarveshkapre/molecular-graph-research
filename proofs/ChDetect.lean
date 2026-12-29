import ChTail
namespace Geodesics.Peak
open Pyrene Synthesis Tarry
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem equal {C n : Nat} (p : 0<C) (z : 2*C≤n^2)
    (l r : List Nat) (bl : allowed C l) (br : allowed C r) (ol : ordered l) (ord : ordered r)
    (same : ∀ f, Deg (4*n) f → (l.map f).sum=(r.map f).sum) : l=r := by
  have s : 2*(C:Int)≤(n:Int)^2 := by
    rw [←Int.natCast_pow];omega
  have pos' : 0<(C:Int):=by omega
  have edge (a : Nat) (l r : List Nat) (b : allowed C (a::l)) (w : ordered r)
      (sm : ∀ x∈r,x<a) (e : ∀ f, Deg (4*n) f → ((a::l).map f).sum=(r.map f).sum) : False := by
    have u:=b a (by simp)
    have v:=distinguish C a n l r pos' (by omega) s w sm
    exact (Int.ne_of_lt v) (e _ (low C a n)).symm
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b rs =>
      exact False.elim (edge b rs [] br (by simp [ordered]) (by simp) (fun f d => (same f d).symm))
  | cons a ls ih =>
    cases r with
    | nil => exact False.elim (edge a ls [] bl (by simp [ordered]) (by simp) same)
    | cons b rs =>
      obtain ⟨u,v⟩:=List.pairwise_cons.mp ol
      obtain ⟨w,y⟩:=List.pairwise_cons.mp ord
      by_cases f : b<a
      · apply False.elim
        refine edge a ls (b::rs) bl ord ?_ same
        intro x hx;rcases List.mem_cons.mp hx with q|q
        · omega
        · exact Nat.lt_trans (w x q) f
      by_cases h : a<b
      · apply False.elim
        refine edge b rs (a::ls) br ol ?_ (fun f d => (same f d).symm)
        intro x hx;rcases List.mem_cons.mp hx with q|q
        · omega
        · exact Nat.lt_trans (u x q) h
      have r : a=b:=by omega
      subst b
      apply congrArg (List.cons a)
      refine ih rs (fun x m => bl x (List.mem_cons_of_mem _ m))
        (fun x m => br x (List.mem_cons_of_mem _ m)) v y ?_
      intro f d
      have m:=same f d
      simp only [List.map_cons,List.sum_cons] at m
      omega

/-- Integer subsets of 1,...,C are recovered from the first 4*n+1 moments
when n^2≥2*C. A non-sharp scalar version of a classical order-of-vanishing bound. -/
theorem distinguish_subsets {C n : Nat} (p : 0<C) (z : 2*C≤n^2)
    (l r : List Nat) (bl : allowed C l) (br : allowed C r) (ol : ordered l) (ord : ordered r)
    (same : ∀ i, i≤4*n → transfer l r i=0) : l=r :=
  equal p z l r bl br ol ord (fun _ f => applies f l r same)

theorem cutoff (h n : Nat) (p : 0<h) (z : 2*horizon h≤n^2) :
    ∃ l r : List Nat, l.length≤horizon h ∧ r.length≤horizon h ∧
      allowed (horizon h) l ∧ allowed (horizon h) r ∧
      ∃ j : Nat, h≤j ∧ j≤4*n ∧ transfer l r j≠0 ∧
        ∀ i, i<j → transfer l r i=0 := by
  obtain ⟨l,a,r,b,d,e⟩:=collision h p
  obtain ⟨u,f,g⟩:=bounded _ _ a
  obtain ⟨v,w,t⟩:=bounded _ _ b
  have notzero : ∃ i, i≤4*n ∧ transfer l r i≠0 := by
    apply Classical.byContradiction
    intro none
    have pos : 0<horizon h := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.mul_pos p p)
    exact d (distinguish_subsets pos z l r f w g t
      (fun i q => Classical.byContradiction (fun ne => none ⟨i,q,ne⟩)))
  obtain ⟨j,⟨ub,y⟩,zz⟩:=least (fun i => i≤4*n ∧ transfer l r i≠0) notzero
  have low (i : Nat) (q : i<j) : transfer l r i=0:=
    Classical.byContradiction fun ne => zz i q ⟨by omega,ne⟩
  exact ⟨l,r,u,v,f,w,j,by exact Nat.le_of_not_gt (fun t => y (e j t)),ub,y,low⟩
end Geodesics.Peak
