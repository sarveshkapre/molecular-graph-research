import ShellFull
/-! Integral interpolation on any finite alphabet without a field library. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

open Pyrene
def weight (r : Int) (s : Bins) : Bins := s.map fun t => (t.1,r*t.2)
theorem weight_coeff (r : Int) (s : Bins) (x : Int) : coeff (weight r s) x=r*coeff s x := by
  induction s with
  | nil => simp [weight,coeff]
  | cons p l ih =>
    change coeff ((p.1,r*p.2)::weight r l) x=_
    rw [coeff_cons,coeff_cons,ih,Int.mul_add]
    split <;> simp
theorem weight_moment (r : Int) (s : Bins) (e : Nat) : moment (weight r s) e=r*moment s e := by
  induction s with
  | nil => simp [weight,moment]
  | cons p l ih =>
    change moment ((p.1,r*p.2)::weight r l) e=_
    rw [moment_cons,moment_cons,ih,Int.mul_add,Int.mul_assoc]

theorem lastMoment (s : Bins) (a : Int) (xs : List Int)
    (cover : ∀ x, coeff s x≠0 → x∈a::xs)
    (he : coeff s a≠0) (lo : ∀ i, i<xs.length → moment s i=0) : moment s xs.length≠0 := by
  intro p
  apply he
  apply Pyrene.recover
  intro j
  rw [←compress_exact s (a::xs) cover j]
  apply vanish
  intro i b
  rw [compress_len,List.length_cons] at b
  rw [compress_exact s (a::xs) cover]
  by_cases h : i=xs.length
  · rwa [h]
  · exact lo _ (by omega)

/-- An integral dependence with the last possible nonzero leading power.
Cancel one more moment by combining two dependences sharing all but one node. -/
theorem dependence (a : Int) (xs : List Int) (z : (a::xs).Nodup) :
    ∃ s : Bins, (∀ x, coeff s x≠0 → x∈a::xs) ∧ coeff s a≠0 ∧
    (∀ i, i<xs.length → moment s i=0) ∧ moment s xs.length≠0 := by
  induction xs generalizing a with
  | nil =>
    refine ⟨[(a,1)],?_,?_,?_,?_⟩
    · intro x h;by_cases e : a=x
      · simp [e]
      · simp [coeff,e] at h
    · simp [coeff]
    · intro i h;simp at h
    · simp [moment]
  | cons b l ih =>
    obtain ⟨u,v⟩:=List.nodup_cons.mp z
    have r : (a::l).Nodup := List.nodup_cons.mpr
      ⟨fun t => u (List.mem_cons.mpr (.inr t)),(List.nodup_cons.mp v).2⟩
    obtain ⟨x,i,j,k,p⟩:=ih a r
    obtain ⟨y,o,_,m,q⟩:=ih b v
    let s:=weight (moment y l.length) x ++ opposite (weight (moment x l.length) y)
    have cov (t : Int) (g : coeff s t≠0) : t∈a::b::l := by
      by_cases c : coeff x t=0
      · have d : coeff y t≠0 := by
          intro h
          unfold s at g
          rw [coeff_add,minus_coeff,weight_coeff,weight_coeff,c,h] at g
          simp at g
        exact List.mem_cons.mpr (.inr (o t d))
      · have :=i t c
        simp only [List.mem_cons] at this ⊢;grind
    have non : coeff s a≠0 := by
      have w : coeff y a=0 := Classical.byContradiction (fun d => u (o _ d))
      unfold s
      rw [coeff_add,minus_coeff,weight_coeff,weight_coeff,w,Int.mul_zero,Int.neg_zero,Int.add_zero]
      exact fun e => (Int.mul_eq_zero.mp e).elim q j
    have low (e : Nat) (h : e<(b::l).length) : moment s e=0 := by
      unfold s
      rw [mom_add,minus_moment,weight_moment,weight_moment]
      rw [List.length_cons] at h
      by_cases g : e=l.length
      · subst e;rw [Int.mul_comm];omega
      · rw [k e (by omega),m e (by omega)];simp
    exact ⟨s,cov,non,low,lastMoment s a (b::l) cov non low⟩

theorem unique (xs : List Nat) : xs.eraseDups.Nodup := by
  suffices v : ∀ (n : Nat) (l : List Nat), l.length≤n → l.eraseDups.Nodup from v _ xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l h
    have a : l=[]:=by simpa using h
    simp [a]
  | succ k ih =>
    intro l h
    cases l with
    | nil => simp
    | cons x xs =>
      rw [List.eraseDups_cons,List.nodup_cons]
      refine ⟨?_,ih _ (Nat.le_trans (List.length_filter_le ..) (by simpa using h))⟩
      simp [List.mem_eraseDups]

theorem binKeys (d : Nat) : ((bins d).map (fun n : Nat => (n:Int))).Nodup := by
  have a : (bins d).Nodup := by
    cases d with
    | zero => simp [bins]
    | succ d => exact unique _
  exact List.Pairwise.map (fun n : Nat => (n:Int)) (fun _ _ v r => v (Int.ofNat_inj.mp r)) a

#print axioms dependence
#print axioms binKeys

end
end Geodesics.Hex.Paths
