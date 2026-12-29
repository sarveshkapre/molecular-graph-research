import Signed

/-!
A lower certificate complementary to a nonnegative root cover. The two
lists of admissible signs may overlap. Only the signs of actual changes matter.
-/
namespace Geodesics.Recovery
open Pyrene Net Synthesis
set_option autoImplicit false

theorem alternating_weights (n x : Nat) (xs : List Nat) (P N : Nat → Prop)
    (len : xs.length=n) (ord : (x::xs).Pairwise (· > ·)) (col : pattern (x::xs) P N) :
    ∃ a b : List Nat, x ∈ a ∧
      (∀ q ∈ a, q ∈ x::xs ∧ P q) ∧ (∀ q ∈ b, q ∈ xs ∧ N q) ∧
      (∀ e, e<n → transfer a b e = 0) ∧ 0 < transfer a b n := by
  induction n generalizing x xs P N with
  | zero =>
    have : xs=[] := by simpa using len
    subst xs
    rw [pattern] at col
    refine ⟨[x],[],by simp,?_,by simp,by omega,?_⟩
    · simp [col.1]
    simp [transfer,points,moment]
  | succ n ih =>
    cases xs with
    | nil => simp at len
    | cons y ys =>
      let l := y::ys
      have short : ys.length=n := by simpa using len
      obtain ⟨big,dsc⟩ := List.pairwise_cons.mp ord
      obtain ⟨px,tail⟩ := (show P x ∧ pattern (y::ys) N P from col)
      have pre : (x::l.dropLast).Pairwise (· > ·) :=
        List.pairwise_cons.mpr ⟨fun z hz => big z ((List.dropLast_sublist l).subset hz),
            List.Pairwise.sublist (List.dropLast_sublist l) dsc⟩
      obtain ⟨a,b,head,ca,cb,la,ha⟩ := ih x l.dropLast P N
          (by rw [List.length_dropLast];show (y::ys).length - 1 = n;omega)
          pre ⟨px,initial _ N P tail⟩
      obtain ⟨c,d,_,cc,cd,lc,hc⟩ := ih y ys N P short dsc tail
      let i := (transfer c d n).toNat
      let j := (transfer a b n).toNat
      let A := times a i ++ times d j
      let B := times b i ++ times c j
      have incl : l.dropLast ⊆ y::ys := (List.dropLast_sublist l).subset
      have top : x ∈ A := List.mem_append_left _ ((times_mem _ _ _).mpr ⟨head,by unfold i;omega⟩)
      have ha' (q : Nat) (hq : q ∈ A) : q ∈ x::y::ys ∧ P q := by
        rcases List.mem_append.mp hq with h|h
        · obtain ⟨u,v⟩ := ca q ((times_mem _ _ _).mp h).1
          refine ⟨?_,v⟩
          rcases List.mem_cons.mp u with rfl|w
          · simp
          · exact List.mem_cons_of_mem _ (incl w)
        · obtain ⟨u,v⟩ := cd q ((times_mem _ _ _).mp h).1
          exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ u),v⟩
      have hb' (q : Nat) (hq : q ∈ B) : q ∈ y::ys ∧ N q := by
        rcases List.mem_append.mp hq with h|h
        · obtain ⟨u,v⟩ := cb q ((times_mem _ _ _).mp h).1
          exact ⟨incl u,v⟩
        exact cc q ((times_mem _ _ _).mp h).1
      have low (e : Nat) (he : e<n+1) : transfer A B e = 0 := by
        have flip : transfer d c e = - transfer c d e := by unfold transfer;omega
        unfold A B
        rw [Lattice.join_transfer,times_mul,times_mul,flip]
        by_cases eq : e=n
        · subst e
          unfold i j
          rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
             Int.mul_neg,Int.mul_comm];omega
        rw [la e (by omega),lc e (by omega)]
        simp
      refine ⟨A,B,top,ha',hb',low,?_⟩
      rw [← len]
      exact top_pos x (y::ys) A B big top (fun q h => (ha' q h).1)
        (fun q h => (hb' q h).1) (fun e h => low e (by omega))

theorem mass (ls : List Nat) : moment (points ls) 0 = ls.length := by
  induction ls with
  | nil => rfl
  | cons t ls ih =>
    change moment (((t:Int),1)::points ls) 0 = _
    rw [moment_cons,ih]
    simp;omega

def losses (G H : Net) (d : Nat) (N : Nat → Prop) : Prop :=
  ∀ q : Nat, G.cell d q < H.cell d q → N q

/-- Any descending chain marked +,-,+,... with admissible positive and negative
    positions produces an actual graph pair satisfying both sign restrictions.
    The new leading difference has a fixed positive orientation. -/
theorem alternating_pair (M k x : Nat) (xs : List Nat) (P N : Nat → Prop)
    (hk : 0 < k) (len : xs.length=k) (ord : (x::xs).Pairwise (· > ·))
    (ok : allowed M (x::xs)) (col : pattern (x::xs) P N) :
    ∃ G H : Net, (∃ m, Admissible m G H) ∧ ¬G.Iso H ∧
      (∀ d, losses G H d N ∧ losses H G d P) ∧
      (∀ d : Nat, d ≠ M+5 → ∀ q : Nat, G.cell d q = H.cell d q) ∧
      (∀ d e, e < k → G.atDistance d e = H.atDistance d e) ∧
      H.atDistance (M+5) k < G.atDistance (M+5) k := by
  obtain ⟨a,b,_,ca,cb,lo,hi⟩ := alternating_weights k x xs P N len ord col
  have eq := lo 0 hk
  rw [transfer,mass,mass] at eq
  have ha : allowed M a := fun q h => ok q (ca q h).1
  have hb : allowed M b := fun q h => ok q (List.mem_cons_of_mem _ (cb q h).1)
  obtain ⟨G,H,ad,tm,tc⟩ := realization a b ha hb (by omega)
  have big : H.atDistance (M+5) k < G.atDistance (M+5) k := by
    have h := tm (M+5) k
    rw [if_pos rfl] at h
    omega
  refine ⟨G,H,⟨_,ad⟩,fun iso => ?_,?_,?_,?_,big⟩
  · have := invariant_at_distance iso ad.2.2.2.2.1 k (M+5)
    omega
  · intro d
    constructor
    · intro q h
      have u := tc d q
      apply (cb q ?_).2
      apply List.count_pos_iff.mp
      split at u <;> omega
    · intro q h
      have u := tc d q
      apply (ca q ?_).2
      apply List.count_pos_iff.mp
      split at u <;> omega
  · intro d hn q
    have t := tc d q
    rw [if_neg hn] at t
    omega
  · intro d e he
    have h := tm d e
    rw [lo e he,ite_self] at h
    omega

/-- k is sufficient exactly when no signed discrepancy of this kind
    can hide from moments 0,...,k at one distance. -/
def sufficient (N : Nat → Prop) (k : Nat) :=
  ∀ (G H : Net) (d : Nat), losses G H d N →
  (∀ i, i ≤ k → G.atDistance d i = H.atDistance d i) →
  ∀ q : Nat, G.cell d q = H.cell d q

theorem upper (boundary : Bool) (pairs : List Int) (N : Nat → Prop)
    (cv : ∀ q : Nat, N q → (q:Int) ∈ roots boundary pairs) :
    sufficient N (2*pairs.length+boundary.toNat) := by
  intro G H d neg low q
  refine rigidity G H d _ (safe boundary pairs) ?_ ?_ q
  · intro p hp
    have h : 1 ≤ p := by
      by_cases h : 1 ≤ p
      · exact h
      rw [missing G d p (by omega),missing H d p (by omega)] at hp
      omega
    have r := cv p.toNat (neg _ (by rw [Int.toNat_of_nonneg (by omega)]; exact hp))
    rwa [Int.toNat_of_nonneg (by omega)] at r
  · rw [size];exact low

theorem optimal_order {N : Nat → Prop} (M k x : Nat) (xs : List Nat)
    (hk : 0 < k) (len : xs.length=k) (ord : (x::xs).Pairwise (· > ·))
    (ok : allowed M (x::xs)) (col : pattern (x::xs) (fun _ => True) N) :
    ∀ i, i<k → ¬ sufficient N i := by
  obtain ⟨G,H,_,_,sg,_,lo,hi⟩ := alternating_pair M k x xs _ _ hk len ord ok col
  intro i h hs
  have eq := hs G H (M+5) (sg _).1 (fun e he => lo _ e (by omega))
  have := support_minimum G H k (M+5) (lo _) (by omega) [] (fun q hn =>
      False.elim (hn (eq q)))
  simp at this
end Geodesics.Recovery
