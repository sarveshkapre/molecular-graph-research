import Sharp

/-!
A finite list of desired moment changes can be tested arithmetically.
Falling factorials are used only as a triangular, integer-valued polynomial basis.
The realization step is the graph statement.
-/
namespace Geodesics.Lattice
open Pyrene Synthesis FiniteDiff
set_option autoImplicit false

/-- Apply the power-coordinate functional u to the falling factorial of order j.
    Recursion multiplies the test polynomial by (x-j). -/
def newton (u : Nat → Int) : Nat → Int
  | 0 => u 0
  | j+1 => newton (fun e => u (e+1)-(j:Int)*u e) j

theorem subtract (u v : Nat → Int) (j : Nat) :
    newton (fun e => u e - v e) j = newton u j - newton v j := by
  induction j generalizing u v with
  | zero => rfl
  | succ j ih =>
    rw [newton,newton,newton,← ih]
    apply congrArg (fun f => newton f j)
    funext e
    simp only [Int.mul_sub]
    omega

theorem congruent (u v : Nat → Int) (j : Nat) (h : ∀ i, i ≤ j → u i = v i) :
    newton u j = newton v j := by
  induction j generalizing u v with
  | zero => exact h 0 (by decide)
  | succ j ih =>
    rw [newton,newton]
    apply ih
    intro i hi
    rw [h _ (by omega),h _ (by omega)]

theorem leading (u : Nat → Int) (j : Nat) (h : ∀ i, i < j → u i = 0) :
    newton u j = u j := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    rw [newton,ih _ (by
      intro i hi
      rw [h _ (by omega),h _ (by omega)]
      simp),h j (by omega)]
    simp

theorem measure (b : Bins) (j : Nat) :
    newton (moment b) j = falling b j := by
  induction j generalizing b with
  | zero =>
    rw [newton]
    simp [moment,falling,fall]
  | succ j ih =>
    rw [newton,transform,← ih]
    apply congrArg (fun f => newton f j)
    funext e
    rw [Pyrene.shift]

def compatible (k : Nat) (u : Nat → Int) :=
  u 0 = 0 ∧ ∀ j, j ≤ k → fac j ∣ newton u j

theorem necessity (G H : Net) (d k : Nat) (u : Nat → Int)
    (zero : G.atDistance d 0 = H.atDistance d 0)
    (h : ∀ e, e ≤ k → G.atDistance d e - H.atDistance d e = u e) :
    compatible k u := by
  refine ⟨by rw [← h 0 (by omega),zero]; omega,?_⟩
  intro j hj
  let b := atLength G.histogram d ++ opposite (atLength H.histogram d)
  have h' : ∀ e, e ≤ j → u e = moment b e := by
    intro e he
    rw [← h e (by omega)]
    unfold b
    rw [mom_add,minus_moment]
    rfl
  rw [congruent u _ _ h',measure]
  exact falling_dvd b j

theorem join_allowed {a b : List Nat} {M : Nat} (ha : allowed M a) (hb : allowed M b) :
    allowed M (a++b) := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact ha q h
  · exact hb q h

theorem lift_allowed {a : List Nat} {M : Nat} (ha : allowed M a) : allowed (M+1) a := by
  intro q hq
  obtain ⟨l,h⟩ := ha q hq
  exact ⟨l,by omega⟩

theorem join_transfer (a b c d : List Nat) (e : Nat) :
    transfer (a++c) (b++d) e = transfer a b e + transfer c d e := by
  simp only [transfer,points,List.map_append,mom_add]
  omega

/-- Integer linear combination implemented by two unsigned multisets. -/
theorem natural_multiple {a b : List Nat} {M : Nat} (ha : allowed M a) (hb : allowed M b)
    (he : a.length = b.length) (n : Nat) :
    ∃ c d : List Nat, allowed M c ∧ allowed M d ∧ c.length = d.length ∧
      ∀ e, transfer c d e = (n:Int)*transfer a b e := by
  induction n with
  | zero =>
    refine ⟨[],[],by simp [allowed],by simp [allowed],rfl,?_⟩
    intro e; simp [transfer]
  | succ n ih =>
    obtain ⟨c,d,p,q,h,hh⟩ := ih
    refine ⟨a++c,b++d,join_allowed ha p,join_allowed hb q,?_,?_⟩
    · rw [List.length_append,List.length_append,h,he]
    · intro e
      rw [join_transfer,hh,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

theorem multiple {a b : List Nat} {M : Nat} (ha : allowed M a) (hb : allowed M b)
    (he : a.length=b.length) (z : Int) :
    ∃ c d : List Nat, allowed M c ∧ allowed M d ∧ c.length = d.length ∧
      ∀ e, transfer c d e = z*transfer a b e := by
  by_cases h : 0 ≤ z
  · rw [← Int.toNat_of_nonneg h]
    exact natural_multiple ha hb he _
  · obtain ⟨c,d,p,q,g,s⟩ := natural_multiple ha hb he (-z).toNat
    refine ⟨d,c,q,p,g.symm,?_⟩
    intro e
    have t := s e
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -z),Int.neg_mul] at t
    have eq : transfer d c e = -transfer c d e := by unfold transfer; omega
    rw [eq,t,Int.neg_neg]

theorem correction (j : Nat) (z : Int) :
    ∃ a b : List Nat, allowed (j+2) a ∧ allowed (j+2) b ∧ a.length=b.length ∧
      ∀ e, e ≤ j+1 → transfer a b e = if e=j+1 then z*fac (j+1) else 0 := by
  have ha : allowed (j+2) (stencil (j+1) 1).1 := by
    intro u hu
    have := FiniteDiff.range (j+1) 1 u (.inl hu); omega
  have hb : allowed (j+2) (stencil (j+1) 1).2 := by
    intro u hu
    have := FiniteDiff.range (j+1) 1 u (.inr hu); omega
  obtain ⟨a,b,l,r,s,t⟩ := multiple ha hb (FiniteDiff.balanced j 1) z
  refine ⟨a,b,l,r,s,?_⟩
  intro e he
  rw [t,stencil_moment _ _ e he]
  split <;> simp

theorem synthesize (k : Nat) (u : Nat → Int) (h : compatible k u) :
    ∃ a b : List Nat, allowed (k+1) a ∧ allowed (k+1) b ∧ a.length=b.length ∧
      ∀ e, e ≤ k → transfer a b e = u e := by
  induction k with
  | zero =>
    refine ⟨[],[],by simp [allowed],by simp [allowed],rfl,?_⟩
    intro e he
    have : e=0 := by omega
    rw [this,h.1]; simp [transfer]
  | succ k ih =>
    obtain ⟨a,b,ha,hb,he,ht⟩ := ih ⟨h.1,fun j hj => h.2 j (by omega)⟩
    have hv : fac (k+1) ∣ newton (transfer a b) (k+1) := by
      have eq : transfer a b = moment (difference a b) := funext fun i => (difference_moment a b i).symm
      rw [eq,measure]; exact falling_dvd _ _
    have hr := Int.dvd_sub (h.2 (k+1) (by omega)) hv
    rw [← subtract,leading _ _ (by
      intro i hi; rw [ht i (by omega)]; omega)] at hr
    obtain ⟨z,hz⟩ := hr
    obtain ⟨c,d,p,q,n,step⟩ := correction k z
    refine ⟨a++c,b++d,join_allowed (lift_allowed ha) p,join_allowed (lift_allowed hb) q,?_,?_⟩
    · rw [List.length_append,List.length_append,he,n]
    · intro e hle
      rw [join_transfer,step e hle]
      by_cases top : e=k+1
      · subst e; rw [if_pos rfl,Int.mul_comm z]; omega
      · rw [if_neg top,ht e (by omega),Int.add_zero]

/-- Complete characterization of a prescribed finite moment-difference vector.
    The reverse implication requires just one distance bin and maximum degree
    three. Necessity did not require either restriction. -/
theorem classification (k : Nat) (u : Nat → Int) :
    compatible k u ↔
    ∃ (G H : Net) (bound : Nat), Admissible bound G H ∧
      (∀ d, G.atDistance d 0 = H.atDistance d 0) ∧
      (∀ e, e ≤ k → G.atDistance (k+6) e - H.atDistance (k+6) e = u e) ∧
      (∀ d q : Nat, G.cell d q ≠ H.cell d q → d=k+6 ∧ 1≤q ∧ q≤k+1) := by
  constructor
  · intro h
    obtain ⟨a,b,ha,hb,he,ht⟩ := synthesize k u h
    obtain ⟨G,H,ad,tm,tc⟩ := realization a b ha hb he
    refine ⟨G,H,_,ad,?_,?_,?_⟩
    · intro d
      have z := tm d 0
      rw [ht 0 (by omega),h.1,ite_self] at z
      omega
    · intro e hn
      rw [tm,if_pos rfl,ht _ hn]
    · intro d q hn
      have z := tc d q
      have eq : d=k+6 := by
        by_cases eq : d=k+6
        · exact eq
        · rw [if_neg eq] at z; omega
      by_cases va : q ∈ a
      · have := ha q va; omega
      by_cases vb : q ∈ b
      · have := hb q vb; omega
      rw [if_pos eq,List.count_eq_zero.mpr va,List.count_eq_zero.mpr vb] at z
      omega
  · rintro ⟨G,H,_,_,z,v,_⟩
    exact necessity G H (k+6) k u (z _) v
end Geodesics.Lattice
