import Closed9

/- The histogram of all pairs includes no self-pairs. A graph here may have
   zero vertices by convention. Only positive orders can form genuine exceptions. -/
namespace Geodesics.Census
open Pyrene Net
set_option autoImplicit false

theorem equal_at (G H : Net) (u : same G H) (d e : Nat) :
    G.atDistance d e=H.atDistance d e := by
  let a:=atLength G.histogram d
  let b:=atLength H.histogram d
  have z (q : Int) : coeff (a ++ opposite b) q=0 := by
    rw [coeff_add,minus_coeff]
    change G.cell d q + -H.cell d q=0
    rw [u d q];omega
  have r:=zero_if_empty _ z e
  rw [mom_add,minus_moment] at r
  change moment a e=moment b e
  omega

theorem count_equal (G H : Net) (h : low G H) : G.histogram.length=H.histogram.length := by
  let l := lengths G.histogram 0
  let r := lengths H.histogram 0
  have z : ∀ q, coeff (l ++ opposite r) q=0 := by
    intro q
    rw [coeff_add,minus_coeff]
    by_cases b : ∃ d : Nat, q=2^d
    · obtain ⟨d,rfl⟩ := b
      simp only [l,r,lengths_coeff]
      change G.atDistance d 0 + -H.atDistance d 0=0
      rw [h d 0 (by decide)];omega
    have outside (s : Arm) : q ∉ (lengths s 0).map Prod.fst := by
      intro hq
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
      exact b ⟨_,rfl⟩
    rw [coeff_out l q (outside _),coeff_out r q (outside _)];rfl
  have a := zero_if_empty _ z 0
  rw [mom_add,minus_moment] at a
  have len (s : Arm) : moment (lengths s 0) 0=s.length := by
    induction s with
    | nil => rfl
    | cons p t ih =>
      change moment (((2:Int)^p.1,(p.2:Int)^0)::lengths t 0) 0 = _
      rw [moment_cons,ih];simp;omega
  simp only [l,r,len] at a
  omega

def triangle : Nat → Nat
  | 0 => 0
  | j+1 => j + triangle j

theorem tri (G : Net) (s : List G.V) : (G.pairs s).length=triangle s.length := by
  induction s with
  | nil => rfl
  | cons a l ih => rw [pairs,List.length_append,List.length_map,ih,List.length_cons,triangle]

theorem monotone (u v : Nat) (a : 0<u) (b : u<v) : triangle u < triangle v := by
  induction v with
  | zero => omega
  | succ v ih =>
    rw [triangle]
    by_cases t : u=v
    · subst v;omega
    · have := ih (by omega);omega

theorem same_size (G H : Net) (h : low G H) (s : ¬same G H) :
    G.vertices.length=H.vertices.length ∧ 0<G.vertices.length := by
  have t := count_equal _ _ h
  have n : G.histogram.length ≠ 0 := by
    intro e;apply s
    have hg:=List.eq_nil_of_length_eq_zero e
    have hh:=List.eq_nil_of_length_eq_zero (t.symm.trans e)
    intro d q;rw [cell,cell,hg,hh]
  have m : H.histogram.length≠0 := by omega
  unfold histogram at n t m
  rw [tri,tri] at t
  rw [tri] at n m
  have hp : 0<G.vertices.length := Nat.pos_of_ne_zero (fun a => n (by rw [a];rfl))
  have hq : 0<H.vertices.length := Nat.pos_of_ne_zero (fun a => m (by rw [a];rfl))
  refine ⟨?_,hp⟩
  rcases Nat.lt_trichotomy G.vertices.length H.vertices.length with a|a|a
  · have := monotone _ _ hp a;omega
  · exact a
  · have := monotone _ _ hq a;omega

theorem classification (G H : Net) (a : G.Subcubic) (b : H.Subcubic)
    (h : low G H) (small : G.vertices.length ≤ 9) : same G H ∨ exception G H := by
  by_cases u : same G H
  · exact .inl u
  obtain ⟨eq,pos⟩ := same_size G H h u
  have choose (n : Nat) (gt : 0<n) (le : n≤9) : checked n := by
    have w : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact checked1
    · exact checked2
    · exact checked3
    · exact checked4
    · exact checked5
    · exact checked6
    · exact checked7
    · exact checked8
    · exact checked9
  exact choose _ pos small G H a b rfl eq.symm h

theorem exceptional_gap (G H : Net) (u : exception G H) (size : G.vertices.length=H.vertices.length) :
    G.atDistance 3 3 - H.atDistance 3 3 = 6 ∨ H.atDistance 3 3 - G.atDistance 3 3 = 6 := by
  have gap := (Cages.separation 3).2.2.2.trans (if_pos rfl)
  obtain ⟨n,⟨i,j⟩|⟨i,j⟩⟩ := u
  · left
    rw [← invariant_at_distance i n.symm,← invariant_at_distance j (n.symm.trans size)]
    exact gap
  · right
    rw [← invariant_at_distance i n.symm,← invariant_at_distance j (n.symm.trans size)]
    exact gap

/-- Smallest possible order and uniqueness, with no assumption that the inputs
    are enumerated representatives, and no order-equality assumption. -/
theorem minimum_and_unique (G H : Net)
    (a : G.Subcubic) (b : H.Subcubic)
    (h : ∀ d e, e<3 → G.atDistance d e=H.atDistance d e)
    (z : ∃ d q, G.cell d q ≠ H.cell d q) :
    G.vertices.length=H.vertices.length ∧ 9≤G.vertices.length ∧
    (G.vertices.length=9 →
      ((Cages.A.Iso G ∧ Cages.B.Iso H) ∨ (Cages.B.Iso G ∧ Cages.A.Iso H))) := by
  have u : ¬same G H := by obtain ⟨d,q,ne⟩:=z;exact fun t => ne (t d q)
  have eq:=(same_size _ _ h u).1
  by_cases small : G.vertices.length ≤ 9
  · have t := (classification G H a b h small).resolve_left u
    exact ⟨eq,Nat.le_of_eq t.1.symm,fun _ => t.2⟩
  exact ⟨eq,by omega,fun _ => by omega⟩

/-- Through nine vertices, just one extra number beyond orders 0,1,2
    suffices to recover the entire joint table. -/
theorem one_extra (G H : Net) (a : G.Subcubic) (b : H.Subcubic)
    (h : ∀ d e, e<3 → G.atDistance d e=H.atDistance d e)
    (small : G.vertices.length ≤ 9) (extra : G.atDistance 3 3 = H.atDistance 3 3) :
    ∀ d q, G.cell d q=H.cell d q := by
  by_cases u : same G H
  · exact u
  have ex := (classification G H a b h small).resolve_left u
  have gap:=exceptional_gap _ _ ex (same_size _ _ h u).1
  omega

theorem attained : Cages.A.Subcubic ∧ Cages.B.Subcubic ∧
    Cages.A.vertices.length=9 ∧ Cages.B.vertices.length=9 ∧
    (∀ d e, e<3 → Cages.A.atDistance d e=Cages.B.atDistance d e) ∧
    Cages.A.cell 3 1 ≠ Cages.B.cell 3 1 := by
  obtain ⟨a,b,c,d⟩:=Cages.sizes
  refine ⟨a,b,c,d,?_,by decide +kernel⟩
  intro i e he
  obtain ⟨x,y,z,_⟩:=Cages.separation i
  have t : e=0 ∨ e=1 ∨ e=2 := by omega
  rcases t with rfl|rfl|rfl
  · exact x
  · exact y
  · exact z

end Geodesics.Census
