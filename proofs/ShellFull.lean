import ShellRidge
/-! The one-distance integer lattice is full for all d ≥ 8. Other shells may change. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

theorem atCell {d q t : Nat} (p : q≤t) : Tail d q (dot d t) := by
  intro i j h
  simp only [dot]
  split <;> omega

theorem Effect.values {p : Test → Int} (a : Effect p) (d : Nat) :
    ∃ G H : Net, Built G ∧ Built H ∧ G.vertices.length=H.vertices.length ∧
    ∀ q : Nat, G.cell d q-H.cell d q=p (dot d q) := by
  obtain ⟨S,T,s,t,l,_,h⟩:=a (d+1)
  refine ⟨_,_,s,t,l,?_⟩
  intro q
  have m : Scoped (d+1) (dot d q) := by
    intro x j
    simp only [dot,if_neg (show ¬(x.1=d ∧ (x.2:Int)=q) by omega)]
  rw [←h _ m,score_dot,score_dot]

theorem Effect.present {p : Test → Int} (a : Effect p) {d q : Nat}
    (f : p (dot d q)≠0) : Occurs d q := by
  obtain ⟨_,_,g,h,_,z⟩:=a.values d
  exact changed g h d q (fun w => f (by rw [←z,w,Int.sub_self]))

theorem assemble (d : Nat) (k : 8≤d) (u : Nat → Int) (n : Nat)
    (allowed : ∀ q, u q≠0 → Occurs d q) (size : ∀ q, n≤q → u q=0) :
    ∃ p, Effect p ∧ ∀ q : Nat, p (dot d q)=u q := by
  induction n generalizing u with
  | zero =>
    exact ⟨_,Effect.zero,fun q => (size q (Nat.zero_le _)).symm⟩
  | succ n ih =>
    by_cases b : u n=0
    · refine ih u allowed ?_
      intro q m
      by_cases j : n=q
      · rwa [←j]
      · exact size _ (by omega)
    obtain ⟨r,h,v⟩:=((spectrum d n).mp (allowed n b)).leading k
    let w (q : Nat) := u q-u n*r (dot d q)
    have m (q : Nat) (l : w q≠0) : Occurs d q := by
      by_cases e : u q=0
      · exact h.present (d:=d) (q:=q) (fun a => l (by simp [w,a,e]))
      · exact allowed q e
    have eq (q : Nat) (l : n≤q) : w q=0 := by
      unfold w
      rw [v _ (atCell l)]
      by_cases e : q=n
      · subst q;simp [dot]
      · have t : (n:Int)≠q := by omega
        rw [size q (by omega)]
        simp [dot,t]
    obtain ⟨p,s,j⟩:=ih w m eq
    refine ⟨_,s.add (h.times (u n)),?_⟩
    intro q
    change p (dot d q)+u n*r (dot d q)=u q
    rw [j];unfold w;omega

/-- At one fixed distance, with no constraints elsewhere, every signed
integer vector on the attainable alphabet is realized at equal order. -/
theorem surjective (d : Nat) (k : 8≤d) (u : Nat → Int) :
    (∀ q, u q≠0 → q ∈ bins d) ↔
    ∃ G H : Net, Built G ∧ Built H ∧ G.vertices.length=H.vertices.length ∧
      ∀ q : Nat, G.cell d q-H.cell d q=u q := by
  constructor
  · intro z
    have a (q : Nat) (l : u q≠0) := (inBins ..).mp (z q l)
    have t (q : Nat) (p : fib ((d+3)/2)+1≤q) : u q=0 := by
      by_cases b : u q=0
      · exact b
      have := ((spectrum ..).mp (a q b)).bound
      omega
    obtain ⟨p,h,e⟩:=assemble d k u _ a t
    obtain ⟨G,H,g,v,w,x⟩:=h.values d
    exact ⟨G,H,g,v,w,fun q => (x q).trans (e q)⟩
  · rintro ⟨G,H,g,h,_,r⟩ q v
    exact (inBins ..).mpr (changed g h d q (fun w => v (by rw [←r,w,Int.sub_self])))

#print axioms surjective

end
end Geodesics.Hex.Paths
