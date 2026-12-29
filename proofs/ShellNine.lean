import ShellSharp
/-! Missing multiplicity six forces a factor seven at distance nine. One more unit of distance removes the extra divisor. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

open Pyrene FiniteDiff

theorem support {G H : Net} (g : Built G) (h : Built H) (d : Nat) (q : Int)
    (p : G.cell d q≠H.cell d q) : q∈keys d := by
  by_cases z : q<0
  · exact False.elim (p ((nonneg_keys G d q z).trans (nonneg_keys H d q z).symm))
  have a : (q.toNat:Int)=q:=Int.toNat_of_nonneg (by omega)
  have t:=changed g h d q.toNat (by rwa [a])
  exact List.mem_map.mpr ⟨_,(inBins ..).mpr t,a⟩

theorem compression (s : Bins) (l : List Int) : (compress s l).map Prod.fst=l := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [compress,List.map_cons,ih]

theorem obstructionOfFall {G H : Net} (g : Built G) (h : Built H) (d k : Nat)
    (z : Int) (t : ∀ q∈keys d, z ∣ fall q k)
    (m : ∀ i, i<k → G.atDistance d i=H.atDistance d i) :
    z ∣ G.atDistance d k-H.atDistance d k := by
  let r:=atLength G.histogram d++opposite (atLength H.histogram d)
  let s:=compress r (keys d)
  have p (e : Nat) : moment s e=G.atDistance d e-H.atDistance d e := by
    unfold s
    rw [compress_exact]
    · unfold r;rw [mom_add,minus_moment];rfl
    · intro q v
      apply support g h d
      unfold r at v;rw [coeff_add,minus_coeff] at v
      change G.cell d q+ -H.cell d q≠0 at v
      omega
  have low (e : Nat) (l : e<k) : moment s e=0 := by rw [p,m e l,Int.sub_self]
  rw [←p,←triangular s k low]
  suffices v : ∀ b : Bins, (∀ q∈b.map Prod.fst, z ∣ fall q k) → z ∣ falling b k by
    exact v s (by unfold s;rw [compression];exact t)
  intro b
  induction b with
  | nil => simp [falling]
  | cons a b ih =>
    intro c
    rw [List.map_cons] at c
    change z ∣ a.2*fall a.1 k+falling b k
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right (c a.1 (List.mem_cons.mpr (.inl rfl))))
      (ih (fun q v => c q (List.mem_cons.mpr (.inr v))))

theorem extraFactor {G H : Net} (g : Built G) (h : Built H)
    (m : ∀ i, i<6 → G.atDistance 9 i=H.atDistance 9 i) :
    (5040:Int) ∣ G.atDistance 9 6-H.atDistance 9 6 :=
  obstructionOfFall g h 9 6 5040 (by decide +kernel) m

def nineList : Bins := [(1,5),(2,-28),(3,63),(4,-70),(5,35),(7,-7),(8,2)]
def tenList : Bins := [(1,1),(2,-6),(3,15),(4,-20),(5,15),(6,-6),(7,1)]

def Gap (d k : Nat) (z : Int) :=
  ∃ G H : Net, Built G ∧ Built H ∧ G.vertices.length=H.vertices.length ∧
    (∀ i, i<k → G.atDistance d i=H.atDistance d i) ∧
    G.atDistance d k-H.atDistance d k=z

theorem proofOfGap (d k : Nat) (z : Int) (b : Bins) (l : 8≤d)
    (p : ∀ t ∈ b.map Prod.fst, t∈keys d)
    (a : ∀ t : Fin k, moment b t.val=0) (j : moment b k=z) : Gap d k z := by
  have e (q : Int) (m : coeff b q≠0) : q∈keys d :=
    p q (Classical.byContradiction (fun o => m (coeff_out _ _ o)))
  obtain ⟨G,H,u,v,x,_,r⟩:=realizeBins d l b e
  refine ⟨G,H,u,v,x,?_,(r _).trans j⟩
  intro i y
  exact Int.sub_eq_zero.mp ((r i).trans (a ⟨i,y⟩))

theorem nineGap : Gap 9 6 5040 :=
  proofOfGap 9 6 5040 nineList (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem tenGap : Gap 10 6 720 :=
  proofOfGap 10 6 720 tenList (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exactSix :
    (Gap 9 6 5040 ∧ ∀ z, Gap 9 6 z → (5040:Int) ∣ z) ∧
    (Gap 10 6 720 ∧ ∀ z, Gap 10 6 z → (720:Int) ∣ z) := by
  refine ⟨⟨nineGap,?_⟩,tenGap,?_⟩
  · rintro _ ⟨G,H,u,v,_,p,rfl⟩;exact extraFactor u v p
  · rintro _ ⟨G,H,_,_,_,p,rfl⟩;exact divisor G H 10 6 p

#print axioms obstructionOfFall
#print axioms exactSix

end
end Geodesics.Hex.Paths
