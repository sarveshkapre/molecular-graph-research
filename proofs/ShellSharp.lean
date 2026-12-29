import ShellVander
/-! Exactly as many initial moments as possible counts are necessary and sufficient on equal-order abstract hexagon graphs. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

open Pyrene
def keys (d : Nat) := (bins d).map (fun n : Nat => (n:Int))

theorem node (d : Nat) (x : Int) (p : x∈keys d) : ∃ n : Nat, n∈bins d ∧ (n:Int)=x :=
  List.mem_map.mp p

theorem realizeBins (d : Nat) (h : 8≤d) (s : Bins) (ok : ∀ x, coeff s x≠0 → x∈keys d) :
    ∃ G H : Net, Built G ∧ Built H ∧ G.vertices.length=H.vertices.length ∧
      (∀ q, G.cell d q-H.cell d q=coeff s q) ∧
      ∀ e, G.atDistance d e-H.atDistance d e=moment s e := by
  have sup (q : Nat) (w : coeff s q≠0) : q∈bins d := by
    obtain ⟨a,t,v⟩:=node d _ (ok _ w)
    rwa [←Int.ofNat_inj.mp v]
  obtain ⟨G,H,g,y,z,k⟩:=(surjective d h (fun q : Nat => coeff s q)).mp sup
  have all (q : Int) : G.cell d q-H.cell d q=coeff s q := by
    by_cases t : q<0
    · have w : coeff s q=0 := by
        apply Classical.byContradiction;intro a
        obtain ⟨n,_,c⟩:=node d q (ok _ a)
        omega
      rw [w,nonneg_keys G d q t,nonneg_keys H d q t,Int.sub_self]
    · have l:=k q.toNat
      rwa [Int.toNat_of_nonneg (by omega : 0≤q)] at l
  refine ⟨G,H,g,y,z,all,?_⟩
  let v:=atLength G.histogram d++opposite (atLength H.histogram d)++opposite s
  have empty (q : Int) : coeff v q=0 := by
    unfold v
    rw [coeff_add,coeff_add,minus_coeff,minus_coeff]
    change G.cell d q + -H.cell d q + -coeff s q=0
    have :=all q
    omega
  intro e
  have w:=zero_if_empty v empty e
  unfold v at w
  rw [mom_add,mom_add,minus_moment,minus_moment] at w
  change G.atDistance d e + -H.atDistance d e + -moment s e=0 at w
  omega

theorem optimalOrder (d : Nat) (h : 8≤d) :
    ∃ G H : Net, Built G ∧ Built H ∧ G.vertices.length=H.vertices.length ∧ ¬G.Iso H ∧
      (∀ i, i+1<(bins d).length → G.atDistance d i=H.atDistance d i) ∧
      G.atDistance d ((bins d).length-1)≠H.atDistance d ((bins d).length-1) ∧
      (∃ q, G.cell d q≠H.cell d q) := by
  have z:=show (keys d).Nodup from binKeys d
  have v : (keys d).length=(bins d).length := List.length_map ..
  cases a : keys d with
  | nil =>
    have t:=(inBins ..).mpr (maximum d (by omega)).1
    have p : (fib ((d+3)/2):Int)∈keys d:=List.mem_map.mpr ⟨_,t,rfl⟩
    rw [a] at p
    contradiction
  | cons q l =>
    rw [a] at v z
    rw [List.length_cons] at v
    obtain ⟨s,sup,u,b,c⟩:=dependence q l z
    obtain ⟨G,H,g,t,w,e,m⟩:=realizeBins d h s (by rw [a];exact sup)
    have neq : G.atDistance d l.length≠H.atDistance d l.length :=
      fun y => c (by rw [←m,y,Int.sub_self])
    refine ⟨G,H,g,t,w,fun j => neq (invariant_at_distance j w _ _),?_,?_,?_⟩
    · intro i r;exact Int.sub_eq_zero.mp ((m i).trans (b i (by omega)))
    · rwa [show (bins d).length-1=l.length by omega]
    · exact ⟨q,fun y => u (by rw [←e,y,Int.sub_self])⟩

theorem sharp (d k : Nat) (h : 8≤d) :
    (∀ G H : Net, Built G → Built H → G.vertices.length=H.vertices.length →
      (∀ i, i<k → G.atDistance d i=H.atDistance d i) →
        ∀ q : Int, G.cell d q=H.cell d q) ↔ (bins d).length≤k := by
  constructor
  · intro t
    obtain ⟨G,H,a,b,w,_,u,_,q,v⟩:=optimalOrder d h
    by_cases r : (bins d).length≤k
    · exact r
    · exact False.elim (v (t G H a b w (fun i j => u i (by omega)) q))
  · intro z G H a b _ m
    exact recover a b d (fun i u => m i (Nat.lt_of_lt_of_le u z))

#print axioms realizeBins
#print axioms optimalOrder
#print axioms sharp

end
end Geodesics.Hex.Paths
