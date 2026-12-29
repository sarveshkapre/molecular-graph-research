import HexBins
import Sharp
/-! Use the entire attainable alphabet, rather than an interval from one to the maximum. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

open Net Pyrene
variable {G H : Net}
theorem present (g : Built G) (d q : Nat) (p : 0<G.cell d q) : Occurs d q := by
  have ok (l : List G.V) (a : (d,q)∈G.pairs l) : Occurs d q := by
    induction l with
    | nil => simp [pairs] at a
    | cons t l ih =>
      rw [pairs] at a
      rcases List.mem_append.mp a with a|a
      · obtain ⟨v,_,e⟩:=List.mem_map.mp a
        exact ⟨G,g,t,v,congrArg Prod.fst e,congrArg Prod.snd e⟩
      · exact ih a
  rw [cell_is_count] at p
  let zs:=G.histogram.filter (fun p => p.1==d && (p.2:Int)==(q:Int))
  have length : 0<zs.length := by change 0 < (zs.length:Int) at p;omega
  have f : zs[0]∈zs := List.getElem_mem length
  obtain ⟨v,t⟩:=List.mem_filter.mp f
  simp only [Bool.and_eq_true,beq_iff_eq,Int.ofNat_inj] at t
  have e : zs[0]=(d,q) := Prod.ext t.1 t.2
  rw [e] at v
  exact ok _ v

theorem changed (g : Built G) (h : Built H) (d q : Nat)
    (z : G.cell d q ≠ H.cell d q) : Occurs d q := by
  have p : 0≤G.cell d q := by rw [cell_is_count];omega
  have t : 0≤H.cell d q := by rw [cell_is_count];omega
  rcases (show 0<G.cell d q ∨ 0<H.cell d q by omega) with v|v
  · exact present g d q v
  · exact present h d q v

theorem obstruction (g : Built G) (h : Built H) (d k : Nat)
    (lo : ∀ e, e<k → G.atDistance d e=H.atDistance d e)
    (hi : G.atDistance d k≠H.atDistance d k) :
    k+1≤(bins d).length ∧ k+1≤fib ((d+3)/2) := by
  constructor
  · exact support_minimum G H k d lo hi (bins d)
      (fun q v => (inBins ..).mpr (changed g h d q v))
  · have cover (q : Nat) (v : G.cell d q ≠ H.cell d q) : q ∈
        (List.range (fib ((d+3)/2))).map Nat.succ := by
      have w:=changed g h d q v
      have b:=((spectrum ..).mp w).bound
      obtain ⟨K,_,x,y,_,rfl⟩:=w
      have :=K.ok.pos x y
      exact List.mem_map.mpr ⟨K.W x y-1,List.mem_range.mpr (by omega),by omega⟩
    simpa only [List.length_map,List.length_range] using support_minimum G H k d lo hi _ cover

theorem recover (g : Built G) (h : Built H) (d : Nat)
    (m : ∀ e, e<(bins d).length → G.atDistance d e=H.atDistance d e) :
    ∀ q : Int, G.cell d q=H.cell d q := by
  have every (k : Nat) : G.atDistance d k=H.atDistance d k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases z : G.atDistance d k=H.atDistance d k
      · exact z
      have :=(obstruction g h d k ih z).1
      exact m k (by omega)
  intro q
  have w:=Pyrene.invert (atLength G.histogram d) (atLength H.histogram d) []
    (fun k => Int.sub_eq_zero.mpr (every k)) q
  exact Int.sub_eq_zero.mp w

theorem nine_recover (g : Built G) (h : Built H)
    (m : ∀ e, e<7 → G.atDistance 9 e=H.atDistance 9 e) :
    ∀ q : Int, G.cell 9 q=H.cell 9 q := by
  have size : (bins 9).length=7 := by decide +kernel
  exact recover g h 9 (by rwa [size])

#print axioms obstruction
#print axioms recover
#print axioms nine_recover

end
end Geodesics.Hex.Paths
