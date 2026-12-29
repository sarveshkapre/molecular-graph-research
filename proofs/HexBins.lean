import HexPrice
/-! Compute the exact support in a given distance class, including the gap at distance nine. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

abbrev Duo := Nat × Nat
def advance (w : List Duo) :=
   w.map (fun p => (p.1,p.1+p.2)) ++ w.map (fun p => (p.2,p.1+p.2))
def reset (w : List Duo) := w.map (fun p => (p.1,p.1))
def levels : Nat → List Duo
  | 0 => [(1,1)]
  | 1 => [(1,1)]
  | n+2 => reset (levels (n+1)) ++ advance (levels n)

theorem twoStep {motive : Nat → Prop} (n : Nat)
    (zero : motive 0) (one : motive 1) (more : ∀ n, motive n → motive (n+1) → motive (n+2)) :
    motive n := by
  suffices t : motive n ∧ motive (n+1) from t.1
  induction n with
  | zero => exact ⟨zero,one⟩
  | succ n ih => exact ⟨ih.2,more n ih.1 ih.2⟩

theorem active (n a b : Nat) : (a,b)∈levels n ↔ State n a b := by
  induction n using twoStep generalizing a b with
  | zero =>
    simp only [levels,List.mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩;exact .base
    · intro p;cases p;exact ⟨rfl,rfl⟩
  | one =>
    simp only [levels,List.mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩;exact .turn .base
    · intro p;cases p with | turn t => cases t;exact ⟨rfl,rfl⟩
  | more n ih it =>
    simp only [levels,reset,advance,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨⟨x,y⟩,u,e⟩|⟨⟨x,y⟩,u,e⟩|⟨⟨x,y⟩,u,e⟩) <;>
        simp only [Prod.mk.injEq] at e <;> rcases e with ⟨rfl,rfl⟩
      · exact ((it _ _).mp u).turn
      · exact ((ih _ _).mp u).straight
      · exact ((ih _ _).mp u).away
    · intro p
      cases p with
      | straight u => exact .inr (.inl ⟨_,(ih _ _).mpr u,rfl⟩)
      | away u => exact .inr (.inr ⟨_,(ih _ _).mpr u,rfl⟩)
      | turn u => exact .inl ⟨_,(it _ _).mpr u,rfl⟩

def bins : Nat → List Nat
| 0 => [1]
| d+1 => ((levels (d+1)).map Prod.fst ++ (levels d).map Prod.snd).eraseDups

theorem inBins (d q : Nat) : q∈bins d ↔ Occurs d q := by
  rw [spectrum]
  cases d with
  | zero =>
    simp only [bins,List.mem_singleton]
    constructor
    · rintro rfl;exact State.base.live.see
    · rintro ⟨h,a,b,t,⟨rfl,rfl⟩|⟨p,_⟩⟩
      · cases t;rfl
      · omega
  | succ d =>
    rw [bins,List.mem_eraseDups,List.mem_append]
    constructor
    · rintro (p|p)
      · obtain ⟨⟨x,y⟩,m,rfl⟩:=List.mem_map.mp p
        exact ((active _ _ _).mp m).live.see
      · obtain ⟨⟨x,y⟩,m,rfl⟩:=List.mem_map.mp p
        exact ⟨_,_,_,(active ..).mp m,.inr ⟨rfl,rfl⟩⟩
    · rintro ⟨h,a,b,t,⟨m,rfl⟩|⟨m,rfl⟩⟩
      · subst h;exact .inl (List.mem_map.mpr ⟨_,(active ..).mpr t,rfl⟩)
      · obtain rfl:=Nat.succ.inj m
        exact .inr (List.mem_map.mpr ⟨_,(active ..).mpr t,rfl⟩)

theorem nine (q : Nat) : Occurs 9 q ↔ q∈[1,2,3,4,5,7,8] := by
  rw [←inBins]
  exact (show (bins 9).Perm [1,2,3,4,5,7,8] by decide +kernel).mem_iff
theorem sixAtTen : Occurs 10 6 := (inBins ..).mp (by decide +kernel)

#print axioms inBins
#print axioms nine
#print axioms sixAtTen

end
end Geodesics.Hex.Paths
