import Realize

namespace Geodesics.Leaves
open Net Twig
set_option autoImplicit false

/-- A prescribed terminal count at depth L, sharing a trunk.
The second bound charges for occupied leaves, useful for sparse signals. -/
theorem realize (L n : Nat) (p : 0<L) (b : n≤2^L) :
    ∃ A B : Twig, A.g.Alternating ∧ B.g.Alternating ∧
      A.g.vertices.length + B.g.vertices.length + 2 ≤ 3*2^L ∧
      A.g.vertices.length + B.g.vertices.length ≤ 3*n+2*L ∧
      (∀ e x, A.row e x - B.row e x = x^L*(n:Int)) := by
  induction L generalizing n with
  | zero => omega
  | succ i ih =>
    by_cases iz : i=0
    · subst i
      have cases : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases cases with rfl | rfl | rfl
      · exact ⟨bud,bud,dot_alt,dot_alt,by decide +kernel,by decide +kernel,by simp⟩
      · refine ⟨stem bud,bud,alt_stem (A:=bud) dot_alt,dot_alt,?_,?_,?_⟩
        · rw [size_stem,bud_size];decide +kernel
        · rw [size_stem,bud_size];decide +kernel
        · intro e x; simp [stem_row,bud_row,Int.pow_one];omega
      · refine ⟨fork bud bud,bud,alt_fork (A:=bud) (B:=bud) dot_alt dot_alt,dot_alt,?_,?_,?_⟩
        · rw [size_fork,bud_size];decide +kernel
        · rw [size_fork,bud_size];decide +kernel
        · intro e x;simp only [fork_row,bud_row];grind
    rw [Nat.pow_succ] at b ⊢
    by_cases h : n≤2^i
    · obtain ⟨A,B,a,d,u,v,t⟩:=ih n (by omega) h
      have := Nat.pow_pos (a:=2) (n:=i) (by decide)
      refine ⟨A.stem,B.stem,alt_stem a,alt_stem d,?_,?_,?_⟩
      · rw [size_stem,size_stem]; omega
      · rw [size_stem,size_stem]; omega
      · intro e x
        rw [stem_row,stem_row,Int.pow_succ,Int.mul_comm (x^i),Int.mul_assoc,←t e x]
        grind
    · obtain ⟨A,B,a,d,u,_,t⟩:=ih (2^i) (by omega) (by omega)
      obtain ⟨C,D,c,f,y,v,s⟩:=ih (n-2^i) (by omega) (by omega)
      refine ⟨fork A C,fork B D,alt_fork a c,alt_fork d f,?_,?_,?_⟩
      · rw [size_fork,size_fork];omega
      · rw [size_fork,size_fork];omega
      · intro e x
        have eq : (n:Int)= ((2^i:Nat):Int) + ((n-2^i:Nat):Int) := by omega
        rw [fork_row,fork_row,Int.pow_succ,Int.mul_comm (x^i),Int.mul_assoc,eq,Int.mul_add,← t e x,← s e x]
        grind
end Geodesics.Leaves
