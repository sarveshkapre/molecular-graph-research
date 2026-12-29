import Beam
namespace Geodesics
open Net Sum
set_option autoImplicit false
noncomputable section
structure Shoulders extends SectionPair where
  m : g.V
  slot : g.Free m
  ma : a≠m
  mb : b≠m
  equal : g.D m a=g.D m b
  bounded : ∀ v, g.D m v≤g.D m a

namespace Shoulders
variable (H : Shoulders)
def height := H.g.D H.m H.a
def hi := H.g.W H.m H.a
def lo := H.g.W H.m H.b
def size := H.g.vertices.length

variable (A B : Tube)
abbrev pre := bridge dot A.g 0 A.a
abbrev arms := bridge (pre A) B.g (inl 0) B.a

def glue (eq : A.span=B.span) : Shoulders where
  g := arms A B
  a := inl (inr A.b)
  b := inr B.b
  diff := by intro e;cases e
  small := by
    have p:=subcubic_bridge dot A.g 0 A.a dot_deg A.small Twig.bud.slot A.front
    exact subcubic_bridge _ _ _ _ p B.small
      (by unfold Free;rw [left_degree];decide +kernel) B.front
  front := by
    apply free_next
    · unfold Free
      rw [right_degree,if_neg (fun e => A.diff ((A.g.ok.zero _ _).mp e)),Nat.add_zero]
      exact A.back
    · simp
  back := by
    unfold Free
    rw [right_degree,if_neg (fun e => B.diff ((B.g.ok.zero _ _).mp e)),Nat.add_zero]
    exact B.back
  alt := alternating_bridge _ _ _ _ (alternating_bridge _ _ _ _ dot_alt A.alt) B.alt
  m := inl (inl 0)
  slot := by
    unfold Free
    rw [left_degree,left_degree,selfD (pre A)];decide +kernel
  ma := by simp
  mb := by simp
  equal := by
    change 1+A.span=1+B.span
    rw [eq]
  bounded := by
    rintro ((v|v)|v)
    · rw [show v=0 from Subsingleton.elim _ _]
      exact Nat.zero_le _
    · exact Nat.add_le_add_left (A.bounded v) 1
    · change 1+B.g.D B.a v≤1+A.span
      rw [eq];exact Nat.add_le_add_left (B.bounded v) 1

theorem specifications (eq : A.span=B.span) :
    (glue A B eq).height=1+A.span ∧ (glue A B eq).hi=A.number ∧
    (glue A B eq).lo=B.number ∧ (glue A B eq).size=1+A.size+B.size := by
  refine ⟨rfl,Nat.one_mul _,Nat.one_mul _,?_⟩
  change (arms A B).vertices.length=_
  rw [arms,vertex_count,pre,vertex_count]
  rfl

def flip : SectionPair where
  g:=H.g
  a:=H.b
  b:=H.a
  diff:=H.diff.symm
  small:=H.small
  front:=H.back
  back:=H.front
  alt:=H.alt

end Shoulders
end
end Geodesics
