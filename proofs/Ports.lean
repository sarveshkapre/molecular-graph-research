import Flow
import Iso

namespace Geodesics.Ladder
open Net
set_option autoImplicit false

def left (q : Nat) : P q := outside 0 0 (by omega) (.inl rfl)
def right (q : Nat) : P q := outside (last q) 2 (by omega) (.inr rfl)
def marker (q : Nat) : P q := outside (q+2) 0 (by unfold last; omega) (.inl rfl)
def gate (q : Nat) : P q := middle (q+1) (by unfold last; omega) (by unfold hole; omega)
variable {q : Nat}

def rotate (t : P q) : P q :=
  ⟨last q - t.x, 2 - t.y, by omega,by omega,by
    intro h
    have := t.byy
    have hx := t.bx
    have ok := t.ok (by omega)
    unfold hole last at *
    omega⟩

theorem involution (t : P q) : rotate (rotate t) = t := by
  have := t.byy
  have := t.bx
  exact ext (by simp [rotate]; omega) (by simp [rotate]; omega)

theorem mapping (h : 0 < q) :
    ((net q h).vertices.map rotate).Perm (net q h).vertices := by
  have hh : ((vertices q).map rotate).Nodup := by
    have prop (l : List (P q)) (h : l.Nodup) : (l.map rotate).Nodup := by
      induction l with
      | nil => simp
      | cons t l ih =>
        rw [List.nodup_cons] at h
        rw [List.map_cons,List.nodup_cons]
        refine ⟨?_, ih h.2⟩
        intro hm
        obtain ⟨u,hu,eq⟩ := List.mem_map.mp hm
        have he := congrArg rotate eq
        rw [involution,involution] at he
        exact h.1 (he ▸ hu)
    exact prop _ (once q)
  apply (List.perm_ext_iff_of_nodup hh (once q)).mpr
  intro v
  exact iff_of_true (List.mem_map.mpr ⟨rotate v,all_vertices _,involution _⟩) (all_vertices _)

theorem mirror_weight (h : 0 < q) (s t : P q) (e : Nat) (x : Int) :
    (net q h).weight (rotate s) (rotate t) e x = (net q h).weight s t e x := by
  have hd : (net q h).D (rotate s) (rotate t) = (net q h).D s t :=
    d_mirror _ _ _ _ _ s.bx s.byy t.bx t.byy
  have hw : (net q h).W (rotate s) (rotate t) = (net q h).W s t :=
    w_mirror _ _ _ _ _ s.bx s.byy t.bx t.byy
  rw [weight,weight,hd,hw]

theorem to_right : rotate (left q) = right q := by
  exact ext (by simp [rotate,left,right,outside]) rfl

theorem gate_fixed : rotate (gate q) = gate q := by
  exact ext (by simp [rotate,gate,middle,last]; omega) rfl

theorem gate_equal (h : 0 < q) (e : Nat) (x : Int) :
    (net q h).weight (right q) (gate q) e x = (net q h).weight (left q) (gate q) e x := by
  have := mirror_weight h (left q) (gate q) e x
  rw [to_right,gate_fixed] at this
  exact this

theorem rows_same (h : 0 < q) (e : Nat) (x : Int) :
    (net q h).row (right q) e x = (net q h).row (left q) e x := by
  have hp := sum_perm ((mapping h).map (fun v => (net q h).weight (right q) v e x))
  rw [List.map_map] at hp
  rw [row,row,← hp]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [Function.comp_apply,← to_right,mirror_weight]

theorem ports_at_marker (h : 0 < q) :
    (net q h).D (left q) (marker q) = q+2 ∧
    (net q h).W (left q) (marker q) = 1 ∧
    (net q h).D (right q) (marker q) = q+2 ∧
    (net q h).W (right q) (marker q) = q := by
  have hne : last q ≠ q+2 := by unfold last; omega
  have hc : rungCount q (last q) (q+2) = q := by
    unfold rungCount
    rw [Nat.max_eq_left (by unfold last; omega),Nat.min_eq_right (by unfold last; omega)]
    unfold before last
    (repeat' split) <;> omega
  change d q 0 0 (q+2) 0 = _ ∧ w q 0 0 (q+2) 0 = _ ∧
      d q (last q) 2 (q+2) 0 = _ ∧ w q (last q) 2 (q+2) 0 = _
  have zero : ¬(last q=q+2 ∧ hole q (last q)) := fun p => hne p.1
  simp only [d,w,crossD,crossW,if_neg zero,hc,span]
  unfold last; simp; omega

theorem marker_left (h : 0 < q) (e : Nat) (x : Int) :
    (net q h).weight (left q) (marker q) e x = x^(q+2) := by
  obtain ⟨a,b,_,_⟩ := ports_at_marker h
  rw [weight,a,b]
  simp [Int.one_pow]
theorem marker_right (h : 0 < q) (e : Nat) (x : Int) :
    (net q h).weight (right q) (marker q) e x = x^(q+2) * (q:Int)^e := by
  obtain ⟨_,_,a,b⟩ := ports_at_marker h
  rw [weight,a,b]

theorem free_left (h : 0 < q) : (net q h).Free (left q) := by
  change (near (left q)).length ≤ 2
  rw [degree]
  have nh : ¬hole q 0 := by unfold hole; omega
  simp [left,outside,nh]
theorem free_right (h : 0 < q) : (net q h).Free (right q) := by
  change (near (right q)).length ≤ 2
  rw [degree]
  have nh : ¬hole q (last q) := by unfold hole last; omega
  simp [right,outside,nh]
theorem free_marker (h : 0 < q) : (net q h).Free (marker q) := by
  change (near (marker q)).length ≤ 2
  rw [degree]
  simp [marker,outside,hole]
  (repeat' split) <;> omega
theorem free_gate (h : 0 < q) : (net q h).Free (gate q) := by
  change (near (gate q)).length ≤ 2
  rw [degree]; simp [gate,middle]

theorem ne_lr : left q ≠ right q := by
  intro e; exact (by decide : (0:Nat) ≠ 2) (congrArg P.y e)
theorem ne_lm : left q ≠ marker q := by
  intro e; have hx : 0 = q+2 := congrArg P.x e; omega
theorem ne_rm : right q ≠ marker q := by
  intro e; exact (by decide : (2:Nat) ≠ 0) (congrArg P.y e)
theorem ne_lg : left q ≠ gate q := by
  intro e; exact (by decide : (0:Nat) ≠ 1) (congrArg P.y e)
theorem ne_rg : right q ≠ gate q := by
  intro e; exact (by decide : (2:Nat) ≠ 1) (congrArg P.y e)
theorem ne_mg : marker q ≠ gate q := by
  intro e; exact (by decide : (0:Nat) ≠ 1) (congrArg P.y e)

end Geodesics.Ladder
