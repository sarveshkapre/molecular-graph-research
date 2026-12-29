import Metric
namespace Geodesics.Ladder
set_option autoImplicit false

def diff (x y : Nat) := x+1=y ∨ y+1=x

theorem diff_sym {x y : Nat} (h : diff x y) : diff y x := Or.symm h

theorem horiz (q i a j k b : Nat) (hr : b ≠ 1) (ne : diff j k) :
    diff (d q i a j b) (d q i a k b) := by
  unfold diff at *
  simp only [d,hr,if_false,crossD,span]
  by_cases h : a=1
  · simp [h]; omega
  · by_cases hb : a=b
    · simp [hb,hr]; omega
    · simp only [if_neg h,if_neg hb]
      (repeat' split) <;> omega

theorem upright (q i a j b : Nat) (hr : b ≠ 1) (good : ¬hole q j) :
    diff (d q i a j 1) (d q i a j b) := by
  have hne : ¬(i=j ∧ hole q i) := by rintro ⟨rfl,h⟩; exact good h
  unfold diff
  simp only [d,if_true,hr,if_false,crossD,if_neg hne,span]
  (repeat' split) <;> omega

theorem adjacent_step {q : Nat} (s t u : P q) (hu : u ∈ near t) :
    diff (d q s.x s.y t.x t.y) (d q s.x s.y u.x u.y) := by
  rw [adjacency] at hu
  rcases hu with ⟨h,y,ne⟩|⟨e,h⟩
  · rw [y]
    exact horiz _ _ _ _ _ _ ne (by unfold diff; omega)
  · rw [e]
    have t2 := t.byy
    have u2 := u.byy
    by_cases tm : t.y = 1
    · rw [tm]
      exact upright _ _ _ _ _ (by omega) (t.ok tm)
    · have um : u.y = 1 := by omega
      rw [um]
      exact diff_sym (upright _ _ _ _ _ tm (e ▸ u.ok um))

/-- Contributions to shortest walks entering a target of distance r. -/
def enters (q i a r j b : Nat) := step (d q i a j b) (w q i a j b) r

def crossStep (q i r j : Nat) := step (crossD q i j) (crossW q i j) r

theorem cross_in (q i j : Nat) :
    crossStep q i (span i j + 3) j = rungCount q i j := by
  by_cases h : i=j ∧ hole q i
  · obtain ⟨rfl,h⟩ := h
    simp [crossStep,crossD,step,h,span,single]
  · simp [crossStep,crossD,crossW,h,step]

theorem cross_out (q i j r : Nat) (h : r ≤ span i j+2) :
    crossStep q i r j = 0 := by
  unfold crossStep step crossD
  (repeat' split) <;> unfold span at * <;> omega

theorem special (q i : Nat) (hq : 0 < q) (h : hole q i) :
    0 < i ∧ i < last q ∧ crossStep q i 4 (i-1) = 1 ∧ crossStep q i 4 (i+1) = 1 := by
  have hi : 0 < i := by unfold hole at h; omega
  have hz : i < last q := by unfold hole at h; unfold last; omega
  have l : ¬hole q (i-1) := by unfold hole at *; omega
  have r : ¬hole q (i+1) := by unfold hole at *; omega
  have el := shrink q i (i-1) (by omega)
  rw [Nat.sub_add_cancel hi,single,if_pos h,if_neg l] at el
  have er := grow q i (i+1) (by omega)
  rw [Nat.add_sub_cancel,single,if_pos h,if_neg r] at er
  have hl := cross_in q i (i-1)
  have hr := cross_in q i (i+1)
  rw [show span i (i-1) + 3 = 4 by unfold span; omega,el] at hl
  rw [show span i (i+1) + 3 = 4 by unfold span; omega,er] at hr
  exact ⟨hi,hz,hl,hr⟩

theorem across (q i j : Nat) (hq : 0 < q) (hi : i ≤ last q) :
    crossW q i j =
     initial (crossD q i j) +
       ((if 0 < j then crossStep q i (crossD q i j) (j-1) else 0) +
        (if j < last q then crossStep q i (crossD q i j) (j+1) else 0) +
        (if hole q j then 0 else step (span i j + 1) 1 (crossD q i j))) := by
  by_cases h : i=j ∧ hole q i
  · obtain ⟨rfl,hh⟩ := h
    obtain ⟨ha,hb,hc,hd⟩ := special q i hq hh
    simp [crossW,crossD,initial,ha,hb,hc,hd,hh]
  simp only [crossW,crossD,if_neg h]
  have z : initial (span i j+2) = 0 := by unfold initial; split <;> omega
  have s : step (span i j+1) 1 (span i j+2) = 1 := by simp [step]
  rw [z,Nat.zero_add,s]
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have a := cross_in q i (j-1)
    rw [show span i (j-1)+3=span i j+2 by unfold span; omega] at a
    have b := cross_out q i (j+1) (span i j+2) (by unfold span; omega)
    rw [if_pos (by omega : 0 < j),a,b,ite_self,Nat.add_zero]
    exact grow q i j lt
  · subst j
    have a := cross_out q i (i-1) (span i i+2) (by unfold span; omega)
    have b := cross_out q i (i+1) (span i i+2) (by unfold span; omega)
    simp only [a,b,ite_self,Nat.zero_add,single]
  · have b := cross_in q i (j+1)
    rw [show span i (j+1)+3=span i j+2 by unfold span; omega] at b
    have a := cross_out q i (j-1) (span i j+2) (by unfold span; omega)
    rw [if_pos (by omega : j<last q),a,b,ite_self,Nat.zero_add]
    exact shrink q i j gt

end Geodesics.Ladder
