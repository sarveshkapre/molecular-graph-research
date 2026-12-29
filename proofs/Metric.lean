import Grid

namespace Geodesics.Ladder
set_option autoImplicit false

def span (i j : Nat) := (i-j)+(j-i)
def before (q i : Nat) := i - (if q < i then 1 else 0) - (if q+2 < i then 1 else 0)
def rungCount (q i j : Nat) := before q (max i j + 1) - before q (min i j)

theorem before_succ (q i : Nat) :
    before q (i+1) = before q i + if hole q i then 0 else 1 := by
  unfold before hole
  (repeat' split) <;> omega

theorem before_mono (q i j : Nat) (h : i ≤ j) :
    before q i ≤ before q j := by
  unfold before
  (repeat' split) <;> omega

theorem rung_sym (q i j : Nat) : rungCount q i j = rungCount q j i := by
  unfold rungCount; rw [Nat.max_comm i j,Nat.min_comm i j]

theorem single (q i : Nat) : rungCount q i i = if hole q i then 0 else 1 := by
  simp only [rungCount,Nat.max_self,Nat.min_self,before_succ,Nat.add_sub_cancel_left]

theorem grow (q i j : Nat) (h : i < j) :
    rungCount q i j = rungCount q i (j-1) + (if hole q j then 0 else 1) := by
  unfold rungCount
  rw [Nat.max_eq_right (by omega),Nat.min_eq_left (by omega),
    Nat.max_eq_right (by omega),Nat.min_eq_left (by omega),Nat.sub_add_cancel (by omega),before_succ]
  have := before_mono q i j (by omega)
  omega

theorem shrink (q i j : Nat) (h : j < i) :
    rungCount q i j = rungCount q i (j+1) + (if hole q j then 0 else 1) := by
  unfold rungCount
  rw [Nat.max_eq_left (by omega),Nat.min_eq_right (by omega),
    Nat.max_eq_left (by omega),Nat.min_eq_right (by omega),before_succ q j]
  have := before_mono q (j+1) (i+1) (by omega)
  rw [before_succ q j] at this
  omega

theorem multi (q i j : Nat) (h : i ≠ j) : 0 < rungCount q i j := by
  have h1 : min i j+1+1 ≤ max i j+1 := by omega
  have h2 := before_mono q _ _ h1
  have h3 := before_succ q (min i j)
  have h4 := before_succ q (min i j+1)
  unfold hole at h3 h4
  unfold rungCount
  split at h3 <;> split at h4 <;> omega

theorem before_mirror (q i : Nat) (h : i ≤ last q+1) :
    before q (last q+1-i) + before q i = 2*q+1 := by
  unfold before last at *
  (repeat' split) <;> omega

theorem rung_mirror (q i j : Nat) (hi : i ≤ last q) (hj : j ≤ last q) :
    rungCount q (last q-i) (last q-j) = rungCount q i j := by
  have hm : max (last q-i) (last q-j)+1 = last q+1-min i j := by omega
  have hn : min (last q-i) (last q-j) = last q+1-(max i j+1) := by omega
  unfold rungCount
  rw [hm,hn]
  have h := before_mirror q (min i j) (by omega)
  have h' := before_mirror q (max i j+1) (by omega)
  omega

def crossD (q i j : Nat) := if i=j ∧ hole q i then 4 else span i j+2
def crossW (q i j : Nat) := if i=j ∧ hole q i then 2 else rungCount q i j

def d (q i a j b : Nat) : Nat :=
  if a=1 then
    if b=1 then (if i=j then 0 else span i j+2) else span i j+1
  else if b=1 then span i j+1
  else if a=b then span i j else crossD q i j

def w (q i a j b : Nat) : Nat :=
  if a=1 then (if b=1 ∧ i ≠ j then 2 else 1)
  else if b=1 ∨ a=b then 1 else crossW q i j

theorem d_zero (q i a j b : Nat) :
    d q i a j b = 0 ↔ i=j ∧ a=b := by
  unfold d crossD span
  (repeat' split) <;> omega

theorem d_sym (q i a j b : Nat) : d q i a j b = d q j b i a := by
  unfold d crossD span hole
  (repeat' split) <;> omega

theorem w_sym (q i a j b : Nat) : w q i a j b = w q j b i a := by
  unfold w crossW hole
  rw [rung_sym q j i]
  (repeat' split) <;> omega

theorem w_pos (q i a j b : Nat) : 0 < w q i a j b := by
  unfold w crossW
  by_cases hi : i=j
  · subst j
    rw [single]
    (repeat' split) <;> omega
  · have := multi q i j hi
    (repeat' split) <;> omega

theorem d_mirror (q i a j b : Nat) (hi : i ≤ last q) (ha : a ≤ 2)
    (hj : j ≤ last q) (hb : b ≤ 2) :
    d q (last q-i) (2-a) (last q-j) (2-b) = d q i a j b := by
  unfold d crossD span hole
  unfold last at *
  (repeat' split) <;> omega

theorem w_mirror (q i a j b : Nat) (hi : i ≤ last q) (ha : a ≤ 2)
    (hj : j ≤ last q) (hb : b ≤ 2) :
    w q (last q-i) (2-a) (last q-j) (2-b) = w q i a j b := by
  unfold w crossW
  rw [rung_mirror q i j hi hj]
  unfold last hole at *
  (repeat' split) <;> omega

end Geodesics.Ladder
