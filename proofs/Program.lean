import Gate

/-! A balanced binary tree of parallel two-terminal graphs. All coefficients
in one bit plane share the same outer amplifier. -/
namespace Geodesics.Packed
open Net
set_option autoImplicit false
noncomputable section
abbrev Item := Nat × Nat
abbrev Weight := Item → Nat
def valid (k : Nat) (s : List Item) :=
  ∀ p∈s, 0<p.1 ∧ p.1<2^k ∧ 0<p.2 ∧ p.2<2^k
def mass (s : List Item) (w : Weight) := (s.map w).sum
def value (s : List Item) (w : Weight) (e : Nat) :=
  (s.map fun p => move p.1 p.2 (w p) e).sum

theorem mass_add (s t : List Item) (w : Weight) :
    mass (s++t) w=mass s w+mass t w := by simp [mass]
theorem value_add (s t : List Item) (w : Weight) (e : Nat) :
    value (s++t) w e=value s w e+value t w e := by simp [value]

theorem bank (k L i : Nat) (s : List Item) (w : Weight)
    (pk : 1<2^k) (p : 0<L) (v : valid k s) (size : s.length≤2^i)
    (b : ∀ a∈s, w a≤2^L) :
    Signal k L i (2^i*unitCost k L+3*mass s w) (value s w) := by
  induction i generalizing s with
  | zero =>
    cases s with
    | nil =>
      have h:=single k L 1 1 0 p (by decide) pk (by decide) pk (Nat.zero_le _)
      have z : move 1 1 0 = value [] w := by funext e; simp [value,move]
      rw [z] at h
      simpa [mass] using h
    | cons a s =>
      have h:=v a (by simp)
      have o:=b a (by simp)
      have nil : s=[] := by simpa using size
      subst s
      have z : move a.1 a.2 (w a) = value [a] w := by funext e;simp [value]
      have g:=single k L a.1 a.2 (w a) p h.1 h.2.1 h.2.2.1 h.2.2.2 o
      rw [z] at g
      simpa [mass] using g
  | succ i ih =>
    rw [Nat.pow_succ] at size
    have f:=ih (s.take (2^i)) (fun q h => v q (List.mem_of_mem_take h))
      (by rw [List.length_take];omega) (fun q h => b q (List.mem_of_mem_take h))
    have g:=ih (s.drop (2^i)) (fun q h => v q (List.mem_of_mem_drop h))
      (by rw [List.length_drop];omega) (fun q h => b q (List.mem_of_mem_drop h))
    have h:=f.add g
    have z : (fun e => value (s.take (2^i)) w e+value (s.drop (2^i)) w e)=value s w := by
      funext e;rw [←value_add,List.take_append_drop]
    have a:=mass_add (s.take (2^i)) (s.drop (2^i)) w
    rw [List.take_append_drop] at a
    rw [z] at h
    rw [a,Nat.pow_succ,Nat.mul_right_comm (2^i) 2]
    exact (show 2^i*unitCost k L +3*mass (s.take (2^i)) w +
        (2^i*unitCost k L+3*mass (s.drop (2^i)) w) =
        2^i*unitCost k L*2+3*(mass (s.take (2^i)) w+mass (s.drop (2^i)) w) by omega) ▸ h

def low (w : Weight) : Weight := fun u => w u % 2
def high (w : Weight) : Weight := fun u => w u / 2

theorem low_bound (s : List Item) (w : Weight) : mass s (low w) ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    change w a % 2+mass l (low w)≤_
    rw [List.length_cons];omega

theorem each (s : List Item) (w : Weight) (a : Item) (h : a∈s) : w a≤mass s w := by
  induction s with
  | nil => contradiction
  | cons b t ih =>
    change w a≤w b+mass t w
    rcases List.mem_cons.mp h with rfl|g
    · omega
    · have :=ih g;omega

theorem high_bound (s : List Item) (w : Weight) : 2*mass s (high w)≤mass s w := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    change 2*(w a / 2 + mass t (high w))≤w a+mass t w
    omega

theorem split_value (s : List Item) (w : Weight) (e : Nat) :
    value s w e=value s (low w) e+2*value s (high w) e := by
  induction s with
  | nil => simp [value]
  | cons a t ih =>
    have u : (w a:Int)=(low w a:Int)+2*(high w a:Int) := by unfold low high;omega
    change move a.1 a.2 (w a) e+value t w e=
      move a.1 a.2 (low w a) e+value t (low w) e+2*(move a.1 a.2 (high w a) e+value t (high w) e)
    rw [ih,move,move,move,u,Int.add_mul,Int.mul_assoc 2,Int.mul_add 2];omega

end
end Geodesics.Packed
