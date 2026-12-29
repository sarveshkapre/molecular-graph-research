import Parity
namespace Geodesics.Parity
open Net Pyrene FiniteDiff
set_option autoImplicit false

def signedAt (s : Arm) (d : Nat) (w : Int) : Series :=
  s.map (fun p => (p.2, if p.1=d then w else 0))

theorem to_falling (s : Arm) (d k : Nat) (w : Int) :
    ff (signedAt s d w) k = w*falling (atLength s d) k := by
  induction s with
  | nil => simp [ff,signedAt,falling,atLength]
  | cons p t ih =>
    change (if p.1=d then w else 0) * fall p.2 k + ff (signedAt t d w) k =
      w*((if p.1=d then 1 else 0)*fall p.2 k+falling (atLength t d) k)
    rw [ih,Int.mul_add];split <;> simp

theorem via_transform (s t : Arm) (d k : Nat) :
    ff (signedAt s d 1 ++ signedAt t d (-1)) k =
    falling (atLength s d ++ opposite (atLength t d)) k := by
  have flip (u : Bins) : falling (opposite u) k = -falling u k := by
    induction u with
    | nil => simp [opposite,falling]
    | cons a b ih =>
      change (-a.2)*fall a.1 k+falling (opposite b) k=-(a.2*fall a.1 k+falling b k)
      rw [Int.neg_mul,ih];omega
  have add (u v : Bins) : falling (u++v) k = falling u k+falling v k := by
    simp [falling]
  rw [ff_sum,to_falling,to_falling,add,flip];simp

theorem within (s : Arm) (d : Nat) (w : Int) (h : w=1 ∨ w= -1) :
    -(moment (atLength s d) 0) ≤ eval (signedAt s d w) ∧
    eval (signedAt s d w) ≤ moment (atLength s d) 0 := by
  have parity_sign (n : Nat) : (-1:Int)^n = 1 ∨ (-1:Int)^n = -1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Int.pow_succ];rcases ih with a|a <;> simp [a]
  induction s with
  | nil => exact ⟨Int.le_refl 0,Int.le_refl 0⟩
  | cons p s ih =>
    let z : Int:= if p.1=d then 1 else 0
    let a := (if p.1=d then w else 0)*(-1:Int)^p.2
    have v : -z≤a ∧ a≤z := by
      unfold a z
      rcases parity_sign p.2 with u|u <;> rw [u] <;> split <;> grind
    change -(z*(p.2:Int)^0+moment (atLength s d) 0) ≤ a+eval (signedAt s d w) ∧
      a+eval (signedAt s d w) ≤ z*(p.2:Int)^0+moment (atLength s d) 0
    rw [Int.pow_zero,Int.mul_one];omega

theorem cap (s : Arm) (d : Nat) : moment (atLength s d) 0 ≤ s.length := by
  induction s with
  | nil => exact Int.le_refl 0
  | cons p t ih =>
    change (if p.1=d then 1 else 0)*(p.2:Int)^0+moment (atLength t d) 0≤_
    rw [List.length_cons,Int.pow_zero,Int.mul_one];split <;> omega

theorem length (G : Net) (s : List G.V) :
    2*(G.pairs s).length + s.length = s.length*s.length := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    rw [pairs,List.length_append,List.length_map,List.length_cons,Nat.succ_mul t.length (t.length+1),Nat.mul_succ t.length t.length]
    omega

theorem shell (G H : Net) (k d : Nat) (a : Int)
    (lo : ∀ i, i<k → G.atDistance d i=H.atDistance d i)
    (hi : G.atDistance d k-H.atDistance d k=fac k*(1+2*a)) :
    (2:Int)^k ≤ G.atDistance d 0+H.atDistance d 0 := by
  let v:=atLength G.histogram d ++ opposite (atLength H.histogram d)
  let s:=signedAt G.histogram d 1 ++ signedAt H.histogram d (-1)
  have moments (i : Nat) : moment v i=G.atDistance d i-H.atDistance d i := by
    unfold v;rw [mom_add,minus_moment];rfl
  have low (i : Nat) (p : i<k) : moment v i=0 := by
    rw [moments,lo i p];omega
  have transform (i : Nat) (p : i≤k) : ff s i = moment v i := by
    unfold s;rw [via_transform];exact triangular v i (fun j h => low j (by omega))
  have th:=size s k a (fun i h => (transform i (by omega)).trans (low i h))
    ((transform k (by omega)).trans ((moments k).trans hi))
  have g:=within G.histogram d 1 (.inl rfl)
  have f:=within H.histogram d (-1) (.inr rfl)
  unfold s at th;rw [eval_sum] at th
  unfold atDistance;omega

/-- For the least possible positive gap k!, or any odd multiple of it,
the number of vertex pairs at the affected distance is exponential.
No assumption on how many bins change, their positions, or the degrees. -/
theorem necessary (G H : Net) (k d : Nat) (a : Int)
    (order : G.vertices.length=H.vertices.length)
    (lo : ∀ i, i<k → G.atDistance d i=H.atDistance d i)
    (hi : G.atDistance d k-H.atDistance d k=fac k*(1+2*a)) :
    2^k+G.vertices.length ≤ G.vertices.length*G.vertices.length := by
  have p:=shell G H k d a lo hi
  have g:=cap G.histogram d
  have h:=cap H.histogram d
  unfold atDistance at p
  have pp : ((2^k:Nat):Int)=(2:Int)^k:=Int.natCast_pow 2 k
  rw [←pp] at p
  have l:=length G G.vertices
  have r:=length H H.vertices
  unfold histogram at g h p
  rw [←order] at r;omega

/-- One coordinate alone already forces this many vertices. -/
theorem volume (G H : Net) (d q c : Nat)
    (h : G.cell d q - H.cell d q = c) :
    2*c+G.vertices.length ≤ G.vertices.length*G.vertices.length := by
  rw [cell_is_count,cell_is_count] at h
  have p:=List.length_filter_le (fun t : Term => t.1==d && (t.2:Int)==(q:Int)) G.histogram
  have l:=length G G.vertices
  unfold histogram at p h;omega
end Geodesics.Parity
