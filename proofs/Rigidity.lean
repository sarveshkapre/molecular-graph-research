import Pulse
import Polynomial
namespace Geodesics.Dyadic
open Parity Net Pyrene FiniteDiff
set_option autoImplicit false

theorem detect (s : Series) (k r : Nat) (a : Int)
    (lo : ∀ i, i<k → ff s i=0)
    (hi : ff s k=fac k*a)
    (failure : ¬(2:Int)^(r+1) ∣ a) :
    ∃ h i : Nat, h≤r ∧
      (let z:=profile (2^(r+1)) s (i+2^h)-profile (2^(r+1)) s i
       z≠0 ∧ (2:Int)^(k/2^r) ∣ z) := by
  obtain ⟨f,p,t,e⟩:=quotient s k a (2^(r+1)) (Nat.pow_pos (by decide)) lo hi
  have n : ¬∀ i, f i=f 0 := by
    intro q;apply failure
    rw [mass_constant f q,Int.natCast_pow] at t
    exact ⟨f 0,t.symm⟩
  obtain ⟨h,u,b,y⟩:=component r f p n
  obtain ⟨i,z⟩:=nonzero k _ _ b y
  have l : k / 2^r * 2^h≤k :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u))
      (Nat.div_mul_le_self _ _)
  have v:=divisibility _ k _ l _ b i
  rw [shifted,e] at z v
  exact ⟨h,i,u,z,v⟩

theorem amplitude (s : Arm) (m d x y : Nat) (p : 0<m) (w : Int) (h : w=1 ∨ w= -1) :
    let a:=profile m (signedAt s d w) x-profile m (signedAt s d w) y;
    -(moment (atLength s d) 0) ≤ a ∧ a ≤ moment (atLength s d) 0 := by
  induction s with
  | nil => exact ⟨Int.le_refl 0,Int.le_refl 0⟩
  | cons q t ih =>
    have j:=pulse_small m p (x+q.2)
    have l:=pulse_small m p (y+q.2)
    dsimp only at ih
    change -((if q.1=d then 1 else 0)*(q.2:Int)^0+moment (atLength t d) 0) ≤
      (if q.1=d then w else 0)*pulse m (x+q.2)+profile m (signedAt t d w) x-
      ((if q.1=d then w else 0)*pulse m (y+q.2)+profile m (signedAt t d w) y) ∧
      (if q.1=d then w else 0)*pulse m (x+q.2)+profile m (signedAt t d w) x-
      ((if q.1=d then w else 0)*pulse m (y+q.2)+profile m (signedAt t d w) y) ≤
      (if q.1=d then 1 else 0)*(q.2:Int)^0+moment (atLength t d) 0
    rw [Int.pow_zero,Int.mul_one]
    split <;> rcases h with rfl|rfl <;> simp only [Int.neg_mul,Int.one_mul,Int.zero_mul] <;> omega

theorem shell_bound (G H : Net) (k d r : Nat) (a : Int)
    (lo : ∀ i, i<k → G.atDistance d i=H.atDistance d i)
    (hi : G.atDistance d k-H.atDistance d k=fac k*a)
    (failure : ¬(2:Int)^(r+1) ∣ a) :
    (2:Int)^(k/2^r) ≤ G.atDistance d 0+H.atDistance d 0 := by
  let v:=atLength G.histogram d ++ opposite (atLength H.histogram d)
  let s:=signedAt G.histogram d 1 ++ signedAt H.histogram d (-1)
  have moments (i : Nat) : moment v i=G.atDistance d i-H.atDistance d i := by
    unfold v;rw [mom_add,minus_moment];rfl
  have low (i : Nat) (p : i<k) : moment v i=0 := by
    rw [moments,lo i p];omega
  have transform (i : Nat) (p : i≤k) : ff s i = moment v i := by
    unfold s;rw [via_transform];exact triangular v i (fun j h => low j (by omega))
  obtain ⟨h,i,_,ne,dv⟩:=detect s k r a (fun e he => (transform e (by omega)).trans (low e he))
    ((transform k (by omega)).trans ((moments k).trans hi)) failure
  let m:=2^(r+1)
  have g:=amplitude G.histogram m d (i+2^h) i (Nat.pow_pos (by decide)) 1 (.inl rfl)
  have t:=amplitude H.histogram m d (i+2^h) i (Nat.pow_pos (by decide)) (-1) (.inr rfl)
  have le : (2:Int)^(k/2^r)≤profile m s (i+2^h)-profile m s i ∨
            (2:Int)^(k/2^r)≤-(profile m s (i+2^h)-profile m s i) := by
    by_cases l : 0<profile m s (i+2^h)-profile m s i
    · exact .inl (Int.le_of_dvd l dv)
    · change profile m s (i+2^h)-profile m s i≠0 at ne
      exact .inr (Int.le_of_dvd (by omega) (Int.dvd_neg.mpr dv))
  unfold s at le
  rw [prof_add,prof_add] at le
  dsimp only at g t
  unfold atDistance;omega

/-- At a prescribed first-order discrepancy a*k!, bounds depend on
the powers of two dividing a. No graph degree or support restrictions. -/
theorem rigidity (G H : Net) (k d r : Nat) (a : Int)
    (order : G.vertices.length=H.vertices.length)
    (lo : ∀ i, i<k → G.atDistance d i=H.atDistance d i)
    (hi : G.atDistance d k-H.atDistance d k=fac k*a)
    (failure : ¬(2:Int)^(r+1) ∣ a) :
    2^(k/2^r)+G.vertices.length ≤ G.vertices.length*G.vertices.length := by
  have p:=shell_bound G H k d r a lo hi failure
  have g:=cap G.histogram d
  have h:=cap H.histogram d
  unfold atDistance at p
  have pp : ((2^(k/2^r):Nat):Int)=(2:Int)^(k/2^r):=Int.natCast_pow 2 _
  rw [←pp] at p
  have l:=Parity.length G G.vertices
  have t:=Parity.length H H.vertices
  unfold histogram at g h p
  rw [←order] at t;omega

/-- Any fixed nonzero bounded multiple of k! forces exponentially
many vertices. Compare Geodesics.Tarry.flexible when the gap is free. -/
theorem fixed_gap (G H : Net) (k d M : Nat) (a : Int)
    (order : G.vertices.length=H.vertices.length)
    (lo : ∀ i, i<k → G.atDistance d i=H.atDistance d i)
    (hi : G.atDistance d k-H.atDistance d k=fac k*a)
    (pos : a≠0) (cap : a.natAbs≤M) :
    2^(k/M)+G.vertices.length ≤ G.vertices.length*G.vertices.length := by
  have y : M≠0:=by omega
  have r:=Nat.lt_log2_self (n:=M)
  have upper : (M:Int)<(2:Int)^(M.log2+1) := by
    have u : ((2^(M.log2+1):Nat):Int)=(2:Int)^(M.log2+1):=Int.natCast_pow 2 _
    omega
  have failure : ¬(2:Int)^(M.log2+1) ∣ a := by
    intro z
    by_cases h : 0<a
    · have :=Int.le_of_dvd h z;omega
    · have :=Int.le_of_dvd (show 0< -a by omega) (Int.dvd_neg.mpr z);omega
  have le:=rigidity G H k d _ a order lo hi failure
  have q : k/M≤k/2^M.log2 := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.log2_self_le y)) (Nat.div_mul_le_self _ _)
  have :=Nat.pow_le_pow_right (show 0<2 by decide) q
  omega
end Geodesics.Dyadic
