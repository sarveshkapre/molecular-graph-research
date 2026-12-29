import Rigidity
import Vanish
namespace Geodesics.Cyclic
open Geodesics.Dyadic Parity Net Pyrene FiniteDiff
set_option autoImplicit false

theorem layer (p r : Nat) (f : Seq) (u : Period (p^(r+1)) f)
    (n : ¬∀ i, f i=f 0) :
    ∃ s, s≤r ∧ Period (p^(s+1)) f ∧ ¬Period (p^s) f := by
  induction r with
  | zero =>
    refine ⟨0,Nat.le_refl _,u,?_⟩
    rw [Nat.pow_zero]
    intro h;apply n;intro i
    induction i with
    | zero => rfl
    | succ i t => exact (h i).trans t
  | succ r ih =>
    by_cases q : Period (p^(r+1)) f
    · obtain ⟨s,a,b⟩:=ih q
      exact ⟨s,by omega,b⟩
    · exact ⟨r+1,Nat.le_refl _,u,q⟩

theorem detect (p : Nat) (pr : Prime p) (s : Series) (k r : Nat) (a : Int)
    (lo : ∀ i, i<k → ff s i=0)
    (hi : ff s k=fac k*a)
    (failure : ¬(p:Int)^(r+1) ∣ a) :
    ∃ h i : Nat, h≤r ∧
      (let z:=profile (p^(r+1)) s (i+p^h)-profile (p^(r+1)) s i
       z≠0 ∧ (p:Int)^(k/((p-1)*p^r)) ∣ z) := by
  have hp:=pr.1
  obtain ⟨f,u,t,e⟩:=quotient s k a (p^(r+1)) (Nat.pow_pos (by omega)) lo hi
  have n : ¬∀ i, f i=f 0 := by
    intro q;apply failure
    rw [mass_constant f q,Int.natCast_pow] at t
    exact ⟨f 0,t.symm⟩
  obtain ⟨h,w,b,y⟩:=layer p r f u n
  have z:=persistent k _ _ f (Nat.pow_pos (by omega)) b y
  have l : k / ((p-1)*p^r) * ((p-1)*p^h) ≤ k :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) w)))
      (Nat.div_mul_le_self _ _)
  apply Classical.byContradiction
  intro none
  apply z;intro i
  have v:=lift p pr h k _ l f b i
  apply Classical.byContradiction
  intro j;apply none
  rw [←e]
  exact ⟨h,i,w,fun eq => j (by omega),v⟩

theorem shell_bound (G H : Net) (p : Nat) (pr : Prime p) (k d r : Nat) (a : Int)
    (lo : ∀ i, i<k → G.atDistance d i=H.atDistance d i)
    (hi : G.atDistance d k-H.atDistance d k=fac k*a)
    (failure : ¬(p:Int)^(r+1) ∣ a) :
    (p:Int)^(k/((p-1)*p^r)) ≤ G.atDistance d 0+H.atDistance d 0 := by
  let v:=atLength G.histogram d ++ opposite (atLength H.histogram d)
  let s:=signedAt G.histogram d 1 ++ signedAt H.histogram d (-1)
  have moments (i : Nat) : moment v i=G.atDistance d i-H.atDistance d i := by
    unfold v;rw [mom_add,minus_moment];rfl
  have low (i : Nat) (p : i<k) : moment v i=0 := by
    rw [moments,lo i p];omega
  have transform (i : Nat) (p : i≤k) : ff s i = moment v i := by
    unfold s;rw [via_transform];exact triangular v i (fun j h => low j (by omega))
  obtain ⟨h,i,_,ne,dv⟩:=detect p pr s k r a (fun e he => (transform e (by omega)).trans (low e he))
    ((transform k (by omega)).trans ((moments k).trans hi)) failure
  let m:=p^(r+1)
  have g:=amplitude G.histogram m d (i+p^h) i (Nat.pow_pos (by have:=pr.1;omega)) 1 (.inl rfl)
  have t:=amplitude H.histogram m d (i+p^h) i (Nat.pow_pos (by have:=pr.1;omega)) (-1) (.inr rfl)
  have le : (p:Int)^(k/((p-1)*p^r))≤profile m s (i+p^h)-profile m s i ∨
            (p:Int)^(k/((p-1)*p^r))≤-(profile m s (i+p^h)-profile m s i) := by
    by_cases l : 0<profile m s (i+p^h)-profile m s i
    · exact .inl (Int.le_of_dvd l dv)
    · change profile m s (i+p^h)-profile m s i≠0 at ne
      exact .inr (Int.le_of_dvd (by omega) (Int.dvd_neg.mpr dv))
  unfold s at le
  rw [prof_add,prof_add] at le
  dsimp only at g t
  unfold atDistance;omega

/-- At a prescribed first-order discrepancy a*k!, bounds depend on
the powers of any prime dividing a. No graph degree or support restrictions. -/
theorem rigidity (G H : Net) (p : Nat) (pr : Prime p) (k d r : Nat) (a : Int)
    (order : G.vertices.length=H.vertices.length)
    (lo : ∀ i, i<k → G.atDistance d i=H.atDistance d i)
    (hi : G.atDistance d k-H.atDistance d k=fac k*a)
    (failure : ¬(p:Int)^(r+1) ∣ a) :
    p^(k/((p-1)*p^r))+G.vertices.length ≤ G.vertices.length*G.vertices.length := by
  have lim:=shell_bound G H p pr k d r a lo hi failure
  have g:=cap G.histogram d
  have h:=cap H.histogram d
  unfold atDistance at lim
  have pp : ((p^(k/((p-1)*p^r)):Nat):Int)=(p:Int)^(k/((p-1)*p^r)):=Int.natCast_pow p _
  rw [←pp] at lim
  have l:=Parity.length G G.vertices
  have t:=Parity.length H H.vertices
  unfold histogram at g h lim
  rw [←order] at t;omega

end Geodesics.Cyclic
