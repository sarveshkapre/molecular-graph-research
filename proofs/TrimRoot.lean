import TrimMoments
namespace Geodesics.Trim
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {x : Vec} {n m : Nat}
theorem exact_step (h : Fits n x) (s : Int) (m : Nat) :
    Exact (fm (n+1) (der x) s) (m+1) ↔ Exact (fm n x s) m := by
  have ie (e : Nat) : fm (n+1) (der x) s (e+1)=0 ↔ fm n x s e=0 := by
    rw [der_step h]
    have v : -((e:Int)+1) ≠ 0 := by omega
    simp [Int.mul_eq_zero,v]
  constructor
  · rintro ⟨z,v⟩
    exact ⟨fun e p => (ie e).mp (z _ (by omega)),fun a => v ((ie m).mpr a)⟩
  · rintro ⟨z,v⟩
    refine ⟨?_,fun a => v ((ie m).mp a)⟩
    intro e p
    cases e with
    | zero => exact der_zero h s
    | succ e => exact (ie e).mpr (z _ (by omega))

theorem source (h : Fits n x) (a : Exact (fm n x 0) m) :
    ∃ y, Fits (n-m) y ∧ x=jet m y ∧ tot (n-m) y≠0 := by
  induction m generalizing n x with
  | zero =>
    refine ⟨x,h,rfl,?_⟩
    have p:=a.2;rw [fm_zero] at p;exact p
  | succ m ih =>
    cases n with
    | zero => exact False.elim (a.2 rfl)
    | succ n =>
      have v:=a.1 0 (by omega)
      rw [fm_zero] at v
      have b:=shorter h v
      have k:=(exact_step b 0 m).mp (by rw [recover];exact a)
      obtain ⟨y,p,u,q⟩:=ih b k
      rw [Nat.succ_sub_succ]
      exact ⟨y,p,by rw [jet,←u,recover],q⟩

theorem entry (h : Fits n x) (b : tot n x≠0) (s : Int) (m : Nat) :
    Exact (fm (n+m) (jet m x) s) m := by
  induction m with
  | zero => exact ⟨fun e p => by omega,by rw [fm_zero];exact b⟩
  | succ m ih =>
    rw [Nat.add_succ,jet];exact (exact_step (h.diff m) s m).mpr ih

theorem roll_zero (n j : Nat) (x : Vec) :
    tot (n+j) (roll j x)=tot n x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,roll,tot_up,ih]

theorem same_size (n b m : Nat) (x : Vec) (s : Int) (p : Fits n x) (q : n≤b)
    (e : Exact (fm n x s) m) : Exact (fm b x s) m := by
  have v : fm b x s=fm n x s := funext (fm_end p q s)
  rw [v];exact e
theorem fm_bump (n e : Nat) (s c : Int) (x y : Vec) :
    fm n (bump x c y) s e=fm n x s e+c*fm n y s e := by
  unfold fm;rw [←scale,←plus];apply ext;intro i _
  simp only [bump,Int.add_mul,Int.mul_assoc]

/-- Lower the *exact* first unequal moment from m to a, retaining integrality.
The budget uses only dimensions and a scale. All translations work at once. -/
theorem lower (m a t K L : Nat) (p : Vec)
    (e : a+t=m) (w : Budget K L m t) (pos : 0<L) (d : 0<m*K)
    (h : Flat (m*K) p) (v : Exact (pm (m*K) p 0) m) :
    let n:=m*K+m*L
    ∃ y, Fits n y ∧ (∀ s, Exact (pm n y s) a) ∧ mass n y*mass n y≤2*(n:Int)^3 := by
  intro n
  obtain ⟨x,hx,rfl,u⟩:=source h.1 ((match_exact _ _ _ _).mp v)
  have len : m≤m*K := by
    apply Nat.le_of_not_gt
    intro bad
    rw [Nat.sub_eq_zero_of_le (by omega)] at u
    exact u rfl
  have start (i : Nat) (z : i≤m) :
      Fits (m*K) (jet i x) ∧ ∀ s, Exact (fm (m*K) (jet i x) s) i := by
    have t:=hx.diff i
    exact ⟨t.wide (by omega),fun s => same_size _ _ _ _ _ t (by omega) (entry hx u s i)⟩
  have big : m*K≤n := Nat.le_add_right _ _
  let Good (y : Vec) := Fits n y ∧ ∀ s, Exact (fm n y s) a
  have init : Good (jet a x) := by
    obtain ⟨z,f⟩:=start a (by omega)
    exact ⟨z.wide big,fun s => same_size _ _ _ _ _ z big (f s)⟩
  by_cases tzero : t=0
  · refine ⟨jet a x,init.1,fun s => (match_exact _ _ _ _).mpr (init.2 s),?_⟩
    have r : a=m := by omega
    rw [r]
    have cost : mass n (jet m x) ≤ (n:Int) := by rw [mass_eq h.1 big];exact Int.le_trans h.cost (by omega)
    have m1:=Int.mul_le_mul cost cost (mass_nonneg _ _) (by omega)
    apply Int.le_trans m1
    have m2:=(Int.mul_le_mul_of_nonneg_left (show (1:Int)≤2*n by omega) (square n))
    rw [Int.mul_one] at m2
    apply Int.le_trans m2
    exact Int.le_of_eq (by rw [Int.pow_succ,Int.pow_succ,Int.pow_one];ac_rfl)
  have preserve (j : Nat) (q : j<m*L+1) (y : Vec) (c : Int) (g : Good y) :
      Good (bump y c (roll j (jet m x))) := by
    have r:=h.1.shift j
    have i : m*K+j≤n := by unfold n;omega
    have a1 (s : Int) : Exact (fm n (roll j (jet m x)) s) m := by
      have H:=entry (hx.shift j) (by rw [roll_zero];exact u) s m
      rw [jet_roll] at H
      rw [show m*K-m+j+m=m*K+j by omega] at H
      exact same_size _ _ _ _ _ r i H
    refine ⟨g.1.plus ((r.wide i).scale c),?_⟩
    intro s
    have b (k : Nat) (le : k≤a) : fm n (bump y c (roll j (jet m x))) s k=fm n y s k := by
      rw [fm_bump,(a1 s).1 _ (by omega),Int.mul_zero,Int.add_zero]
    exact ⟨fun k l => by rw [b k (by omega)];exact (g.2 s).1 _ l,
      by rw [b a (by omega)];exact (g.2 s).2⟩
  obtain ⟨y,g,o⟩:=compressed m a t K L x Good e w pos d (hx.wide (by omega)) h init preserve
  exact ⟨y,g.1,fun s => (match_exact _ _ _ _).mpr (g.2 s),o⟩

#print axioms lower
end Geodesics.Trim
