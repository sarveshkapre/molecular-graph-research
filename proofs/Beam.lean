import Power
namespace Geodesics.Binary
open Net Port Tube
set_option autoImplicit false
noncomputable section
variable {k : Nat}

theorem input (i : I k) (f g : I k → V k)
    (fd : ∀ v, depth k (f v) = v.val+1) (gd : ∀ v, depth k (g v)=v.val+1)
    (fn : ∀ v, number k (f v)=2^((v.val+1)/2)) (gn : ∀ v, number k (g v)=2^((v.val+1)/2)) :
    2^((i.val+1)/2) = ((lane f g i).map
      fun t => step (depth k t) (number k t) (i.val+1)).sum := by
  rw [lane,List.map_append,List.sum_append]
  have del (a : Nat) : step (i.val+1+1) a (i.val+1) = 0 := by
    rw [step,if_neg (by omega)]
  have dl : step (2*k+2) (2^(k+1)) (i.val+1)=0 := by
    rw [step,if_neg (by omega)]
  have a (h : i.val≠0) :
       step (i.val-1+1) (2^((i.val-1+1)/2)) (i.val+1) = 2^(i.val/2) := by
    rw [show i.val-1+1=i.val by omega,step,if_pos rfl]
  have rightgone :
      ((if h : i.val=2*k then [sink] else
        let j : I k := ⟨i.val+1,by omega⟩
        if i.val%2=0 then [f j,g j] else [f j]).map fun t =>
           step (depth k t) (number k t) (i.val+1)).sum=0 := by
    split
    · exact dl
    · dsimp only
      split <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fd,gd,del,
        Nat.zero_add]
  rw [rightgone,Nat.add_zero]
  split
  next h =>
    simp [h,depth,number,step]
  next h =>
    dsimp only
    split
    next r =>
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fd,gd,fn,gn,a h,
        Nat.add_zero]
      rw [show (i.val+1)/2=i.val/2+1 by omega,Nat.pow_succ];omega
    next r =>
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fd,fn,a h,Nat.add_zero]
      rw [show (i.val+1)/2=i.val/2 by omega]

theorem root (k : Nat) : (graph k).Root source (depth k) (number k) where
  zero := by intro v; cases v <;> simp [depth]
  lip := by intro x y h;have := slope k x y h;omega
  pos := by intro v; cases v <;> simp [number,Nat.pow_pos]
  flow := by
    intro v
    cases v with
    | source =>
      change 1=initial 0+ (step 1 1 0 + (step 1 1 0+0))
      rfl
    | sink =>
      change 2^(k+1)=initial (2*k+2)+
        (step (2*k+1) (2^((2*k+1)/2)) (2*k+2) + (step (2*k+1) (2^((2*k+1)/2)) (2*k+2)+0))
      rw [show (2*k+1)/2=k by omega,Nat.pow_succ]
      simp [step,initial];omega
    | west i =>
      rw [initial,if_neg (show depth k (west i) ≠ 0 from Nat.succ_ne_zero _),Nat.zero_add]
      exact input i west east (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    | east i =>
      rw [initial,if_neg (show depth k (east i) ≠ 0 from Nat.succ_ne_zero _),Nat.zero_add]
      exact input i east west (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

def beam (k : Nat) : Tube where
  g := (graph k).net (root k).connected
  a := source
  b := sink
  diff := by intro ne;cases ne
  small := degree
  front := Nat.le_refl 2
  back := Nat.le_refl 2
  alt := coloring _ (depth k) (slope k)
  bounded := by
    intro v
    rw [((root k).correct _ v).1,((root k).correct _ sink).1]
    cases v <;> simp only [depth] <;> omega

theorem beam_spec (k : Nat) : (beam k).span=2*k+2 ∧
    (beam k).number=2^(k+1) ∧ (beam k).size=4*(k+1) :=
  ⟨((root k).correct _ sink).1,((root k).correct _ sink).2,order k⟩

def charge : Nat → Tube
  | 0 => line 1
  | k+1 => cat (line 0) (beam k)

theorem charge_spec (k : Nat) : (charge k).span=2*k+2 ∧
    (charge k).number=2^k ∧ (charge k).size≤4*k+3 := by
  cases k with
  | zero => exact ⟨rfl,rfl,by decide⟩
  | succ k =>
    obtain ⟨s,c,z⟩:=beam_spec k
    obtain ⟨a,b,d⟩:=line_spec 0
    rw [charge,cat_span,cat_num,cat_size,s,c,z,a,b,d]
    simp;omega

def capacity (k : Nat) := 2*k*k + 3*k + 3

/-- Any positive integer below 2^k is a path count at depth 2k+2,
    with bounded degree and quadratically many vertices in the bit budget. -/
theorem represent (k q : Nat) (p : 0<q) (b : q<2^k) :
    ∃ A : Tube, A.span=2*k+2 ∧ A.number=q ∧ A.size≤capacity k := by
  induction k generalizing q with
  | zero => simp at b;omega
  | succ k ih =>
    have recSize : capacity (k+1)=capacity k+4*k+5 := by unfold capacity;grind
    rw [Nat.pow_succ] at b
    by_cases small : q<2^k
    · obtain ⟨u,d,w,m⟩:=ih q p small
      obtain ⟨a,i,j⟩:=line_spec 0
      exact ⟨cat (line 0) u,by rw [cat_span,a,d];omega,by rw [cat_num,i,w,Nat.one_mul],
        by rw [cat_size,j,recSize];omega⟩
    have t:=Nat.pow_pos (by decide : 0<2) (n:=k)
    obtain ⟨s,w,g⟩:=charge_spec k
    by_cases equal : q=2^k
    · obtain ⟨a,i,j⟩:=line_spec 0
      have l : 3≤capacity k := by unfold capacity;omega
      exact ⟨cat (line 0) (charge k),by rw [cat_span,a,s];omega,by rw [cat_num,i,w,Nat.one_mul,equal],
        by rw [cat_size,j,recSize];omega⟩
    obtain ⟨u,d,v,m⟩:=ih (q-2^k) (by omega) (by omega)
    exact ⟨Parallel.fuse (charge k) u (s.trans d.symm),
      by rw [Parallel.fuse_span,s];omega,
      by rw [Parallel.fuse_num,w,v];omega,
      by rw [Parallel.fuse_size,recSize];omega⟩

end
end Geodesics.Binary
