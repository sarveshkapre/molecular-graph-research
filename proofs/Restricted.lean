import OpenPath
import Scale
/- A shell filter on all simple paths is equivalent to descending the
distance at every step. No enumeration of the longer paths is required.
Zero-mass routes stay in the list for the comparison with G.W. -/
namespace Geodesics.Kekule
open Classical
noncomputable section
set_option autoImplicit false

def atLen (d : Nat) (ts : List Term) := (ts.filter (fun p => p.1==d)).map Prod.snd
def later (d : Nat) (ts : List Term) := (ts.filter (fun p => d<p.1)).map Prod.snd

theorem congr_flat {V W : Type} (l : List V) (f g : V→List W)
    (eq : ∀ v∈l, f v=g v) : l.flatMap f=l.flatMap g := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,eq v (by simp),ih (fun u h => eq u (by simp [h]))]

theorem skip (d : Nat) (ts : List Term) :
    atLen (d+1) (ts.map advance) = atLen d ts := by
  unfold atLen
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h:t.1=d <;> simp [advance,h,ih]

theorem absent (d : Nat) (ts : List Term) (h : ∀ p∈ts, d < p.1) :
    atLen d ts=[] := by
  unfold atLen
  rw [List.filter_eq_nil_iff.mpr];rfl
  intro p hp
  exact fun b => Nat.ne_of_lt (h p hp) (beq_iff_eq.mp b).symm

theorem partition_sum (d : Nat) (ts : List Term) (h : ∀ p∈ts, d≤p.1) :
    (atLen d ts).sum+(later d ts).sum=mass ts := by
  unfold atLen later mass total
  induction ts with
  | nil => rfl
  | cons v ts ih =>
    have vge:=h v (by simp)
    have p:=ih (fun u hu => h u (by simp [hu]))
    by_cases eq:v.1=d
    · simp [eq];omega
    · have lt : d<v.1:=by omega
      simp [lt,eq];omega

variable (G : Net) [DecidableEq G.V]
omit [DecidableEq G.V] in
theorem lip (s t x : G.V) (h : x∈G.near s) : G.D s t≤G.D x t+1 := by
  rw [G.ok.symD s t,G.ok.symD x t]
  exact G.ok.lip t s x h

theorem lengths (n : Nat) (us : List G.V) (s t : G.V) :
    ∀ p∈paths G n us s t, G.D s t≤p.1 := by
  induction n generalizing us s with
  | zero => simp [paths]
  | succ n ih =>
    intro p hp
    rw [paths] at hp
    split at hp
    next e => rw [e,G.selfD];omega
    next =>
      obtain ⟨x,hx,ha⟩:=List.mem_flatMap.mp hp
      split at ha
      next =>
        obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ha
        exact Nat.le_trans (lip G _ _ _ hx) (Nat.succ_le_succ (ih _ _ _ hv))
      next => contradiction

def restricted : Nat → List G.V → G.V → G.V → List Nat
 | 0,_,_,_ => []
 | n+1,us,s,t =>
   if s=t then [(count G (us.erase s))^2] else
   (G.near s).flatMap fun x =>
     if G.D x t+1=G.D s t then restricted n (us.erase s) x t else []

theorem equivalent (n : Nat) (us : List G.V) (s t : G.V)
    (contains : ∀ x, G.D x t≤G.D s t → x∈us) :
    atLen (G.D s t) (paths G n us s t)=restricted G n us s t := by
  induction n generalizing us s with
  | zero => rfl
  | succ n ih =>
    by_cases eq:s=t
    · simp [paths,restricted,eq,atLen,G.selfD]
    rw [paths,restricted,if_neg eq,if_neg eq,atLen,List.filter_flatMap,List.map_flatMap]
    apply congr_flat
    intro x hx
    by_cases hd:G.D x t+1=G.D s t
    · have different (v : G.V) (b:G.D v t≤G.D x t) : v≠s:= by intro e;rw [e] at b;omega
      have cover : ∀ v, G.D v t≤G.D x t → v∈us.erase s := by
        intro v h
        rw [List.mem_erase_of_ne (different _ h)]
        exact contains v (by omega)
      have has:=cover _ (Nat.le_refl _)
      rw [if_pos has,if_pos hd,←hd]
      exact (skip _ _).trans (ih _ x cover)
    · rw [if_neg hd]
      by_cases has : x∈us.erase s
      · rw [if_pos has]
        apply absent
        intro p hp
        obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hp
        have a:=lengths G _ _ _ _ v hv
        have b:=lip G _ t _ hx
        unfold advance;dsimp;omega
      · rw [if_neg has];rfl

theorem size (n : Nat) (us : List G.V) (s t : G.V) (bound : G.D s t<n) :
    (restricted G n us s t).length=G.W s t := by
  induction n generalizing us s with
  | zero => omega
  | succ n ih =>
    by_cases h:s=t
    · simp [restricted,h,G.selfW]
    have nz:G.D t s≠0:=fun a=>h ((G.ok.zero _ _).mp a).symm
    rw [restricted,if_neg h,List.length_flatMap,G.ok.symW s t,G.ok.flow,initial,
        if_neg nz,Nat.zero_add,incoming]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    rw [step,G.ok.symD t x,G.ok.symW t x,G.ok.symD t s]
    split
    next e => exact ih _ _ (by omega)
    next => rfl

theorem split_mass (s t : G.V) (even : G.vertices.length%2=0) (ne : s≠t) :
    let a := restricted G G.vertices.length G.vertices s t
    let b := later (G.D s t) (paths G G.vertices.length G.vertices s t)
    a.length=G.W s t ∧
    a.sum+b.sum=count G G.vertices*count G ((G.vertices.erase s).erase t) := by
  refine ⟨size G _ _ _ _ (Slim.diam G s t),?_⟩
  have h:=partition_sum _ _ (lengths G G.vertices.length G.vertices s t)
  rw [equivalent G _ _ _ _ (fun x _ => G.ok.all x),
      path_identity G _ G.ok.once even _ _ (G.ok.all s) (G.ok.all t) ne] at h
  exact h

end
end Geodesics.Kekule
