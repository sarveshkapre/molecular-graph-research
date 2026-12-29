import Induce

/-!
Completing a finite connected undirected adjacency list to a Net.
No assumption about distances between unspecified vertices is required.
-/
namespace Geodesics
open Net
set_option autoImplicit false
noncomputable section
open Classical

theorem one_term {α : Type} (s : List α) (h : s.Nodup) (x : α) :
    (s.map fun y => if x=y then 1 else (0:Nat)).sum = if x∈s then 1 else 0 := by
  induction s with
  | nil => simp
  | cons v s ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.sum_cons,ih h.2]
    by_cases e : x=v
    · subst x;simp [h.1]
    · simp [e]

theorem interchange {α β : Type} (s : List α) (t : List β) (f : α → β → Nat) :
    (s.map fun a => (t.map (f a)).sum).sum =
    (t.map fun b => (s.map fun a => f a b).sum).sum := by
  induction s with
  | nil =>
    induction t with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons,List.map_nil,List.sum_nil,List.sum_cons] at *; omega
  | cons a s ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction t with
    | nil => rfl
    | cons b t it =>
      simp only [List.map_cons,List.sum_cons] at *
      omega

theorem term_pos {α : Type} (l : List α) (f : α → Nat) (x : α)
    (a : x∈l) (b : 0<f x) : 0<(l.map f).sum := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp a with rfl|m
    · omega
    · have := ih m;omega

theorem least (p : Nat → Prop) (ex : ∃ k, p k) :
    ∃ k, p k ∧ ∀ j, j<k → ¬p j := by
  obtain ⟨n,h⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : ∃ i, i<n ∧ p i
    · obtain ⟨i,l,t⟩ := b;exact ih i l t
    · exact ⟨n,h,fun j hj t => b ⟨j,hj,t⟩⟩

structure Bare where
  V : Type
  vertices : List V
  near : V → List V
  all : ∀ v, v ∈ vertices
  once : vertices.Nodup
  simple : ∀ t, (near t).Nodup
  noLoops : ∀ t, t ∉ near t
  undirected : ∀ t u, u ∈ near t ↔ t ∈ near u

namespace Bare
variable (B : Bare)
def Connected := ∀ P : B.V → Prop, (∃ v, P v) →
  (∀ v u, u ∈ B.near v → P v → P u) → ∀ u, P u

def ways (s t : B.V) : Nat → Nat
  | 0 => if s=t then 1 else 0
  | n+1 => ((B.near t).map fun u => ways s u n).sum

theorem first_edge (s t : B.V) (n : Nat) :
    B.ways s t (n+1) = ((B.near s).map fun u => B.ways u t n).sum := by
  induction n generalizing t with
  | zero =>
    rw [ways]
    simp only [ways]
    have h := one_term (B.near s) (B.simple s) t
    simp only [eq_comm (a:=t)] at h
    rw [one_term _ (B.simple t),h]; simp only [B.undirected t s]
  | succ n ih =>
    rw [ways]
    have a : ((B.near t).map fun u => B.ways s u (n+1)).sum =
        ((B.near t).map fun u => ((B.near s).map fun v => B.ways v u n).sum).sum :=
      congrArg List.sum (List.map_congr_left fun u _ => ih u)
    rw [a,interchange (B.near t) (B.near s) (fun u v => B.ways v u n)]
    simp only [ways]

theorem reverse (s t : B.V) (n : Nat) : B.ways s t n=B.ways t s n := by
  induction n generalizing t with
  | zero => simp [ways,eq_comm]
  | succ n ih =>
    rw [ways,B.first_edge t s]
    exact congrArg List.sum (List.map_congr_left fun u _ => ih u)

theorem count (c : B.Connected) (s t : B.V) :
    ∃ k, 0<B.ways s t k ∧ ∀ j, j<k → ¬0<B.ways s t j := by
  apply least
  apply c (fun u => ∃ j, 0<B.ways s u j) ⟨s,0,by simp [ways]⟩ _ t
  rintro a b adj ⟨n,hn⟩
  exact ⟨n+1,by rw [ways];exact term_pos _ _ a ((B.undirected _ _).mp adj) hn⟩

variable (c : B.Connected)
def dist (s t : B.V) (c : B.Connected) := Classical.choose (B.count c s t)
def mult (s t : B.V) (c : B.Connected) := B.ways s t (B.dist s t c)

theorem pos (s t : B.V) : 0<B.mult s t c := (Classical.choose_spec (B.count c s t)).1
theorem zero (s t : B.V) (n : Nat) (l : n<B.dist s t c) :
    B.ways s t n=0 := Nat.eq_zero_of_not_pos ((Classical.choose_spec (B.count c s t)).2 n l)

theorem symmetry (s t : B.V) : B.dist s t c = B.dist t s c := by
  have f (x y : B.V) : ¬ B.dist x y c < B.dist y x c := by
    intro h
    have v:=B.pos c x y
    rw [mult,reverse,B.zero c _ _ _ h] at v
    omega
  have :=f s t;have :=f t s;omega

theorem lipschitz (s t u : B.V) (h : u∈B.near t) :
    B.dist s t c ≤ B.dist s u c +1 := by
  have p : 0<B.ways s t (B.dist s u c+1) := by
    rw [ways];exact term_pos _ _ u h (B.pos c s u)
  exact Nat.le_of_not_gt (fun e => (Nat.ne_of_gt p) (B.zero c _ _ _ e))

theorem diagonal (s t : B.V) : B.dist s t c=0 ↔ s=t := by
  constructor
  · intro h
    have p:=B.pos c s t
    rw [mult,h,ways] at p
    split at p
    · assumption
    · omega
  rintro rfl
  by_cases e : B.dist s s c=0
  · exact e
  · have := B.zero c s s 0 (by omega)
    simp [ways] at this

abbrev table (c : B.Connected) : Raw :=
  ⟨B.V,B.vertices,B.near,(fun a b => B.dist a b c),(fun a b => B.mult a b c)⟩

theorem valid : Valid (B.table c) := by
  refine ⟨B.all,B.once,B.simple,B.noLoops,B.undirected,B.diagonal c,B.symmetry c,
    ?_,B.pos c,B.lipschitz c,?_⟩
  · intro a b
    change B.mult a b c=B.mult b a c
    rw [mult,mult,B.symmetry c,B.reverse]
  intro a b
  change B.mult a b c=initial (B.dist a b c) +
    ((B.near b).map (fun u => step (B.dist a u c) (B.mult a u c) (B.dist a b c))).sum
  cases h : B.dist a b c with
  | zero =>
    have eq := (B.diagonal c _ _).mp h
    subst b
    rw [mult,h,ways,if_pos rfl,initial,if_pos rfl]
    generalize B.near a=l
    induction l with
    | nil => rfl
    | cons v l ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [step,if_neg (Nat.succ_ne_zero _),Nat.zero_add]
      exact ih
  | succ n =>
    rw [mult,h,ways,initial,if_neg (Nat.succ_ne_zero _),Nat.zero_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    have le:=B.lipschitz c a b v hv
    by_cases u : B.dist a v c=n
    · rw [step,if_pos (by omega),mult,u]
    rw [step,if_neg (by omega),B.zero c _ _ _ (by omega)]

abbrev net (c : B.Connected) : Net := ⟨B.table c,B.valid c⟩

/-- A height function strictly descending toward a vertex certifies connectivity. -/
theorem descend (v : B.V) (l : B.V → Nat)
    (less : ∀ u, u≠v → ∃ w ∈ B.near u, l w < l u) : B.Connected := by
  intro P ex step
  have spread (a b : B.V) : P a → a∈B.near b → P b :=
    fun ha h => step a b ((B.undirected _ _).mp h) ha
  have both (n : Nat) (u : B.V) (e : l u=n) : P u ↔ P v := by
    induction n using Nat.strongRecOn generalizing u with
    | ind n ih =>
      by_cases a : u=v
      · rw [a]
      obtain ⟨w,h,d⟩:=less u a
      have equ:=ih _ (show l w < n by omega) w rfl
      exact ⟨fun pu => equ.mp (step _ _ h pu),fun pv => spread _ _ (equ.mpr pv) h⟩
  obtain ⟨u,hu⟩:=ex
  exact fun w => (both _ w rfl).mpr ((both _ u rfl).mp hu)
end Bare
end
end Geodesics
