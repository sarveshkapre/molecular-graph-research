import Networks

/-!
Costs are assigned only AFTER restricting to minimum length. An independent
specification lists the costs of every walk without pruning. The dynamic
program visits predecessor edges only. The cost function can be asymmetric.
-/
namespace Geodesics.Lex
set_option autoImplicit false

structure Stats where
  q : Nat
  m : Nat
  r : Nat

def nil : Stats := ⟨0,0,0⟩
def one : Stats := ⟨1,0,1⟩
def pay (a : Stats) (x : Nat) : Stats := ⟨a.q,a.m+x,a.r⟩
def merge (a b : Stats) : Stats :=
  if a.q = 0 then b else if b.q = 0 then a else
  if a.m < b.m then ⟨a.q+b.q,a.m,a.r⟩ else
  if b.m < a.m then ⟨a.q+b.q,b.m,b.r⟩ else ⟨a.q+b.q,a.m,a.r+b.r⟩

structure Spec (a : Stats) (xs : List Nat) : Prop where
  total : a.q = xs.length
  count : a.r = xs.count a.m
  realized : 0 < a.q → a.m ∈ xs
  optimum : ∀ y, y ∈ xs → a.m ≤ y

theorem empty : Spec nil [] := by constructor <;> simp [nil]
theorem singleton : Spec one [0] := by constructor <;> simp [one]

theorem shift (x y : Nat) (xs : List Nat) :
    (xs.map (· + x)).count (y+x) = xs.count y := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [List.count_cons,ih,beq_iff_eq]

theorem extend {a : Stats} {xs : List Nat} (h : Spec a xs) (x : Nat) :
    Spec (pay a x) (xs.map (· + x)) := by
  refine ⟨by simp [pay,h.total],by simp [pay,shift,h.count],?_,?_⟩
  · intro pos
    exact List.mem_map.mpr ⟨a.m,h.realized pos,rfl⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact Nat.add_le_add_right (h.optimum z hz) _

theorem combine {a b : Stats} {xs ys : List Nat} (h : Spec a xs) (t : Spec b ys) :
    Spec (merge a b) (xs++ys) := by
  unfold merge
  by_cases ea : a.q=0
  · have e : xs=[] := List.length_eq_zero_iff.mp (h.total.symm.trans ea)
    simpa [ea,e] using t
  by_cases eb : b.q=0
  · have e : ys=[] := List.length_eq_zero_iff.mp (t.total.symm.trans eb)
    simpa [ea,eb,e] using h
  rw [if_neg ea,if_neg eb]
  have ha := h.realized (by omega)
  have hb := t.realized (by omega)
  have all : ∀ y, y ∈ xs++ys → min a.m b.m ≤ y := by
    intro y hy
    rcases List.mem_append.mp hy with hx | hz
    · exact Nat.le_trans (Nat.min_le_left _ _) (h.optimum _ hx)
    · exact Nat.le_trans (Nat.min_le_right _ _) (t.optimum _ hz)
  by_cases lt : a.m<b.m
  · rw [if_pos lt]
    have en : a.m ∉ ys := fun e => Nat.not_le_of_gt lt (t.optimum _ e)
    exact ⟨by simp [h.total,t.total],by simp [h.count,List.count_eq_zero_of_not_mem en],
      fun _ => List.mem_append_left _ ha,by simpa [Nat.min_eq_left (Nat.le_of_lt lt)] using all⟩
  rw [if_neg lt]
  by_cases gt : b.m<a.m
  · rw [if_pos gt]
    have en : b.m ∉ xs := fun e => Nat.not_le_of_gt gt (h.optimum _ e)
    exact ⟨by simp [h.total,t.total],by simp [t.count,List.count_eq_zero_of_not_mem en],
      fun _ => List.mem_append_right _ hb,by simpa [Nat.min_eq_right (Nat.le_of_lt gt)] using all⟩
  rw [if_neg gt]
  have e : a.m=b.m := by omega
  exact ⟨by simp [h.total,t.total],by simp [h.count,t.count,e],
    fun _ => List.mem_append_left _ ha,by simpa [e] using all⟩

theorem aggregate {V : Type} (l : List V) (s : V → Stats) (x : V → List Nat)
    (h : ∀ v, v ∈ l → Spec (s v) (x v)) :
    Spec (l.foldr (fun v a => merge (s v) a) nil) (l.flatMap x) := by
  induction l with
  | nil => exact empty
  | cons v vs ih =>
    rw [List.foldr_cons,List.flatMap_cons]
    exact combine (h _ (by simp)) (ih fun w hw => h w (by simp [hw]))

variable (G : Net) (fee : G.V → G.V → Nat)
noncomputable section
open Classical

def costs (s t : G.V) : Nat → List Nat
  | 0 => if s=t then [0] else []
  | n+1 => (G.near t).flatMap fun u => (costs s u n).map (· + fee u t)

theorem size (s t : G.V) (n : Nat) :
    (costs G fee s t n).length = G.walks s t n := by
  induction n generalizing t with
  | zero => simp [costs, Net.walks]; split <;> rfl
  | succ n ih => simp [costs, List.length_flatMap, ih, Net.walks]

/-- For a pair at distance n. Every predecessor is at distance n-1. -/
def table (s t : G.V) : Nat → Stats
  | 0 => one
  | n+1 => (G.near t).foldr (fun u acc =>
      merge (if G.D s u = n then pay (table s u n) (fee u t) else nil) acc) nil

theorem correct (s t : G.V) (n : Nat) (d : G.D s t=n) :
    Spec (table G fee s t n) (costs G fee s t n) := by
  induction n generalizing t with
  | zero => simpa [table,costs,(G.ok.zero s t).mp d] using singleton
  | succ n ih =>
    rw [table,costs]
    refine aggregate (G.near t)
      (fun u => if G.D s u = n then pay (table G fee s u n) (fee u t) else nil)
      (fun u => (costs G fee s u n).map (· + fee u t)) ?_
    intro u hu
    by_cases e : G.D s u=n
    · rw [if_pos e]
      exact extend (ih u e) _
    · have none : costs G fee s u n = [] := List.length_eq_zero_iff.mp
          ((size G fee s u n).trans (G.no_earlier s u n (by have := G.ok.lip s t u hu; omega)))
      rw [if_neg e,none]
      exact empty

theorem optimal_routes (s t : G.V) :
    let a := table G fee s t (G.D s t)
    let xs := costs G fee s t (G.D s t)
    a.q = G.W s t ∧ a.m ∈ xs ∧ (∀ y, y ∈ xs → a.m ≤ y) ∧
    a.r = xs.count a.m ∧ 0 < a.r ∧ a.r ≤ a.q := by
  let a := table G fee s t (G.D s t)
  let xs := costs G fee s t (G.D s t)
  have h := correct G fee s t _ rfl
  have q : a.q = G.W s t := h.total.trans ((size G fee s t _).trans (G.first_count s t _ rfl))
  have least := h.realized (q.symm ▸ G.ok.pos s t)
  have p : 0<a.r := Nat.lt_of_lt_of_eq (List.count_pos_iff.mpr least) h.count.symm
  have u : a.r≤a.q := by
    change (table G fee s t _).r ≤ (table G fee s t _).q
    rw [h.count,h.total]
    exact List.count_le_length
  exact ⟨q,least,h.optimum,h.count,p,u⟩
/-- An implementation can cap the count at two and omit r entirely. -/
structure Light where
  q : Nat
  m : Nat

def trim (a : Stats) : Light := ⟨min 2 a.q,a.m⟩
def union (a b : Light) : Light :=
  ⟨min 2 (a.q+b.q),if a.q=0 then b.m else if b.q=0 then a.m else min a.m b.m⟩

theorem trim_union (a b : Stats) :
    trim (merge a b) = union (trim a) (trim b) := by
  unfold merge union trim
  simp only [Light.mk.injEq]
  repeat' first | split | constructor | omega
  all_goals simp only <;> omega

def light (s t : G.V) : Nat → Light
  | 0 => ⟨1,0⟩
  | n+1 => (G.near t).foldr (fun u acc =>
      union (if G.D s u = n then
        let a := light s u n
        ⟨a.q,a.m+fee u t⟩ else ⟨0,0⟩) acc) ⟨0,0⟩

theorem commute (s t : G.V) (n : Nat) :
    trim (table G fee s t n) = light G fee s t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [table,light]
    generalize G.near t = vs
    induction vs with
    | nil => rfl
    | cons u us h =>
      rw [List.foldr_cons,List.foldr_cons,trim_union,h]
      by_cases e : G.D s u = n
      · simp [e,← ih,trim,pay]
      · simp [e,trim,nil]

theorem binary_routes (s t : G.V) :
    let a := light G fee s t (G.D s t)
    let xs := costs G fee s t (G.D s t)
    (a.q=2 ↔ G.W s t ≥ 2) ∧ a.m ∈ xs ∧ (∀ y, y ∈ xs → a.m ≤ y) := by
  obtain ⟨q,p,r,_⟩ := optimal_routes G fee s t
  dsimp only
  rw [← commute]
  exact ⟨by simp [trim,q];omega,p,r⟩
end
end Geodesics.Lex
