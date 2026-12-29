import Route

/-!
An ordered edge in a bipartite net. If a signal arrives first at u with
a geodesics, then b-a geodesics reach v without crossing uv. The formula
below extends that signal through the entire opposite side.
-/
namespace Geodesics.Hex
set_option autoImplicit false
noncomputable section
open Classical

structure Edge where
  g : Net
  u : g.V
  v : g.V
  adj : v ∈ g.near u
  alt : g.Alternating

namespace Edge
variable (E : Edge)

def rev : Edge := ⟨E.g,E.v,E.u,(E.g.ok.undirected _ _).mp E.adj,E.alt⟩

theorem ne : E.u ≠ E.v := by
  intro h
  exact E.g.ok.noLoops _ (show E.u ∈ E.g.near E.u by simpa only [← h] using E.adj)

theorem unitD : E.g.D E.u E.v = 1 := by
  have a := E.g.ok.lip E.u E.v E.u ((E.g.ok.undirected _ _).mp E.adj)
  have b := E.g.selfD E.u
  have d : E.g.D E.u E.v ≠ 0 := fun h => E.ne ((E.g.ok.zero _ _).mp h)
  omega

theorem unitW : E.g.W E.u E.v = 1 := by
  rw [← E.g.first_count E.u E.v 1 E.unitD, Net.walks]
  simp only [Net.walks,one_term _ (E.g.ok.simple E.v) E.u,
    if_pos ((E.g.ok.undirected _ _).mp E.adj)]

theorem lower (s : E.g.V) (h : E.g.D s E.u + 1 = E.g.D s E.v) :
    E.g.W s E.u ≤ E.g.W s E.v := by
  let f := fun t => step (E.g.D s t) (E.g.W s t) (E.g.D s E.v)
  have small (l : List E.g.V) (m : E.u ∈ l) : f E.u ≤ (l.map f).sum := by
    induction l with
    | nil => contradiction
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp m with e|e
      · rw [e];omega
      · have := ih e;omega
  have a := small _ ((E.g.ok.undirected _ _).mp E.adj)
  have : f E.u=E.g.W s E.u := if_pos h
  rw [this] at a
  rw [E.g.ok.flow s E.v]
  exact Nat.le_trans a (Nat.le_add_left ..)

abbrev Ray := Nat × Nat × Nat × Nat

def ray (x : E.g.V) : Ray := (E.g.D E.u x,E.g.W E.u x,E.g.D E.v x,E.g.W E.v x)

def reflect (z : Ray) : Ray := (z.2.2.1,z.2.2.2,z.1,z.2.1)

def extend (s a b : Nat) (z : Ray) : Nat × Nat :=
  (s+z.1, a*z.2.1 + if z.2.2.1+1=z.1 then (b-a)*z.2.2.2 else 0)

def cross (z t : Ray) : Nat × Nat :=
  if z.1<z.2.2.1 then extend z.1 z.2.1 z.2.2.2 t
  else extend z.2.2.1 z.2.2.2 z.2.1 (reflect t)

def field (s a b : Nat) (x : E.g.V) := extend s a b (E.ray x)

theorem field_left (s a b : Nat) : E.field s a b E.u = (s,a) := by
  simp [field,extend,ray,E.g.selfD,E.g.selfW]

theorem field_right (s a b : Nat) (hab : a≤b) :
    E.field s a b E.v = (s+1,b) := by
  simp [field,extend,ray,E.g.selfD,E.g.selfW,E.unitD,E.unitW,Nat.add_sub_of_le hab]

theorem field_pos (s a b : Nat) (ha : 0<a) (x : E.g.V) : 0<(E.field s a b x).2 :=
  Nat.add_pos_left (Nat.mul_pos ha (E.g.ok.pos _ _)) _

theorem field_adj (s a b : Nat) (x y : E.g.V) (h : y∈E.g.near x) :
    (E.field s a b x).1 ≤ (E.field s a b y).1+1 := by
  simp only [field,extend,ray]
  have := E.g.ok.lip E.u x y h
  omega

private theorem step_mix (s a b : Nat) (x y : E.g.V) (h : y∈E.g.near x) :
    step (E.field s a b y).1 (E.field s a b y).2 (E.field s a b x).1 =
      a * step (E.g.D E.u y) (E.g.W E.u y) (E.g.D E.u x) +
      (if E.g.D E.v x+1=E.g.D E.u x then b-a else 0) *
        step (E.g.D E.v y) (E.g.W E.v y) (E.g.D E.v x) := by
  have f (t : E.g.V) := E.alt t E.u E.v E.adj
  have r := f x
  have t := f y
  rw [E.g.ok.symD x E.u,E.g.ok.symD x E.v] at r
  rw [E.g.ok.symD y E.u,E.g.ok.symD y E.v] at t
  have a₁:=E.alt E.u x y h
  have a₂:=E.alt E.v x y h
  simp only [field,extend,ray,step,Nat.add_assoc,Nat.add_left_cancel_iff]
  grind

theorem field_flow (s a b : Nat) (x : E.g.V) (hu : x≠E.u) (hv : x≠E.v) :
    (E.field s a b x).2 =
    ((E.g.near x).map fun y =>
      step (E.field s a b y).1 (E.field s a b y).2 (E.field s a b x).1).sum := by
  let F := fun w y => step (E.g.D w y) (E.g.W w y) (E.g.D w x)
  let c := if E.g.D E.v x+1=E.g.D E.u x then b-a else 0
  have sum (l : List E.g.V) (sub : l ⊆ E.g.near x) :
      (l.map fun y => step (E.field s a b y).1 (E.field s a b y).2 (E.field s a b x).1).sum =
      a*(l.map (F E.u)).sum + c*(l.map (F E.v)).sum := by
    induction l with
    | nil => simp
    | cons y l ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih (fun {_} m => sub (List.mem_cons_of_mem y m)),E.step_mix s a b x y (sub (by simp))]
      simp only [F,c,Nat.mul_add]
      omega
  have base (t : E.g.V) (h : x≠t) : ((E.g.near x).map (F t)).sum = E.g.W t x := by
    have en : E.g.D t x≠0 := fun e => h ((E.g.ok.zero _ _).mp e).symm
    have p:=E.g.ok.flow t x
    rw [initial,if_neg en,Nat.zero_add] at p
    exact p.symm
  rw [sum _ (fun {_} h => h),base _ hu,base _ hv]
  simp only [field,extend,ray,c]
  by_cases hw : E.g.D E.v x+1=E.g.D E.u x <;> simp [hw]

end Edge
end
end Geodesics.Hex
