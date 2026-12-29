import Networks

/-!
Two rails with L+1 columns, L = 2q+2. All but two columns contain
a rung of length two, leaving ports next to the central rung.
-/
namespace Geodesics.Ladder
set_option autoImplicit false

abbrev last (q : Nat) := 2*q+2
abbrev hole (q i : Nat) := i = q ∨ i = q+2

structure P (q : Nat) where
  x : Nat
  y : Nat
  bx : x ≤ last q
  byy : y ≤ 2
  ok : y = 1 → ¬hole q x

variable {q : Nat}

theorem ext {a b : P q} (hx : a.x = b.x) (hy : a.y = b.y) : a = b := by
  cases a; cases b; congr

def outside (i j : Nat) (h : i ≤ last q) (row : j=0 ∨ j=2) : P q :=
  ⟨i,j,h,by omega,fun e => by omega⟩

def middle (i : Nat) (h : i ≤ last q) (ok : ¬hole q i) : P q :=
  ⟨i,1,h,by decide,fun _ => ok⟩

def rail (q r : Nat) (h : r=0 ∨ r=2) (i : Fin (last q+1)) : P q :=
  outside i.val r (by omega) h

def slotX (q i : Nat) := if i < q then i else if i=q then i+1 else i+2
def slot (q : Nat) (i : Fin (2*q+1)) : P q :=
  middle (slotX q i.val) (by unfold slotX last; (repeat' split) <;> omega)
    (by unfold slotX hole; (repeat' split) <;> omega)

def vertices (q : Nat) :=
  (List.finRange (last q+1)).map (rail q 0 (.inl rfl)) ++
  (List.finRange (last q+1)).map (rail q 2 (.inr rfl)) ++
  (List.finRange (2*q+1)).map (slot q)

theorem order (q : Nat) : (vertices q).length = 6*q + 7 := by
  simp only [vertices,List.length_append,List.length_map,List.length_finRange,last]
  omega

theorem all_vertices (v : P q) : v ∈ vertices q := by
  have bx := v.bx
  have byy := v.byy
  simp only [vertices,List.mem_append,List.mem_map]
  rcases Nat.lt_trichotomy v.y 1 with h|h|h
  · exact .inl (.inl ⟨⟨v.x,by omega⟩,List.mem_finRange _,ext rfl (by simp [rail,outside]; omega)⟩)
  · right
    have ok := v.ok h
    unfold hole at ok
    unfold last at bx
    let k : Nat := if v.x < q then v.x else if v.x=q+1 then q else v.x-2
    have hk : k < 2*q+1 := by unfold k; (repeat' split) <;> omega
    refine ⟨⟨k,hk⟩,List.mem_finRange _,ext ?_ h.symm⟩
    change slotX q k = v.x
    unfold slotX k
    (repeat' split) <;> omega
  · exact .inl (.inr ⟨⟨v.x,by omega⟩,List.mem_finRange _,ext rfl (by simp [rail,outside]; omega)⟩)

private theorem injectMap {V U : Type} {l : List V} {f : V → U}
    (hf : ∀ s t, f s = f t → s = t) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp hm
    exact h.1 ((hf s a eq) ▸ hs)

theorem once (q : Nat) : (vertices q).Nodup := by
  have ir (r : Nat) (hr : r=0 ∨ r=2) (s t : Fin (last q+1))
      (h : rail q r hr s = rail q r hr t) : s = t := Fin.ext (congrArg P.x h)
  have im (s t : Fin (2*q+1)) (h : slot q s = slot q t) : s = t := by
    have h1 : slotX q s.val = slotX q t.val := congrArg P.x h
    unfold slotX at h1
    apply Fin.ext; (repeat' split at h1) <;> omega
  unfold vertices
  rw [List.nodup_append,List.nodup_append]
  refine ⟨⟨injectMap (ir _ _) (List.nodup_finRange _),injectMap (ir _ _) (List.nodup_finRange _),?_⟩,
          injectMap im (List.nodup_finRange _),?_⟩
  · intro x hx y hy e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact (by decide : (0:Nat) ≠ 2) (congrArg P.y e)
  · intro x hx y hy e
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      exact (by decide : (0:Nat) ≠ 1) (congrArg P.y e)
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      exact (by decide : (2:Nat) ≠ 1) (congrArg P.y e)

def west (t : P q) : List (P q) :=
  if h : 0 < t.x ∧ t.y ≠ 1 then [⟨t.x-1,t.y,by have := t.bx; omega,t.byy,
    fun e => (h.2 e).elim⟩] else []

def east (t : P q) : List (P q) :=
  if h : t.x < last q ∧ t.y ≠ 1 then [⟨t.x+1,t.y,h.1,t.byy,
    fun e => (h.2 e).elim⟩] else []

def vert (t : P q) : List (P q) :=
  if t.y = 1 then [outside t.x 0 t.bx (.inl rfl),outside t.x 2 t.bx (.inr rfl)]
  else if h : ¬hole q t.x then [middle t.x t.bx h] else []

def near (t : P q) := west t ++ east t ++ vert t

theorem mem_west (t u : P q) :
    u ∈ west t ↔ u.x+1=t.x ∧ u.y=t.y ∧ t.y ≠ 1 := by
  unfold west
  split
  · simp only [List.mem_singleton]
    constructor
    · rintro rfl; simp; omega
    · intro h; exact ext (by simp; omega) h.2.1
  · simp; omega

theorem mem_east (t u : P q) :
    u ∈ east t ↔ t.x+1=u.x ∧ u.y=t.y ∧ t.y ≠ 1 := by
  unfold east
  split
  · simp only [List.mem_singleton]
    constructor
    · rintro rfl; simp_all
    · intro h; exact ext h.1.symm h.2.1
  · simp; have := u.bx; omega

theorem mem_vert (t u : P q) :
    u ∈ vert t ↔ u.x = t.x ∧ (u.y+1=t.y ∨ t.y+1=u.y) := by
  have byu := u.byy
  have byt := t.byy
  unfold vert
  split
  · rw [List.mem_cons,List.mem_singleton]
    constructor
    · rintro (rfl|rfl) <;> simp [outside] <;> omega
    · intro h
      by_cases z : u.y=0
      · exact .inl (ext h.1 z)
      · exact .inr (ext h.1 (by change u.y=2; omega))
  · split
    · simp only [List.mem_singleton]
      constructor
      · rintro rfl; simp [middle]; omega
      · intro h; exact ext h.1 (by change u.y=1; omega)
    · have ok := u.ok
      unfold hole at *
      simp; omega

theorem adjacency (t u : P q) :
    u ∈ near t ↔
    ((u.x+1=t.x ∨ t.x+1=u.x) ∧ u.y=t.y ∧ t.y ≠ 1) ∨
    (u.x=t.x ∧ (u.y+1=t.y ∨ t.y+1=u.y)) := by
  simp only [near,List.mem_append,mem_west,mem_east,mem_vert]
  omega

theorem nodup (t : P q) : (near t).Nodup := by
  rw [near,List.nodup_append,List.nodup_append]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · unfold west; split <;> simp
  · unfold east; split <;> simp
  · intro u hu v hv e
    subst v
    rw [mem_west] at hu
    rw [mem_east] at hv
    omega
  · unfold vert
    split
    · rw [List.nodup_cons]
      simp only [List.mem_singleton]
      exact ⟨fun e => (by decide : (0:Nat) ≠ 2) (congrArg P.y e),by simp⟩
    · split <;> simp
  · intro u hu v hv e
    subst v
    rw [List.mem_append,mem_west,mem_east] at hu
    rw [mem_vert] at hv
    omega

theorem simple (t : P q) : t ∉ near t := by rw [adjacency]; omega
theorem flip (t u : P q) : u ∈ near t ↔ t ∈ near u := by rw [adjacency,adjacency]; omega

theorem degree (t : P q) :
    (near t).length =
    (if t.y=1 then 2 else
      (if 0 < t.x then 1 else 0) + (if t.x < last q then 1 else 0) +
      (if hole q t.x then 0 else 1)) := by
  by_cases a : t.y = 1
  · simp [near,west,east,vert,a]
  · by_cases b : 0 < t.x <;> by_cases c : t.x < last q <;> by_cases d : hole q t.x <;>
      simp [near,west,east,vert,a,b,c,d]

theorem subcubic (t : P q) : (near t).length ≤ 3 := by
  rw [degree]; (repeat' split) <;> omega

end Geodesics.Ladder
