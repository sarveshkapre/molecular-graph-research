import Edges
namespace Geodesics.Ladder
set_option autoImplicit false

def horizontal (q i j c : Nat) :=
  (if 0 < j then step (span i (j-1)+c) 1 (span i j+c) else 0) +
  (if j < last q then step (span i (j+1)+c) 1 (span i j+c) else 0)

theorem straight (q i j c : Nat) (hi : i ≤ last q) :
    horizontal q i j c = if i = j then 0 else 1 := by
  unfold horizontal step span
  (repeat' split) <;> omega

theorem enter_mid (q i j a : Nat) (ha : a ≤ 2) (ok : ¬hole q j) :
    w q i a j 1 = initial (d q i a j 1) +
      (enters q i a (d q i a j 1) j 0 + enters q i a (d q i a j 1) j 2) := by
  have e : ¬(i=j ∧ hole q i) := by rintro ⟨rfl,h⟩; exact ok h
  rcases Nat.lt_trichotomy a 1 with h|h|h
  · have := show a = 0 by omega
    subst a
    simp [enters,d,w,crossD,e,step,initial]
  · subst a
    by_cases i0 : i=j <;> simp [enters,d,w,step,initial,i0]
  · have := show a = 2 by omega
    subst a
    simp [enters,d,w,crossD,e,step,initial]

theorem from_mid (q i j : Nat) (hi : i ≤ last q) (ok : ¬hole q i) :
    1 = initial (span i j+1) + (horizontal q i j 1 +
        (if hole q j then 0 else enters q i 1 (span i j+1) j 1)) := by
  rw [straight q i j _ hi]
  by_cases h : i=j
  · subst j
    simp [enters,d,w,initial,step,ok,span]
  · simp [enters,d,initial,step,h] <;> omega

theorem within (q i j a : Nat) (hi : i ≤ last q) (h : a ≠ 1) :
    1 = initial (span i j) + (horizontal q i j 0 +
        (if hole q j then 0 else enters q i a (span i j) j 1)) := by
  rw [straight q i j _ hi]
  have z : enters q i a (span i j) j 1 = 0 := by
    simp [enters,d,h,step]; omega
  rw [z,ite_self,Nat.add_zero]
  unfold initial span
  (repeat' split) <;> omega

theorem enter_rail (q i a j b : Nat) (hq : 0 < q) (hi : i ≤ last q)
    (ok : a=1 → ¬hole q i) (hb : b ≠ 1) :
    w q i a j b = initial (d q i a j b) +
     ((if 0 < j then enters q i a (d q i a j b) (j-1) b else 0) +
      (if j < last q then enters q i a (d q i a j b) (j+1) b else 0) +
      (if hole q j then 0 else enters q i a (d q i a j b) j 1)) := by
  by_cases h : a=1
  · subst a
    have ht := from_mid q i j hi (ok rfl)
    simpa only [enters,w,d,hb,if_true,if_false,false_and,horizontal] using ht
  · by_cases h' : a=b
    · subst b
      have ht := within q i j a hi h
      simpa only [enters,w,d,h,if_true,if_false,or_true,horizontal,Nat.add_zero] using ht
    · have ht := across q i j hq hi
      simpa only [enters,w,d,h,hb,h',if_true,if_false,or_false,crossStep] using ht

abbrev source (q : Nat) : Raw := ⟨P q,vertices q,near,
  fun s t => d q s.x s.y t.x t.y,fun s t => w q s.x s.y t.x t.y⟩

variable {q : Nat}

theorem west_step (s t : P q) (r : Nat) (ht : t.y ≠ 1) :
    ((west t).map (fun u => enters q s.x s.y r u.x u.y)).sum =
      if 0 < t.x then enters q s.x s.y r (t.x-1) t.y else 0 := by
  by_cases h : 0 < t.x <;> simp [west,h,ht]

theorem east_step (s t : P q) (r : Nat) (ht : t.y ≠ 1) :
    ((east t).map (fun u => enters q s.x s.y r u.x u.y)).sum =
      if t.x < last q then enters q s.x s.y r (t.x+1) t.y else 0 := by
  by_cases h : t.x < last q <;> simp [east,h,ht]

theorem vert_step (s t : P q) (r : Nat) (ht : t.y ≠ 1) :
    ((vert t).map (fun u => enters q s.x s.y r u.x u.y)).sum =
      if hole q t.x then 0 else enters q s.x s.y r t.x 1 := by
  by_cases h : hole q t.x <;> simp [vert,h,ht,middle]

theorem local_flow (hq : 0 < q) (s t : P q) :
    (source q).W s t = initial ((source q).D s t) + incoming (source q) s t := by
  change w q s.x s.y t.x t.y = initial (d q s.x s.y t.x t.y) +
    ((near t).map (fun u => enters q s.x s.y (d q s.x s.y t.x t.y) u.x u.y)).sum
  by_cases ht : t.y=1
  · simp only [ht,near,west,east,vert,ne_eq,not_true_eq_false,and_false,dite_false,
      if_true,List.nil_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,outside]
    exact enter_mid q s.x t.x s.y s.byy (t.ok ht)
  · rw [near,List.map_append,List.map_append,List.sum_append,List.sum_append,
        west_step _ _ _ ht,east_step _ _ _ ht,vert_step _ _ _ ht]
    exact enter_rail q _ _ _ _ hq s.bx s.ok ht

theorem valid (hq : 0 < q) : Valid (source q) where
  all := all_vertices
  once := once q
  simple := nodup
  noLoops := simple
  undirected := flip
  zero := by
    intro s t
    refine (d_zero q s.x s.y t.x t.y).trans ?_
    exact ⟨fun h => ext h.1 h.2,fun h => by subst t; exact ⟨rfl,rfl⟩⟩
  symD := fun _ _ => d_sym ..
  symW := fun _ _ => w_sym ..
  pos := fun _ _ => w_pos ..
  lip := by
    intro s t u h
    have e := adjacent_step s t u h
    unfold diff at e
    change d q s.x s.y t.x t.y ≤ d q s.x s.y u.x u.y + 1
    omega
  flow := local_flow hq

abbrev net (q : Nat) (h : 0 < q) : Net := ⟨source q,valid h⟩

theorem alt (h : 0 < q) : (net q h).Alternating := by
  intro s t u hu
  exact Or.symm (Or.imp Eq.symm Eq.symm (adjacent_step s t u hu))

end Geodesics.Ladder
