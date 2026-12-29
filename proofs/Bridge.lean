import Networks

namespace Geodesics
set_option autoImplicit false

private theorem nodup_inject {V U : Type} {l : List V} {f : V → U}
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

private theorem factor {V : Type} (l : List V) (f : V → Nat) (r : Nat) :
    (l.map fun t => r * f t).sum = r * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

namespace Net
variable (A B : Net) (a : A.V) (b : B.V)

def link (d : Nat) {T : Type} (edge : T) : List T :=
  if d = 0 then [edge] else []

@[simp] theorem mem_link {V : Type} (x y : V) (d : Nat) :
    x ∈ link d y ↔ d = 0 ∧ x = y := by
  unfold link
  split <;> simp_all

abbrev raw : Raw where
  V := Sum A.V B.V
  vertices := A.vertices.map Sum.inl ++ B.vertices.map Sum.inr
  near := fun
    | .inl v => (A.near v).map Sum.inl ++ link (A.D a v) (.inr b)
    | .inr w => (B.near w).map Sum.inr ++ link (B.D b w) (.inl a)
  D := fun
    | .inl v, .inl w => A.D v w
    | .inr v, .inr w => B.D v w
    | .inl v, .inr w => A.D v a + 1 + B.D b w
    | .inr v, .inl w => B.D v b + 1 + A.D a w
  W := fun
    | .inl v, .inl w => A.W v w
    | .inr v, .inr w => B.W v w
    | .inl v, .inr w => A.W v a * B.W b w
    | .inr v, .inl w => B.W v b * A.W a w

private theorem flowOut (w d : Nat) (t : A.V) :
    w * A.W a t = initial (d+1 + A.D a t) +
    (((A.near t).map (fun u => step (d+1 + A.D a u) (w * A.W a u) (d+1 + A.D a t))).sum +
     (if A.D a t = 0 then step d w (d+1 + A.D a t) else 0)) := by
  have h (u : A.V) :
      step (d+1 + A.D a u) (w * A.W a u) (d+1 + A.D a t) =
      w * step (A.D a u) (A.W a u) (A.D a t) := by
    unfold step
    split <;> split <;> first | rfl | omega | exact (Nat.mul_zero w).symm
  have h0 : initial (d+1+A.D a t) = 0 := by unfold initial; split <;> omega
  simp only [h0,Nat.zero_add,h]
  rw [factor (A.near t) (fun u => step (A.D a u) (A.W a u) (A.D a t)) w]
  have hf := A.ok.flow a t
  unfold incoming at hf
  rw [hf,Nat.mul_add,Nat.add_comm]
  by_cases eq : A.D a t = 0 <;> simp [initial,step,eq]

private theorem flowIn (s t : A.V) :
    A.W s t = initial (A.D s t) +
      (incoming A.toRaw s t +
        (if A.D a t = 0 then step (A.D s a+1) (A.W s a) (A.D s t) else 0)) := by
  rw [A.ok.flow s t]
  by_cases eq : A.D a t = 0
  · have := (A.ok.zero a t).1 eq
    subst t
    simp [step,eq]; omega
  · simp [eq]

private theorem link_formula {V : Type} (d : Nat) (v : V) (f : V → Nat) :
    ((link d v).map f).sum = (if d = 0 then f v else 0) := by
  by_cases h : d = 0 <;> simp [link,h]

private theorem raw_flow (s t : (raw A B a b).V) :
    (raw A B a b).W s t = initial ((raw A B a b).D s t) + incoming (raw A B a b) s t := by
  cases s with
  | inl v =>
    cases t with
    | inl w =>
      simp only [incoming,raw,List.map_append,List.map_map,Function.comp_def,
        List.sum_append,link_formula,B.selfD,B.selfW,Nat.add_zero,Nat.mul_one]
      exact flowIn A a v w
    | inr w =>
      simp only [incoming,raw,List.map_append,List.map_map,Function.comp_def,List.sum_append,link_formula]
      exact flowOut B b (A.W v a) (A.D v a) w
  | inr v =>
    cases t with
    | inl w =>
      simp only [incoming,raw,List.map_append,List.map_map,Function.comp_def,List.sum_append,link_formula]
      exact flowOut A a (B.W v b) (B.D v b) w
    | inr w =>
      simp only [incoming,raw,List.map_append,List.map_map,Function.comp_def,
        List.sum_append,link_formula,A.selfD,A.selfW,Nat.add_zero,Nat.mul_one]
      exact flowIn B b v w

private theorem raw_lip (s t u : (raw A B a b).V) (h : u ∈ (raw A B a b).near t) :
    (raw A B a b).D s t ≤ (raw A B a b).D s u + 1 := by
  change Sum A.V B.V at s t u
  dsimp [raw] at h
  cases t <;> cases u <;> simp [A.ok.zero,B.ok.zero] at h
  · cases s <;> simp only
    · exact A.ok.lip _ _ _ h
    · have := A.ok.lip a _ _ h; omega
  · obtain ⟨rfl,rfl⟩ := h
    cases s <;> simp [A.selfD,B.selfD] <;> omega
  · obtain ⟨rfl,rfl⟩ := h
    cases s <;> simp [A.selfD,B.selfD] <;> omega
  · cases s <;> simp only
    · have := B.ok.lip b _ _ h; omega
    · exact B.ok.lip _ _ _ h

private theorem valid : Valid (raw A B a b) where
  all := by
    change ∀ v : Sum A.V B.V, v ∈ A.vertices.map Sum.inl ++ B.vertices.map Sum.inr
    intro v
    cases v <;> simp [A.ok.all,B.ok.all]
  once := by
    apply List.nodup_append.mpr
    refine ⟨nodup_inject (fun _ _ => Sum.inl.inj) A.ok.once,
      nodup_inject (fun _ _ => Sum.inr.inj) B.ok.once,?_⟩
    intro x hx y hy
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
    simp
  simple := by
    intro t
    cases t with
    | inl u =>
      apply List.nodup_append.mpr
      refine ⟨nodup_inject (fun _ _ => Sum.inl.inj) (A.ok.simple u),?_,?_⟩
      · unfold link; split <;> simp
      · intro x hx y hy
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨_,rfl⟩ := (mem_link ..).mp hy
        simp
    | inr u =>
      apply List.nodup_append.mpr
      refine ⟨nodup_inject (fun _ _ => Sum.inr.inj) (B.ok.simple u),?_,?_⟩
      · unfold link; split <;> simp
      · intro x hx y hy
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨_,rfl⟩ := (mem_link ..).mp hy
        simp
  noLoops := by
    dsimp [raw]
    intro t
    cases t <;> simp [A.ok.noLoops,B.ok.noLoops]
  undirected := by
    dsimp [raw]
    intro t u
    cases t <;> cases u <;> simp [A.ok.zero,B.ok.zero]
    · exact A.ok.undirected _ _
    · grind
    · grind
    · exact B.ok.undirected _ _
  zero := by
    intro s t
    cases s <;> cases t <;> simp [raw,A.ok.zero,B.ok.zero] <;> omega
  symD := by
    intro s t
    cases s <;> cases t <;> simp only
    · exact A.ok.symD _ _
    · rw [A.ok.symD _ a,B.ok.symD b _]; omega
    · rw [B.ok.symD _ b,A.ok.symD a _]; omega
    · exact B.ok.symD _ _
  symW := by
    intro s t
    cases s <;> cases t <;> simp only
    · exact A.ok.symW _ _
    · rw [A.ok.symW _ a,B.ok.symW b _,Nat.mul_comm]
    · rw [B.ok.symW _ b,A.ok.symW a _,Nat.mul_comm]
    · exact B.ok.symW _ _
  pos := by
    intro s t
    cases s <;> cases t <;> simp only
    · exact A.ok.pos _ _
    · exact Nat.mul_pos (A.ok.pos _ _) (B.ok.pos _ _)
    · exact Nat.mul_pos (B.ok.pos _ _) (A.ok.pos _ _)
    · exact B.ok.pos _ _
  lip := raw_lip A B a b
  flow := raw_flow A B a b

abbrev bridge : Net := ⟨raw A B a b, valid A B a b⟩

theorem alternating_bridge (aa : A.Alternating) (ab : B.Alternating) :
    (bridge A B a b).Alternating := by
  intro s t u h
  cases t <;> cases u <;> simp [bridge,A.ok.zero,B.ok.zero] at h
  · cases s <;> simp only
    · exact aa _ _ _ h
    · have := aa a _ _ h; omega
  · obtain ⟨rfl,rfl⟩ := h
    cases s <;> simp [A.selfD,B.selfD]
  · obtain ⟨rfl,rfl⟩ := h
    cases s <;> simp [A.selfD,B.selfD]
  · cases s <;> simp only
    · have := ab b _ _ h; omega
    · exact ab _ _ _ h

theorem left_degree (s : A.V) :
    ((bridge A B a b).near (Sum.inl s)).length =
    (A.near s).length + (if A.D a s = 0 then 1 else 0) := by
  by_cases eq : A.D a s = 0 <;> simp [bridge,link,eq]

theorem right_degree (s : B.V) :
    ((bridge A B a b).near (Sum.inr s)).length =
    (B.near s).length + (if B.D b s = 0 then 1 else 0) := by
  by_cases eq : B.D b s = 0 <;> simp [bridge,link,eq]

theorem subcubic_bridge (aa : A.Subcubic) (ab : B.Subcubic) (fa : A.Free a) (fb : B.Free b) :
    (bridge A B a b).Subcubic := by
  intro t
  cases t with
  | inl v =>
    rw [left_degree]
    split
    next h =>
      have := (A.ok.zero _ _).1 h
      subst v
      exact Nat.add_le_add_right fa 1
    next => exact aa _
  | inr v =>
    rw [right_degree]
    split
    next h =>
      have := (B.ok.zero _ _).1 h
      subst v
      exact Nat.add_le_add_right fb 1
    next => exact ab _

theorem vertex_count :
    (bridge A B a b).vertices.length = A.vertices.length + B.vertices.length := by
  simp [bridge]

end Net
end Geodesics
