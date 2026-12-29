import Cages

/-!
Coverage of small connected graphs by certified one-vertex extensions.
A shape is an adjacency list only. Fits is an induced embedding into G.
-/
namespace Geodesics.Census
open Net
set_option autoImplicit false

abbrev Shape (n : Nat) := Fin n → List (Fin n)
variable {n : Nat}
def injective {α β : Type} (f : α → β) := ∀ a b, f a = f b → a=b

theorem nodup_map {α β : Type} {f : α → β} (h : injective f) {xs : List α}
    (d : xs.Nodup) : (xs.map f).Nodup := by
  exact List.pairwise_map.mpr (List.Pairwise.imp (fun {a b} hn eq => hn (h a b eq)) d)

theorem card {α : Type} (s t : List α) (ds : s.Nodup) (dt : t.Nodup)
    (sub : s ⊆ t) : s.length ≤ t.length ∧ (t.length ≤ s.length → t ⊆ s) := by
  classical
  let p := fun x : α => decide (x ∈ s)
  have eq : s.Perm (t.filter p) := by
    apply (List.perm_ext_iff_of_nodup ds (List.Pairwise.filter p dt)).2
    intro a
    simp only [p,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨sub h,h⟩,And.right⟩
  have h:=eq.length_eq
  have le:= List.length_filter_le p t
  refine ⟨by omega,fun ht => ?_⟩
  have full : ∀ u : List α, (u.filter p).length=u.length → u.filter p = u := by
    intro u
    induction u with
    | nil => simp
    | cons x xs ih =>
      rw [List.filter_cons]
      split
      · simp only [List.length_cons,Nat.succ.injEq];intro e;rw [ih e]
      · have := List.length_filter_le p xs; simp only [List.length_cons];omega
  have f := full t (by omega)
  rw [f] at eq
  exact eq.symm.subset

def Fits (G : Net) (S : Shape n) :=
  ∃ f : Fin n → G.V, injective f ∧ (∀ i j, j ∈ S i ↔ f j ∈ G.near (f i))

theorem onto (G : Net) (f : Fin n → G.V) (h : injective f)
    (hn : G.vertices.length=n) (x : G.V) : ∃ i, f i=x := by
  let l := (List.finRange n).map f
  have r := card l G.vertices (nodup_map h (List.nodup_finRange n)) G.ok.once
    (fun {_} _ => G.ok.all _)
  have hl : l.length=n := by simp [l]
  obtain ⟨i,_,e⟩ := List.mem_map.mp (r.2 (by omega) (G.ok.all x))
  exact ⟨_,e⟩

theorem precursor (G : Net) (s t : G.V) (ne : s ≠ t) :
    ∃ u ∈ G.near t, G.D s u < G.D s t := by
  apply Classical.byContradiction
  intro no
  have nz : G.D s t ≠ 0 := fun h => ne ((G.ok.zero _ _).mp h)
  have hz (l : List G.V) (h : l ⊆ G.near t) :
      (l.map (fun v => step (G.D s v) (G.W s v) (G.D s t))).sum=0 := by
    induction l with
    | nil => rfl
    | cons y l ih =>
      have hd : ¬G.D s y < G.D s t := fun hy => no ⟨y,h (by simp),hy⟩
      rw [List.map_cons,List.sum_cons,ih (fun {_} z => h (List.mem_cons_of_mem y z))]
      simp [step,show G.D s y+1 ≠ G.D s t by omega]
  have h:=G.ok.flow s t
  rw [initial,if_neg nz,incoming,hz (G.near t) (fun {_} u => u)] at h
  have :=G.ok.pos s t
  omega

theorem extend_exists (G : Net) (pos : 0<n) (f : Fin n → G.V) (hinj : injective f)
    (less : n<G.vertices.length) :
    ∃ v : G.V, (∀ i, f i ≠ v) ∧ ∃ j, f j ∈ G.near v := by
  classical
  apply Classical.byContradiction
  intro hn
  let s := f ⟨0,pos⟩
  have reaches (m : Nat) (x : G.V) (hx : G.D s x = m) : ∃ i, f i=x := by
    induction m using Nat.strongRecOn generalizing x with
    | ind m ih =>
      by_cases eq : s=x
      · exact ⟨_,eq⟩
      obtain ⟨y,h,lt⟩ := precursor G s x eq
      obtain ⟨j,rfl⟩ := ih _ (by omega : G.D s y < m) y rfl
      apply Classical.byContradiction
      intro miss
      exact hn ⟨x,fun i e => miss ⟨i,e⟩,j,h⟩
  have sub : G.vertices ⊆ (List.finRange n).map f := by
    intro t _
    obtain ⟨j,h⟩ := reaches _ t rfl
    exact List.mem_map.mpr ⟨_,List.mem_finRange j,h⟩
  have t:=(card _ _ G.ok.once (nodup_map hinj (List.nodup_finRange n)) sub).1
  rw [List.length_map,List.length_finRange] at t
  omega

def slots (S : Shape n) := (List.finRange n).filter (fun i => decide ((S i).length<3))
def choices {α : Type} : List α → List (List α)
  | [] => [[]]
  | i::xs => choices xs ++ (choices xs).map (i::·)
def moves (S : Shape n) :=
  (choices (slots S)).filter (fun l => decide (0<l.length ∧ l.length≤3))

theorem can_choose {α : Type} (p : α → Bool) (l : List α) : l.filter p ∈ choices l := by
  induction l with
  | nil => simp [choices]
  | cons a l ih =>
    rw [choices,List.filter_cons,List.mem_append]
    split
    · exact .inr (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact .inl ih

def grow (S : Shape n) (l : List (Fin n)) : Shape (n+1) :=
  Fin.cases (l.map Fin.succ) (fun i => if i∈l then 0::(S i).map Fin.succ else (S i).map Fin.succ)

theorem extend (G : Net) (bound : G.Subcubic) (pos : 0<n) (less : n<G.vertices.length)
    (S : Shape n) (simple : ∀ i, (S i).Nodup) (h : Fits G S) :
    ∃ l ∈ moves S, Fits G (grow S l) := by
  classical
  obtain ⟨f,inj,adj⟩:=h
  obtain ⟨v,miss,j,hit⟩ := extend_exists G pos f inj less
  let p := fun i => decide (f i ∈ G.near v)
  let l := (slots S).filter p
  have exactList (i : Fin n) : i ∈ l ↔ f i ∈ G.near v := by
    simp only [l,p,List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun hi => ⟨?_,hi⟩⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange i,decide_eq_true ?_⟩
    have nd : (v::(S i).map f).Nodup := by
      apply List.nodup_cons.mpr
      refine ⟨?_,nodup_map inj (simple i)⟩
      intro e;obtain ⟨k,_,hk⟩:=List.mem_map.mp e;exact miss k hk
    have sub : v::(S i).map f ⊆ G.near (f i) := by
      intro y hy
      rcases List.mem_cons.mp hy with e|m
      · subst y;exact (G.ok.undirected _ _).mp hi
      obtain ⟨k,hk,rfl⟩:=List.mem_map.mp m
      exact (adj _ _).mp hk
    have le:=(card _ _ nd (G.ok.simple _) sub).1
    rw [List.length_cons,List.length_map] at le
    have :=bound (f i)
    omega
  have len : 0<l.length ∧ l.length≤3 := by
    have nd : l.Nodup := List.Pairwise.filter p (List.Pairwise.filter _ (List.nodup_finRange _))
    have sub : l.map f ⊆ G.near v := by
      intro y hy
      obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hy
      exact (exactList _).mp hk
    have le:=(card _ _ (nodup_map inj nd) (G.ok.simple _) sub).1
    rw [List.length_map] at le
    exact ⟨List.length_pos_of_mem ((exactList j).mpr hit),Nat.le_trans le (bound v)⟩
  refine ⟨l,List.mem_filter.mpr ⟨can_choose p _,decide_eq_true len⟩,Fin.cases v f,?_,?_⟩
  · intro i k
    cases i using Fin.cases <;> cases k using Fin.cases <;> simp
    · exact fun h => False.elim (miss _ h.symm)
    · exact fun h => False.elim (miss _ h)
    · exact inj _ _
  intro i k
  cases i using Fin.cases with
  | zero =>
    cases k using Fin.cases with
    | zero => simp [grow,Fin.succ_ne_zero,G.ok.noLoops]
    | succ k => simp [grow,exactList]
  | succ i =>
    cases k using Fin.cases with
    | zero =>
      have h := G.ok.undirected (f i) v
      by_cases b : i ∈ l <;> simp [grow,Fin.succ_ne_zero,b,h,← exactList]
    | succ k => by_cases b : i ∈ l <;> simp [grow,Fin.succ_ne_zero,b,adj]

theorem inj_of_nodup {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) :
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a=b := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    intro a ha b hb e
    rcases List.mem_cons.mp ha with rfl|m <;> rcases List.mem_cons.mp hb with e'|v
    · exact e'.symm
    · exact False.elim (h.1 (List.mem_map.mpr ⟨b,v,e.symm⟩))
    · subst b;exact False.elim (h.1 (List.mem_map.mpr ⟨a,m,e⟩))
    · exact ih h.2 a m b v e

def substitute (S T : Shape n) (p : Fin n → Fin n) : Prop :=
  ((List.finRange n).map p).Nodup ∧ ∀ i, ((S i).map p).Perm (T (p i))

instance check_substitute (S T : Shape n) (p : Fin n → Fin n) :
    Decidable (substitute S T p) := by
  unfold substitute
  infer_instance

theorem compose (G : Net) (S T : Shape n) (p : Fin n → Fin n)
    (hp : substitute S T p) (h : Fits G T) : Fits G S := by
  obtain ⟨f,inj,adj⟩ := h
  have ip : injective p := fun a b => inj_of_nodup hp.1 a (List.mem_finRange _) b (List.mem_finRange _)
  refine ⟨f ∘ p,fun a b e => ip a b (inj _ _ e),?_⟩
  intro i j
  simp only [Function.comp_apply,← adj,← (hp.2 i).mem_iff]
  constructor
  · exact List.mem_map_of_mem
  intro hej
  obtain ⟨u,hu,hp'⟩:=List.mem_map.mp hej
  exact (ip u j hp') ▸ hu

end Geodesics.Census
