import Bare
namespace Geodesics
open Net
set_option autoImplicit false
noncomputable section

theorem spread (G : Net) (P : G.V → Prop) (v : G.V) (h : P v)
    (prop : ∀ s t, t∈G.near s → P s → P t) : ∀ u, P u := by
  have loop (n : Nat) (u : G.V) (e : G.D v u=n) : P u := by
    induction n using Nat.strongRecOn generalizing u with
    | ind n ih =>
      by_cases hv : v=u
      · exact hv ▸ h
      obtain ⟨y,m,d⟩:=Census.precursor G v u hv
      exact prop y u ((G.ok.undirected _ _).mp m) (ih _ (by omega : G.D v y<n) y rfl)
  exact fun u => loop _ u rfl

def Rapid {α : Type} (near : α → List α) (d : α → Nat) :=
  ∀ u v, v∈near u → d u = d v + 1 ∨ d v=d u + 1

theorem coloring (G : Net) (d : G.V → Nat) (r : Rapid G.near d) : G.Alternating := by
  intro s
  have parity : ∀ u, (G.D s u + d s)%2 = d u % 2 := by
    have loop (n : Nat) (u : G.V) (e : G.D s u=n) :
        (G.D s u + d s)%2=d u%2 := by
      induction n using Nat.strongRecOn generalizing u with
      | ind n ih =>
        by_cases he : s=u
        · subst u;rw [selfD,Nat.zero_add]
        obtain ⟨w,h,l⟩:=Census.precursor G s u he
        have t:=ih _ (show G.D s w<n by omega) w rfl
        have := G.ok.lip s u w h
        have := r u w h
        omega
    exact fun u => loop _ u rfl
  intro u v h
  have :=parity u
  have :=parity v
  have :=r u v h
  have :=G.ok.lip s u v h
  have :=G.ok.lip s v u ((G.ok.undirected _ _).mp h)
  omega

def incomingAt {α : Type} (near : α → List α) (d w : α → Nat) (v : α) :=
  ((near v).map fun t => step (d t) (w t) (d v)).sum

namespace Bare
structure Root (B : Bare) (s : B.V) (d w : B.V → Nat) : Prop where
  zero : ∀ v, d v=0 ↔ v=s
  lip : ∀ u v, v∈B.near u → d u ≤ d v+1
  pos : ∀ v, 0<w v
  flow : ∀ v, w v = initial (d v) + incomingAt B.near d w v
variable {B : Bare} {s : B.V} {d w : B.V → Nat}

theorem Root.connected (h : B.Root s d w) : B.Connected := by
  apply B.descend s d
  intro y ne
  apply Classical.byContradiction
  intro none
  have z (l : List B.V) (sub : l ⊆ B.near y) :
      (l.map fun t => step (d t) (w t) (d y)).sum=0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have hz : ¬d a<d y := fun u => none ⟨a,sub (by simp),u⟩
      rw [List.map_cons,List.sum_cons,step,if_neg (by omega),ih
        (fun {_} t => sub (List.mem_cons_of_mem a t))]
  have p:=h.pos y
  rw [h.flow,initial,if_neg (fun eq => ne ((h.zero _).mp eq)),incomingAt,
     z _ (fun {_} a => a)] at p
  omega
end Bare

/-- Lower bound by a distance potential. -/
theorem potential (G : Net) (s : G.V) (d : G.V → Nat) (zero : d s=0)
    (lip : ∀ u v, v∈G.near u → d u≤d v+1) : ∀ t, d t≤G.D s t := by
  have loop (n : Nat) (u : G.V) (e : G.D s u=n) : d u≤G.D s u := by
    induction n using Nat.strongRecOn generalizing u with
    | ind n ih =>
      by_cases a : s=u
      · subst u;omega
      obtain ⟨w,h,l⟩:=Census.precursor G s u a
      have := ih _ (show G.D s w<n by omega) w rfl
      have :=lip u w h
      omega
  exact fun t => loop _ t rfl

/-- Only predecessors of requested targets need accurate flow entries. -/
theorem localized (G : Net) (s : G.V) (d w : G.V → Nat) (P : G.V → Prop)
    (zero : ∀ v, d v=0 ↔ v=s) (lip : ∀ u v, v∈G.near u → d u≤d v+1)
    (pred : ∀ u, P u → ∀ v ∈ G.near u, d v + 1=d u → P v)
    (hw : ∀ u, P u → 0<w u)
    (flow : ∀ u, P u → w u = initial (d u)+incomingAt G.near d w u) :
    ∀ t, P t → G.D s t=d t ∧ G.W s t=w t := by
  have le := potential G s d ((zero s).mpr rfl) lip
  have loop (n : Nat) (u : G.V) (e : d u=n) (p : P u) :
      G.walks s u n=w u := by
    induction n generalizing u with
    | zero =>
      have eq:=(zero u).mp e
      subst u
      rw [walks,if_pos rfl,flow s p,initial,e,if_pos rfl,incomingAt,e]
      generalize G.near s=l
      induction l with
      | nil => rfl
      | cons t l ih =>
        rw [List.map_cons,List.sum_cons,step,if_neg (Nat.succ_ne_zero _),Nat.zero_add]
        exact ih
    | succ n ih =>
      rw [walks,flow u p,initial,e,if_neg (Nat.succ_ne_zero _),Nat.zero_add,incomingAt,e]
      apply congrArg List.sum
      apply List.map_congr_left
      intro v hv
      by_cases he : d v=n
      · rw [ih v he (pred u p v hv (by omega)),step,if_pos (by omega)]
      have :=lip u v hv
      have :=le v
      rw [G.no_earlier s v n (by omega),step,if_neg (by omega)]
  intro t pt
  have hit := loop _ t rfl pt
  have z : G.D s t=d t := by
    have lo:=le t
    by_cases ht : d t<G.D s t
    · have :=G.no_earlier _ _ _ ht;have :=hw t pt;omega
    omega
  exact ⟨z,(G.first_count _ _ _ z).symm.trans hit⟩

theorem Bare.Root.correct {B : Bare} {s : B.V} {d w : B.V → Nat} (h : B.Root s d w)
    (c : B.Connected) (t : B.V) :
    (B.net c).D s t = d t ∧ (B.net c).W s t=w t :=
  localized (B.net c) s d w (fun _ => True) h.zero h.lip (fun _ _ _ _ _ => trivial)
    (fun u _ => h.pos u) (fun u _ => h.flow u) t trivial
end
end Geodesics
