import Bars
namespace Geodesics.Spectral
open Lean.Grind
set_option autoImplicit false
variable {V U R : Type} [CommRing R]
variable {G H : Net} {f : G.V → H.V}

structure Rename (G H : Net) (f : G.V → H.V) : Prop where
  inj : ∀ s t, f s=f t → s=t
  verts : (G.vertices.map f).Perm H.vertices
  neighbors : ∀ s, ((G.near s).map f).Perm (H.near (f s))

private theorem map_nodup {l : List V} {f : V → U}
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

private theorem sum_perm_nat {l r : List Nat} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [List.sum_cons,ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans h g a b => exact a.trans b


theorem rename_of_iso (i : G.Iso H) : ∃ t, Rename G H t := by
  obtain ⟨f,inj,sur,adj⟩:=i
  have verts : (G.vertices.map f).Perm H.vertices := by
    apply (List.perm_ext_iff_of_nodup (map_nodup inj G.ok.once) H.ok.once).2
    intro v
    obtain ⟨t,rfl⟩ := sur v
    exact iff_of_true (List.mem_map.mpr ⟨t,G.ok.all _,rfl⟩) (H.ok.all _)
  have nb (s : G.V) : ((G.near s).map f).Perm (H.near (f s)) := by
    apply (List.perm_ext_iff_of_nodup (map_nodup inj (G.ok.simple _)) (H.ok.simple _)).2
    intro v
    obtain ⟨t,rfl⟩ := sur v
    constructor
    · intro hm
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp hm
      exact (adj s t).1 ((inj _ _ eq) ▸ hu)
    · intro hm
      exact List.mem_map.mpr ⟨t,(adj _ _).2 hm,rfl⟩

  exact ⟨f,inj,verts,nb⟩

theorem Rename.geometry (m : Rename G H f) (u v : G.V) :
    G.D u v=H.D (f u) (f v) ∧ G.W u v=H.W (f u) (f v) := by
  have walk (s t : G.V) (n : Nat) : G.walks s t n = H.walks (f s) (f t) n := by
    induction n generalizing t with
    | zero =>
      by_cases h : s = t
      · simp [Net.walks,h]
      · have ne : f s ≠ f t := fun h' => h (m.inj _ _ h')
        simp [Net.walks,h,ne]
    | succ n ih =>
      rw [Net.walks,Net.walks]
      have hp := sum_perm_nat ((m.neighbors t).map (fun u => H.walks (f s) u n))
      rw [List.map_map] at hp
      rw [← hp]
      exact congrArg List.sum (List.map_congr_left (fun a _ => ih a))
  have eq (s t : G.V) : G.D s t = H.D (f s) (f t) := by
    rcases Nat.lt_trichotomy (G.D s t) (H.D (f s) (f t)) with l|h|r
    · have z := H.no_earlier _ _ _ l
      rw [← walk,G.first_count s t _ rfl] at z
      have := G.ok.pos s t
      omega
    · exact h
    · have z := G.no_earlier _ _ _ r
      rw [walk,H.first_count _ _ _ rfl] at z
      have := H.ok.pos (f s) (f t)
      omega
  have eqw (s t : G.V) : G.W s t = H.W (f s) (f t) := by
    rw [← G.first_count s t _ rfl,walk,eq,H.first_count _ _ _ rfl]

  exact ⟨eq u v,eqw u v⟩

def environment (G : Net) (x : G.V) : Nat :=
  4*(G.near x).length+((G.near x).filter fun y => (G.near y).length==3).length

theorem Rename.degree (m : Rename G H f) (x : G.V) :
    (G.near x).length=(H.near (f x)).length := by
  have a:=(m.neighbors x).length_eq
  rw [List.length_map] at a
  exact a

theorem Rename.env (m : Rename G H f) (x : G.V) :
    environment G x=environment H (f x) := by
  have hp:=((m.neighbors x).filter (fun y => (H.near y).length==3)).length_eq
  rw [List.filter_map,List.length_map] at hp
  unfold environment
  rw [m.degree,←hp]
  simp only [Function.comp_def,m.degree]

structure Bin where
  left : Nat
  right : Nat
  d : Nat
  q : Nat
deriving DecidableEq, Repr

/-- eta is an endpoint type. Choose degree, environment or a constant.
A readout can observe all four coordinates or marginalize over any of them. -/
def key (G : Net) (eta : G.V → Nat) (x y : G.V) : Bin :=
  ⟨min (eta x) (eta y),max (eta x) (eta y),G.D x y,G.W x y⟩

def obs (G : Net) (eta : G.V → Nat) (w : G.V → R) (readout : Bin → R) : R :=
  pairs (fun x y => (w x*w y)*readout (key G eta x y)) G.vertices

theorem natural (m : Rename G H f) (eta : G.V → Nat) (theta : H.V → Nat)
    (w : G.V → R) (v : H.V → R) (readout : Bin → R)
    (types : ∀ x, eta x=theta (f x)) (weights : ∀ x, w x=v (f x)) :
    obs G eta w readout = obs H theta v readout := by
  let t:=fun x y => (v x*v y)*readout (key H theta x y)
  have sym : ∀ x y, t x y=t y x := by
    intro x y;unfold t key
    rw [CommSemiring.mul_comm (v x),Nat.min_comm,Nat.max_comm,H.ok.symD x y,H.ok.symW x y]
  change _ = pairs t H.vertices
  rw [←reorder m.verts _ sym,carry,obs]
  apply congrArg (fun a => pairs a G.vertices)
  funext x y
  unfold t key
  rw [weights,weights,types,types,(m.geometry x y).1,(m.geometry x y).2]

theorem pool (G : Net) (eta : G.V → Nat) (w : G.V → R) (p q : Bin → R) :
    obs G eta w (fun u => p u+q u)=obs G eta w p+obs G eta w q := by
  unfold obs
  rw [←combine]
  simp only [Semiring.left_distrib]

theorem all_pairs (G : Net) (eta : G.V → Nat) (w : G.V → R) :
    2*obs G eta w (fun _ => 1)+add G.vertices (fun x => w x*w x)=
      add G.vertices w*add G.vertices w := by
  unfold obs
  simp only [Semiring.mul_one]
  exact mass _ _
end Geodesics.Spectral
