import Optimal
namespace Geodesics
set_option autoImplicit false
namespace Net

/-- Only vertices and adjacency are used to define isomorphism. -/
def Iso (G H : Net) := ∃ f : G.V → H.V,
    (∀ s t, f s = f t → s = t) ∧ (∀ u, ∃ t, f t = u) ∧
    (∀ s t, t ∈ G.near s ↔ f t ∈ H.near (f s))

private theorem map_nodup {V U : Type} {l : List V} {f : V → U}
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

theorem invariant {G H : Net} (iso : G.Iso H) (e : Nat) (x : Int) :
    G.total e x = H.total e x := by
  obtain ⟨f,inj,sur,adj⟩ := iso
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
  have walk (s t : G.V) (n : Nat) : G.walks s t n = H.walks (f s) (f t) n := by
    induction n generalizing t with
    | zero =>
      by_cases h : s = t
      · simp [walks,h]
      · have ne : f s ≠ f t := fun h' => h (inj _ _ h')
        simp [walks,h,ne]
    | succ n ih =>
      rw [walks,walks]
      have hp := sum_perm_nat ((nb t).map (fun u => H.walks (f s) u n))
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
  have hr (s : G.V) : G.row s e x = H.row (f s) e x := by
    have hp := sum_perm (verts.map (fun u => H.weight (f s) u e x))
    rw [List.map_map] at hp
    rw [row,row,← hp]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_def,weight,eq,eqw]
  have hp := sum_perm (verts.map (fun u => H.row u e x))
  rw [List.map_map] at hp
  rw [total,total,← hp]
  exact congrArg List.sum (List.map_congr_left (fun t _ => hr t))

end Net
theorem Device.distinct (n : Nat) : ¬(Device.high n).Iso (Device.low n) := by
  intro h
  have g := Net.invariant h (n+1) 1
  have := (Device.strict n).2 (n+1) (by omega)
  omega
end Geodesics
