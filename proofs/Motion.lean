import Route
namespace Geodesics.Net
set_option autoImplicit false

/- Pointwise strengthening of Net.invariant for an automorphism. -/
private theorem sum_perm_nat {l r : List Nat} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [List.sum_cons,ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans h g a b => exact a.trans b


theorem action (G : Net) (f : G.V → G.V) (back : ∀ t, f (f t)=t)
    (adj : ∀ s t, t∈G.near s ↔ f t∈G.near (f s)) (e : Nat) (x : Int) :
    (∀ s, G.row s e x = G.row (f s) e x) ∧
    (∀ s t, G.weight s t e x = G.weight (f s) (f t) e x) := by
  have inj (s t : G.V) (h : f s=f t) : s=t := by
    rw [← back s,← back t,h]
  have sur (s : G.V) : ∃ t, f t=s := ⟨f s,back s⟩
  have verts : (G.vertices.map f).Perm G.vertices := by
    apply (List.perm_ext_iff_of_nodup (Census.nodup_map inj G.ok.once) G.ok.once).2
    intro v
    obtain ⟨t,rfl⟩ := sur v
    exact iff_of_true (List.mem_map.mpr ⟨t,G.ok.all _,rfl⟩) (G.ok.all _)
  have nb (s : G.V) : ((G.near s).map f).Perm (G.near (f s)) := by
    apply (List.perm_ext_iff_of_nodup (Census.nodup_map inj (G.ok.simple _)) (G.ok.simple _)).2
    intro v
    obtain ⟨t,rfl⟩ := sur v
    constructor
    · intro hm
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp hm
      exact (adj s t).1 ((inj _ _ eq) ▸ hu)
    · intro hm
      exact List.mem_map.mpr ⟨t,(adj _ _).2 hm,rfl⟩
  have walk (s t : G.V) (n : Nat) : G.walks s t n = G.walks (f s) (f t) n := by
    induction n generalizing t with
    | zero =>
      by_cases h : s = t
      · simp [walks,h]
      · have ne : f s ≠ f t := fun h' => h (inj _ _ h')
        simp [walks,h,ne]
    | succ n ih =>
      rw [walks,walks]
      have hp := sum_perm_nat ((nb t).map (fun u => G.walks (f s) u n))
      rw [List.map_map] at hp
      rw [← hp]
      exact congrArg List.sum (List.map_congr_left (fun a _ => ih a))
  have eq (s t : G.V) : G.D s t = G.D (f s) (f t) := by
    rcases Nat.lt_trichotomy (G.D s t) (G.D (f s) (f t)) with l|h|r
    · have z := G.no_earlier _ _ _ l
      rw [← walk,G.first_count s t _ rfl] at z
      have := G.ok.pos s t
      omega
    · exact h
    · have z := G.no_earlier _ _ _ r
      rw [walk,G.first_count _ _ _ rfl] at z
      have := G.ok.pos (f s) (f t)
      omega
  have eqw (s t : G.V) : G.W s t = G.W (f s) (f t) := by
    rw [← G.first_count s t _ rfl,walk,eq,G.first_count _ _ _ rfl]
  have hr (s : G.V) : G.row s e x = G.row (f s) e x := by
    have hp := sum_perm (verts.map (fun u => G.weight (f s) u e x))
    rw [List.map_map] at hp
    rw [row,row,← hp]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    change G.weight s t e x = G.weight (f s) (f t) e x
    rw [weight,weight,eq s t,eqw s t]
  refine ⟨hr,?_⟩
  intro s t
  rw [weight,weight,eq s t,eqw s t]

end Geodesics.Net
