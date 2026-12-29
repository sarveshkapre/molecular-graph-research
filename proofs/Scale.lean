import Fast
namespace Geodesics.Slim
open Net Synthesis
set_option autoImplicit false
noncomputable section
variable (G : Net)

theorem diam (s t : G.V) : G.D s t < G.vertices.length := by
  have chain (n : Nat) (u : G.V) (e : G.D s u=n) :
      ∃ l : List G.V, l.Nodup ∧ l.length=n+1 ∧ ∀ v∈l, G.D s v≤n := by
    induction n generalizing u with
    | zero => exact ⟨[s],by simp,rfl,by simp [G.selfD]⟩
    | succ n ih =>
      have h : s≠u:=fun h => by have := (G.ok.zero s u).mpr h; omega
      obtain ⟨v,hv,m⟩ := Census.precursor G s u h
      obtain ⟨l,a,b,c⟩ := ih v (by have := G.ok.lip s u v hv;omega)
      have hx : u∉l := fun h => by have:=c u h;omega
      refine ⟨u::l,List.nodup_cons.mpr ⟨hx,a⟩,by simp [b],?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · omega
      · have := c w hw;omega
  obtain ⟨l,h,d,_⟩ := chain _ t rfl
  have c := (Census.card l G.vertices h G.ok.once (fun {_} _ => G.ok.all _)).1
  omega

theorem bound (small : G.Subcubic) (s t : G.V) : G.W s t ≤ 3^G.D s t := by
  suffices y : ∀ n u, G.D s u=n → G.W s u≤3^n from y _ _ rfl
  intro n
  induction n with
  | zero =>
    intro u h
    rw [← (G.ok.zero _ _).mp h,G.selfW,Nat.pow_zero]
    exact Nat.le_refl 1
  | succ n ih =>
    intro u h
    have total (l : List G.V) :
        (l.map fun v => step (G.D s v) (G.W s v) (n+1)).sum ≤ 3^n*l.length := by
      induction l with
      | nil => simp
      | cons w ws hy =>
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,step]
        split
        next z => have := ih w (by omega);omega
        next => rw [Nat.zero_add];exact Nat.le_trans hy (Nat.le_add_right _ _)
    rw [G.ok.flow,initial,h,if_neg (by omega),Nat.zero_add,incoming,h,Nat.pow_succ]
    exact Nat.le_trans (total _) (Nat.mul_le_mul_left _ (small u))

theorem present (small : G.Subcubic) (d q : Nat) (p : 0<G.cell d q) :
    q ≤ 3^d ∧ d < G.vertices.length := by
  have ok (l : List G.V) (a : (d,q)∈G.pairs l) : q ≤ 3^d ∧ d < G.vertices.length := by
    induction l with
    | nil => simp [pairs] at a
    | cons t l ih =>
      rw [pairs] at a
      rcases List.mem_append.mp a with a|a
      · obtain ⟨v,_,e⟩:=List.mem_map.mp a
        simp only [Prod.mk.injEq] at e
        rw [←e.1,←e.2]
        exact ⟨bound G small t v,diam G t v⟩
      · exact ih a
  rw [cell_is_count] at p
  let zs:=G.histogram.filter (fun p => p.1==d && (p.2:Int)==(q:Int))
  have length : 0<zs.length := by change 0 < (zs.length:Int) at p;omega
  have f : zs[0]∈zs := List.getElem_mem length
  obtain ⟨v,t⟩:=List.mem_filter.mp f
  simp only [Bool.and_eq_true,beq_iff_eq,Int.ofNat_inj] at t
  have e : zs[0]=(d,q) := Prod.ext t.1 t.2
  rw [e] at v
  exact ok _ v

/-- Matching orders of growth in both parameters. -/
theorem resources (H : Net) (d q c : Nat) (pos : 0<c)
    (small : G.Subcubic) (h : G.cell d q-H.cell d q = c) :
    2*c+G.vertices.length ≤ G.vertices.length*G.vertices.length ∧
    q ≤ 3^d ∧ d < G.vertices.length := by
  have z : 0 ≤ H.cell d q := by rw [cell_is_count];omega
  exact ⟨Parity.volume G H d q c h,present G small d q (by omega)⟩

end
end Geodesics.Slim
