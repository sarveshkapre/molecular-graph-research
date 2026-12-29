import Bare
import Naph
namespace Geodesics.LocalRoutes
open Classical
set_option autoImplicit false
noncomputable section

/-- Unique geodesics up to distance two, at most two at distance
three. No assumption on greater distances, degrees or planarity. -/
structure Thin (G : Net) : Prop where
  alt : G.Alternating
  two : ∀ x y, G.D x y=2 → G.W x y=1
  three : ∀ x y, G.D x y=3 → G.W x y≤2

variable {V : Type}
private theorem pop {l : List V} {x : V} (h : x∈l) (f : V → Nat) :
    (l.map f).sum=f x+((l.erase x).map f).sum := by
  have q : ∀ {i j : List V}, i.Perm j → (i.map f).sum=(j.map f).sum := by
    intro i j w
    induction w with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
    | swap => simp only [List.map_cons,List.sum_cons];omega
    | trans _ _ ih jh => rw [ih,jh]
  rw [q (List.perm_cons_erase h),List.map_cons,List.sum_cons]

private theorem one {l : List V} {x : V} (h : x∈l) (f : V → Nat) :
    f x≤(l.map f).sum := by rw [pop h];omega

private theorem two {l : List V} {x y : V} (h : x∈l) (k : y∈l) (u : x≠y) (f : V → Nat) :
    f x+f y≤(l.map f).sum := by
  rw [pop h]
  have a:=one ((List.mem_erase_of_ne (Ne.symm u)).mpr k) f
  omega

private theorem three {l : List V} {x y z : V} (h : x∈l) (k : y∈l) (b : z∈l)
    (u : x≠y) (v : x≠z) (w : y≠z) (f : V → Nat) :
    f x+f y+f z≤(l.map f).sum := by
  rw [pop h]
  have a:=two ((List.mem_erase_of_ne (Ne.symm u)).mpr k)
    ((List.mem_erase_of_ne (Ne.symm v)).mpr b) w f
  omega

variable {G : Net} {x a b y c d e : G.V}
theorem adj (x y : G.V) :
    G.walks x y 1=if x∈G.near y then 1 else 0 := by
  rw [Net.walks]
  simp only [Net.walks]
  exact one_term _ (G.ok.simple y) x

theorem unit (h : x∈G.near y) : G.D x y=1 ∧ G.W x y=1 := by
  have ne : x≠y:=by intro e;subst y;exact G.ok.noLoops x h
  have n : G.D x y≠0:= fun t => ne ((G.ok.zero x y).mp t)
  have a:=G.ok.lip x y x h
  rw [G.selfD] at a
  have e : G.D x y=1:=by omega
  exact ⟨e,by rw [←G.first_count x y 1 e,adj,if_pos h]⟩

theorem dist2 (t : Thin G) (h : x∈G.near a) (k : a∈G.near b) (u : x≠b) :
    G.D x b=2 := by
  have z:=t.alt x b a k
  rw [(unit h).1] at z
  have a : G.D x b≠0:= fun t => u ((G.ok.zero x b).mp t)
  omega

theorem dist3 (t : Thin G) (h : x∈G.near a) (k : a∈G.near b) (w : b∈G.near y)
    (u : x≠b) (v : a≠y) : G.D x y=3 := by
  have h2:=dist2 t h k u
  have q:=t.alt x y b w
  rw [h2] at q
  apply Classical.byContradiction;intro bad
  have m : G.walks x y 1=G.W x y:=G.first_count x y 1 (by omega)
  have yb:=(G.ok.undirected y b).mp w
  have z:=two k yb v (fun i => G.walks x i 1)
  have z0:=G.first_count x b 2 h2
  rw [Net.walks,t.two _ _ h2] at z0
  rw [adj x a,if_pos h,m] at z
  have :=G.ok.pos x y
  omega

/-- Two distinct three-edge routes with different penultimate
vertices, followed by the same fourth edge to a third neighbor. -/
theorem fork (t : Thin G) (h : x∈G.near a) (k : a∈G.near b) (w : b∈G.near y)
    (l : x∈G.near c) (r : c∈G.near d) (s : d∈G.near y)
    (u : x≠b) (v : a≠y) (p : x≠d) (q : b≠d) :
    (G.D x y=3 ∧ G.W x y=2) ∧
    ∀ e∈G.near y, b≠e → d≠e → G.D x e=4 ∧ 2≤G.W x e := by
  have a1:=dist3 t h k w u v
  have l1:=G.first_count x b 2 (dist2 t h k u)
  have l2:=G.first_count x d 2 (dist2 t l r p)
  have p1:=G.ok.pos x b
  have p2:=G.ok.pos x d
  have w1:=G.first_count x y 3 a1
  have w2:=t.three x y a1
  have eq : G.W x y=2 := by
    have m:=two w s q (fun i => G.walks x i 2)
    rw [Net.walks] at w1;omega
  refine ⟨⟨a1,eq⟩,?_⟩
  intro e ey be de
  have ye:=(G.ok.undirected y e).mp ey
  have h4 : G.D x e=4 := by
    have z:=t.alt x y e ey
    apply Classical.byContradiction;intro bad
    have l3:=G.first_count x e 2 (by omega)
    have p3:=G.ok.pos x e
    have m:=three w s ey q be de (fun i => G.walks x i 2)
    rw [Net.walks] at w1;omega
  refine ⟨h4,?_⟩
  have m:=one ye (fun i => G.walks x i 3)
  have e1:=G.first_count x e 4 h4
  rw [Net.walks] at e1;omega
end
end Geodesics.LocalRoutes
