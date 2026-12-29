import Precursors
/-! Honeycomb subgraphs via three integer coordinates and alternating
positive and negative unit steps. No orientation or origin is fixed.
Only distinct neighbors of one vertex must occupy distinct coordinates.
This allows the global chart to overlap. -/
namespace Geodesics.Honey
open Geodesics.LocalRoutes
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
noncomputable section

abbrev Ax := Fin 3
def step (i k : Ax) : Int := if k=i then 1 else 0
def path (a b c k : Ax) := step a k-step b k+step c k
def sign (s : Bool) : Int := if s then 1 else -1

structure Chart (G : Net) where
  u : G.V → Ax → Int
  local_inj : ∀ w x y, x∈G.near w → y∈G.near w → (∀ t, u x t=u y t) → x=y
  side : G.V → Bool
  edge : ∀ x y, x∈G.near y → side y=(!side x) ∧
    ∃ i : Ax, ∀ k, u y k=u x k+sign (side x)*step i k

variable {G : Net} {x y : G.V}

theorem length2 :
    ∀ a b c d : Ax, a≠b → (∀ k, step a k-step b k=step c k-step d k) → a=c := by
  decide +kernel

/-- Distinct last directions on two nonbacktracking three-edge paths
with the same displacement force a permutation of all three axes. -/
theorem turns :
    ∀ a b c i j k : Ax, a≠b → b≠c → i≠j → j≠k → c≠k →
      (∀ p, path a b c p=path i j k p) →
        a=k ∧ ∀ p, path a b c p=1 ∨ path a b c p= -1 := by
  decide +kernel

theorem opposite (a : Bool) : sign (!a)= -sign a := by cases a <;> decide
theorem cancel (a : Bool) {b c : Int} (h : sign a*b=sign a*c) : b=c := by
  cases a <;> simp [sign] at h <;> assumption

theorem parity (p : Chart G) (x y : G.V) :
    p.side y=p.side x ↔ G.D x y%2=0 := by
  generalize d:G.D x y=n
  induction n generalizing y with
  | zero =>
    have :=(G.ok.zero _ _).mp d
    subst y;simp
  | succ n ih =>
    obtain ⟨a,h,q⟩:=down d
    have k:=ih a q
    rw [(p.edge a y h).1]
    cases e:p.side a <;> cases f:p.side x <;> simp [e,f] at k ⊢ <;> omega

theorem alternating (p : Chart G) : G.Alternating := by
  intro s t u h
  have l:=G.ok.lip s t u h
  have r:=G.ok.lip s u t ((G.ok.undirected _ _).mp h)
  have a:=parity p s u
  have b:=parity p s t
  rw [(p.edge u t h).1] at b
  cases e:p.side u <;> cases f:p.side s <;> simp [e,f] at a b <;> omega

theorem two_step (p : Chart G) {w : G.V}
    (a : x∈G.near w) (b : w∈G.near y) (d : G.D x y=2) :
    ∃ i j : Ax, i≠j ∧
      (∀ k, p.u w k=p.u x k+sign (p.side x)*step i k) ∧
      (∀ k, p.u y k=p.u x k+sign (p.side x)*(step i k-step j k)) := by
  obtain ⟨q,i,h⟩:=p.edge _ _ a
  obtain ⟨_,j,r⟩:=p.edge _ _ b
  have eq (k : Ax) : p.u y k=p.u x k+sign (p.side x)*(step i k-step j k) := by
    rw [r,h,q,opposite];grind
  have ne : i≠j := by
    intro e
    have f : y=x:=p.local_inj w _ _ ((G.ok.undirected y w).mp b) a (fun k => by rw [eq,e];simp)
    subst y;rw [G.selfD] at d;omega
  exact ⟨i,j,ne,h,eq⟩

theorem unique (p : Chart G) (d : G.D x y=2) : G.W x y=1 := by
  have h:=G.ok.pos x y
  apply Classical.byContradiction
  intro no
  obtain ⟨a,b,u,v,g,k,t⟩:=pair_pred (n:=1) d (fun _ e => first_unit e) (by omega)
  obtain ⟨i,j,ij,ai,bi⟩:=two_step p (first g) u d
  obtain ⟨l,r,_,al,bl⟩:=two_step p (first k) v d
  have eq : i=l := by
    apply length2 i j l r ij
    intro m;apply cancel (p.side x)
    exact Int.add_left_cancel ((bi m).symm.trans (bl m))
  exact t (p.local_inj y a b u v fun m => by rw [ai,al,eq])

def Route (p : Chart G) (x y w : G.V) (a b c : Ax) : Prop :=
  a≠b ∧ b≠c ∧
  (∀ k, p.u y k=p.u w k+sign (p.side x)*step c k) ∧
  (∀ k, p.u y k=p.u x k+sign (p.side x)*path a b c k)

theorem route (p : Chart G) (d : G.D x y=3) {w : G.V} (wy : w∈G.near y)
    (wx : G.D x w=2) : ∃ a b c, Route p x y w a b c := by
  obtain ⟨v,h,hv⟩:=down (n:=1) wx
  obtain ⟨i,j,n,vi,wi⟩:=two_step p (first hv) h wx
  obtain ⟨_,c,r⟩:=p.edge _ _ wy
  have sw:=(parity p x w).mpr (by omega)
  simp only [sw] at r
  have eq (k : Ax) : p.u y k=p.u x k+sign (p.side x)*path i j c k := by
    rw [r,wi];unfold path;grind
  have ne : j≠c := by
    intro e
    have s : y=v := by
      apply p.local_inj w y v ((G.ok.undirected y w).mp wy) h;intro k
      rw [eq,vi,e];unfold path;simp
    rw [s,hv] at d;contradiction
  exact ⟨i,j,c,n,ne,r,eq⟩

theorem forked {p : Chart G} {w v : G.V} {a b c i j k : Ax}
    (u : Route p x y w a b c) (t : Route p x y v i j k) (ne : w≠v)
    (wy : w∈G.near y) (vy : v∈G.near y) :
    c≠k ∧ a=k ∧ ∀ m, path a b c m=1 ∨ path a b c m= -1 := by
  obtain ⟨a1,b1,h,q⟩:=u
  obtain ⟨i1,j1,r,s⟩:=t
  have e : c≠k := by
    intro z
    apply ne;apply p.local_inj y w v wy vy;intro m
    rw [z] at h
    have z0:=(h m).symm.trans (r m)
    omega
  refine ⟨e,turns _ _ _ _ _ _ a1 b1 i1 j1 e ?_⟩
  intro m
  apply cancel (p.side x)
  exact Int.add_left_cancel ((q m).symm.trans (s m))

theorem thin (p : Chart G) : Thin G := by
  refine ⟨alternating p,fun _ _ => unique p,?_⟩
  intro x y d
  apply Classical.byContradiction;intro no
  obtain ⟨a,b,c,e,f,g,i,j,k,ab,bc,ac'⟩:=triple_pred (n:=2) d (fun _ e => unique p e) (by omega)
  obtain ⟨_,_,_,q⟩:=route p d e i
  obtain ⟨_,_,_,r⟩:=route p d f j
  obtain ⟨_,_,_,s⟩:=route p d g k
  have u:=(forked r q (Ne.symm ab) f e).2.1
  have v:=(forked r s bc f g).2.1
  have ac:= (forked q s ac' e g).1
  exact ac (u.symm.trans v)

end
end Geodesics.Honey
