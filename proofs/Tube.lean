import Route

namespace Geodesics
open Net
set_option autoImplicit false
noncomputable section

/-- Ports have room for one additional edge each. -/
structure SectionPair where
  g : Net
  a : g.V
  b : g.V
  diff : a≠b
  small : g.Subcubic
  front : g.Free a
  back : g.Free b
  alt : g.Alternating

structure Tube extends SectionPair where
  bounded : ∀ v, g.D a v ≤ g.D a b

namespace Tube
def span (A : Tube) := A.g.D A.a A.b
def number (A : Tube) := A.g.W A.a A.b
def size (A : Tube) := A.g.vertices.length

theorem positive (A : Tube) : 0<A.span :=
  Nat.pos_of_ne_zero (fun h => A.diff ((A.g.ok.zero _ _).mp h))

open Sum
def cat (A B : Tube) : Tube where
  g := bridge A.g B.g A.b B.a
  a := inl A.a
  b := inr B.b
  diff := by simp
  small := subcubic_bridge _ _ _ _ A.small B.small A.back B.front
  front := free_next _ _ _ _ _ A.front A.diff.symm
  back := by
    unfold Free
    rw [right_degree,if_neg (fun e => B.diff ((B.g.ok.zero _ _).mp e)),Nat.add_zero]
    exact B.back
  alt := alternating_bridge _ _ _ _ A.alt B.alt
  bounded := by
    rintro (v|v)
    · change A.g.D A.a v ≤ A.g.D A.a A.b + 1 + B.g.D B.a B.b
      have := A.bounded v;omega
    · exact Nat.add_le_add_left (B.bounded v) (A.g.D A.a A.b + 1)

@[simp] theorem cat_span (A B : Tube) : (cat A B).span=A.span + 1 + B.span := rfl
@[simp] theorem cat_num (A B : Tube) : (cat A B).number=A.number * B.number := rfl
@[simp] theorem cat_size (A B : Tube) : (cat A B).size=A.size + B.size := vertex_count _ _ _ _

def line : Nat → Tube
  | 0 => {
      g := bridge dot dot 0 0
      a := inl 0
      b := inr 0
      diff := by simp
      small := subcubic_bridge _ _ _ _ dot_deg dot_deg Twig.bud.slot Twig.bud.slot
      front := by unfold Free;decide +kernel
      back := by unfold Free;decide +kernel
      alt := alternating_bridge _ _ _ _ dot_alt dot_alt
      bounded := by rintro (v|v) <;> rw [show v=0 from Subsingleton.elim _ _] <;> decide +kernel }
  | k+1 =>
    let T:=line k
    { g := bridge T.g dot T.b 0
      a := inl T.a
      b := inr 0
      diff := by simp
      small := subcubic_bridge _ _ _ _ T.small dot_deg T.back Twig.bud.slot
      front := free_next _ _ _ _ _ T.front T.diff.symm
      back := by
        unfold Free
        rw [right_degree];decide +kernel
      alt := alternating_bridge _ _ _ _ T.alt dot_alt
      bounded := by
        rintro (v|v)
        · change T.g.D T.a v ≤ T.g.D T.a T.b + 1 + dot.D 0 0
          have := T.bounded v;omega
        · rw [show v=0 from Subsingleton.elim _ _];exact Nat.le_refl _ }

theorem line_spec (k : Nat) :
    (line k).span=k+1 ∧ (line k).number=1 ∧ (line k).size=k+2 := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    rw [line]
    change (line k).span+1+0=k+1+1 ∧ (line k).number*1=1 ∧
      (bridge (line k).g dot (line k).b 0).vertices.length=k+1+2
    rw [vertex_count]
    change _ ∧ _ ∧ (line k).size+1=_
    rw [ih.1,ih.2.1,ih.2.2];simp
end Tube

inductive Port (α β : Type) where
  | source
  | sink
  | west (v : α)
  | east (v : β)

namespace Double
open Port
variable (A B : SectionPair)
abbrev V := Port A.g.V B.g.V

def arm {X : Type} (D : SectionPair) (f : D.g.V → X) (u v : X) (x : D.g.V) :=
  (D.g.near x).map f ++ link (D.g.D D.a x) u ++ link (D.g.D D.b x) v

def near : V A B → List (V A B)
  | source => [west A.a,east B.a]
  | sink => [west A.b,east B.b]
  | west x => arm A west source sink x
  | east y => arm B east source sink y

def vertices : List (V A B) :=
  source :: sink :: (A.g.vertices.map west ++ B.g.vertices.map east)

theorem order : (vertices A B).length=A.g.vertices.length + B.g.vertices.length + 2 := by
  simp [vertices]
theorem every (x : V A B) : x ∈ vertices A B := by
  cases x <;> simp [vertices,A.g.ok.all,B.g.ok.all]
theorem once : (vertices A B).Nodup := by
  have hx := Census.nodup_map (f:=west (β:=B.g.V)) (fun a b => west.inj)
    A.g.ok.once
  have hy := Census.nodup_map (f:=east (α:=A.g.V)) (fun a b => east.inj)
    B.g.ok.once
  simp [vertices,List.nodup_append,hx,hy]

theorem arm_degree {X : Type} (D : SectionPair) (f : D.g.V → X) (u v : X) (x : D.g.V) :
    (arm D f u v x).length≤3 := by
  simp only [arm,List.length_append,List.length_map,link]
  have x1:= D.g.ok.zero D.a x
  have x2:= D.g.ok.zero D.b x
  have u1:=D.front;have u2:=D.back
  unfold Free at u1 u2
  have u3:=D.small x
  split <;> split <;> simp only [List.length_cons,List.length_nil] <;> have :=D.diff <;> grind

theorem degree (x : V A B) : (near A B x).length≤3 := by
  cases x with
  | source | sink => exact (by change 2≤3;decide)
  | west v => exact arm_degree _ _ _ _ _
  | east v => exact arm_degree _ _ _ _ _

theorem arm_simple {X : Type} (D : SectionPair) (f : D.g.V → X) (u v : X) (x : D.g.V)
    (inj : Census.injective f) (nu : ∀ t, f t≠u) (nv : ∀ t, f t≠v) (ne : u≠v) :
    (arm D f u v x).Nodup := by
  have q := Census.nodup_map inj (D.g.ok.simple x)
  unfold arm link
  split <;> split <;> simp [List.nodup_append,q,nu,nv,ne]
theorem simple (v : V A B) : (near A B v).Nodup := by
  cases v with
  | source | sink => simp [near]
  | west x => exact arm_simple _ _ _ _ _ (fun a b => west.inj) (by simp) (by simp) (by simp)
  | east x => exact arm_simple _ _ _ _ _ (fun a b => east.inj) (by simp) (by simp) (by simp)

theorem no_loops (v : V A B) : v ∉ near A B v := by
  cases v <;> simp [near,arm,A.g.ok.noLoops,B.g.ok.noLoops]

theorem sym (v w : V A B) : w ∈ near A B v ↔ v ∈ near A B w := by
  cases v <;> cases w <;> simp [near,arm,A.g.ok.zero,B.g.ok.zero] <;>
    first | exact A.g.ok.undirected _ _ | exact B.g.ok.undirected _ _ | exact eq_comm

abbrev bare : Bare :=
  ⟨V A B,vertices A B,near A B,every A B,once A B,simple A B,no_loops A B,sym A B⟩
end Double
end
end Geodesics
