import HexSeam
/-! Closure of one-cell arithmetic under arbitrary free-edge joins, including branching. -/
namespace Geodesics.Hex.Paths
open Edge
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

variable {E F : Edge} (J : Join E F) (p : Port E) (q : Port F)
theorem passage (a : E.Free) (b : F.Free) (l : Law E.g) (r : Law F.g)
    (z : Ray) (h : Live z) :
    (run F.g F.u F.v q.x q.y ∘ run E.g p.x p.y E.u E.v) z =
      run J.net (J.i p.x) (J.i p.y) (J.j q.x) (J.j q.y) z := by
  have w:=(l.two _ _ _ _ (openEdge a) (openPort p) (sepPort p)).rev
  have gate (y : F.g.V) : cross (run E.g p.x p.y E.u E.v z) (F.ray y) =
      cross z (read J.net (J.i p.x) (J.i p.y) (J.j y)) := by
    rw [readFar J p y]
    exact w.dual h (r.ray _ _ (openEdge b) y)
  have one:=gate q.x
  have two:=gate q.y
  have A:=congrArg Prod.fst one
  have B:=congrArg Prod.snd one
  exact Prod.ext A (Prod.ext B two)

theorem farDual (a : E.Free) (b : F.Free) (l : Law E.g) (r : Law F.g) :
    Dual (run J.net (J.i p.x) (J.i p.y) (J.j q.x) (J.j q.y))
      (run J.net (J.j q.x) (J.j q.y) (J.i p.x) (J.i p.y)) := by
  have x:=(l.two _ _ _ _ (openEdge a) (openPort p) (sepPort p)).rev
  have y:=r.two _ _ _ _ (openEdge b) (openPort q) (sepPort q)
  exact (x.comp y).congr (passage J p q a b l r) (passage J.swap q p b a r l)

theorem nearDual (t : Port E) (l : Law E.g)
    (s : Apart (J.i p.x) (J.i p.y) (J.i t.x) (J.i t.y)) :
    Dual (run J.net (J.i p.x) (J.i p.y) (J.i t.x) (J.i t.y))
      (run J.net (J.i t.x) (J.i t.y) (J.i p.x) (J.i p.y)) := by
  have a : Apart p.x p.y t.x t.y :=
    ⟨⟨fun e => s.1.1 (congrArg _ e),fun e => s.1.2 (congrArg _ e)⟩,
      fun e => s.2.1 (congrArg _ e),fun e => s.2.2 (congrArg _ e)⟩
  have eq (x : Port E) (y : E.g.V) :
      read J.net (J.i x.x) (J.i x.y) (J.i y)=read E.g x.x x.y y := x.moveOld J y
  simp only [run,eq p,eq t]
  exact l.two _ _ _ _ (openPort p) (openPort t) a

theorem newRay (a : E.Free) (b : F.Free) (l : Law E.g) (r : Law F.g)
    (x : J.net.V) : Live (read J.net (J.i p.x) (J.i p.y) x) := by
  rcases J.cover x with ⟨z,rfl⟩|⟨z,rfl⟩
  · have eq : read J.net (J.i p.x) (J.i p.y) (J.i z)=read E.g p.x p.y z := p.moveOld J z
    rw [eq];exact l.ray _ _ (openPort p) _
  · rw [readFar J p z]
    exact (l.two _ _ _ _ (openEdge a) (openPort p) (sepPort p)).left
      (r.ray _ _ (openEdge b) _)

theorem glueLaw (a : E.Free) (b : F.Free) (e : Built E.g) (f : Built F.g)
    (l : Law E.g) (r : Law F.g) : Law J.net := by
  constructor
  · intro x y
    rcases J.cover x with ⟨s,rfl⟩|⟨s,rfl⟩ <;> rcases J.cover y with ⟨t,rfl⟩|⟨t,rfl⟩
    · have eq : value J.net (J.i s) (J.i t)=value E.g s t :=
        Prod.ext (J.old s t).1 (J.old s t).2
      rw [eq];exact l.hit _ _
    · have eq : value J.net (J.i s) (J.j t)=cross (E.ray s) (F.ray t) := J.through s t
      rw [eq];exact meet (l.ray _ _ (openEdge a) s) (r.ray _ _ (openEdge b) t)
    · have eq : value J.net (J.j s) (J.i t)=cross (F.ray s) (E.ray t) := J.swap.through s t
      rw [eq];exact meet (r.ray _ _ (openEdge b) s) (l.ray _ _ (openEdge a) t)
    · have eq : value J.net (J.j s) (J.j t)=value F.g s t :=
        Prod.ext (J.swap.old s t).1 (J.swap.old s t).2
      rw [eq];exact r.hit _ _
  · intro u v h
    rcases splitOld J e f u v h with ⟨p,rfl,rfl⟩|⟨q,rfl,rfl⟩
    · exact newRay J p a b l r
    · exact newRay J.swap q b a r l
  · intro u v x y i j s
    rcases splitOld J e f u v i with ⟨p,rfl,rfl⟩|⟨p,rfl,rfl⟩ <;>
      rcases splitOld J e f x y j with ⟨q,rfl,rfl⟩|⟨q,rfl,rfl⟩
    · exact nearDual J p q l s
    · exact farDual J p q a b l r
    · exact farDual J.swap p q b a r l
    · exact nearDual J.swap p q r s

theorem Built.law {G : Net} (z : Built G) : Law G := by
  induction z with
  | ring => exact lawSix
  | join J a b c d e f => exact glueLaw J a b c d e f

theorem Built.seen {G : Net} (z : Built G) (x y : G.V) : Hit (G.D x y) (G.W x y) :=
  z.law.hit x y
#print axioms Built.seen

end
end Geodesics.Hex.Paths
