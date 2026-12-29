import Rewire

namespace Geodesics
set_option autoImplicit false

namespace Net
variable (G : Net)

/-- Enumerate each distinct unordered pair once, following the supplied vertex order. -/
def pairs : List G.V → List Pyrene.Term
  | [] => []
  | t :: ts => ts.map (fun u => (G.D t u,G.W t u)) ++ pairs ts

def histogram := G.pairs G.vertices
def index (e : Nat) (x : Int) := Pyrene.score e x G.histogram

def square (l : List G.V) (e : Nat) (x : Int) :=
  (l.map fun s => (l.map fun t => G.weight s t e x).sum).sum

theorem step_square (v : G.V) (l : List G.V) (e : Nat) (x : Int) :
    G.square (v::l) e x =
    1 + 2 * (l.map (fun t => G.weight v t e x)).sum + G.square l e x := by
  have h : (l.map (fun u => ((v::l).map (fun t => G.weight u t e x)).sum)).sum =
      (l.map (fun t => G.weight v t e x)).sum + G.square l e x := by
    let f := fun u => G.weight v u e x
    let g := fun u => (l.map fun t => G.weight u t e x).sum
    have h1 : l.map (fun u => ((v::l).map (fun t => G.weight u t e x)).sum) =
        l.map (fun u => f u + g u * 1) := by
      apply List.map_congr_left
      intro u _
      simp only [List.map_cons,List.sum_cons,Int.mul_one,f,g]
      rw [G.weight_sym u v]
    rw [h1,add_scale,Int.mul_one]
    rfl
  change (_ + (l.map (fun u => ((v::l).map (fun t => G.weight u t e x)).sum)).sum) = _
  rw [h]
  simp only [List.map_cons,List.sum_cons,weight_self]
  omega

theorem square_formula (l : List G.V) (e : Nat) (x : Int) :
    G.square l e x = (l.length : Int) + 2 * Pyrene.score e x (G.pairs l) := by
  induction l with
  | nil => simp [square,pairs,Pyrene.score]
  | cons v l ih =>
    rw [step_square,ih,pairs,Pyrene.score_append,List.length_cons,Int.natCast_succ]
    have h : Pyrene.score e x (l.map (fun u => (G.D v u,G.W v u))) =
        (l.map (fun t => G.weight v t e x)).sum := by
      rw [Pyrene.score,List.map_map]; rfl
    rw [h]
    omega

theorem ordered_unordered (e : Nat) (x : Int) :
    G.total e x = (G.vertices.length : Int) + 2 * G.index e x :=
  square_formula G G.vertices e x

end Net
namespace Device
open Net

theorem size3 (U V A : Twig) :
    (three U V A).vertices.length =
    16 + U.g.vertices.length + V.g.vertices.length + A.g.vertices.length := by
  rw [three,vertex_count,right,vertex_count,first,vertex_count]
  rfl

theorem size_eq (n : Nat) : (high n).vertices.length = (low n).vertices.length := by
  rw [high,low,size3,size3]; omega

theorem index_formula (n e : Nat) (x : Int) :
    (high n).index e x - (low n).index e x =
    x^(length n) * Pyrene.gap e (n+1) := by
  have h := switch_formula n e x
  rw [ordered_unordered,ordered_unordered,size_eq,Int.mul_assoc] at h
  omega

end Device
end Geodesics
