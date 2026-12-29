import Bundle
namespace Geodesics
open Net Port Double
set_option autoImplicit false
noncomputable section

theorem sum_backward {X : Type} (A : SectionPair) (f : A.g.V → X) (u v : X) (d w : X → Nat)
    (ds : ∀ t, d (f t)=A.g.D A.b t+1) (ws : ∀ t, w (f t)=A.g.W A.b t)
    (du : d u=0) (wu : w u=1) (dv : d v=A.span+2) (y : A.g.V) :
    w (f y) = initial (d (f y))+
        ((arm A f v u y).map (fun t => step (d t) (w t) (d (f y)))).sum := by
  have z:=sum_forward A.rev f u v d w ds ws du wu (by rw [SectionPair.rev_span];exact dv) y
  rw [z]
  simp only [arm, SectionPair.rev,List.map_append,List.sum_append]
  omega

namespace Bundle
variable (A B : SectionPair)
def fromEnd : V A B → Nat
 | sink => 0
 | source => A.span+2
 | west x => A.g.D A.b x+1
 | east y => B.g.D B.b y+1
def lastWays : V A B → Nat
 | sink => 1
 | source => A.number+B.number
 | west x => A.g.W A.b x
 | east y => B.g.W B.b y

theorem reverseRoot (h : A.span=B.span) : (base A B).Root sink (fromEnd A B) (lastWays A B) where
  zero := by intro v;cases v <;> simp [fromEnd]
  lip := by
    have l : A.g.D A.a A.b=B.g.D B.a B.b := h
    have ua:=A.g.ok.symD A.b A.a
    have ub:=B.g.ok.symD B.b B.a
    have a:=A.alt A.b; have b:=B.alt B.b
    intro x y
    change y∈Double.near _ _ x → _
    cases x <;> cases y <;>
      simp [Double.near,arm,A.g.ok.zero,B.g.ok.zero,fromEnd,SectionPair.span] <;>
      grind [Net.selfD,A.g.ok.zero,B.g.ok.zero]
  pos := by
    intro v
    cases v with
    | sink => exact Nat.zero_lt_one
    | source => exact Nat.add_pos_left (A.g.ok.pos _ _) _
    | west x => exact A.g.ok.pos _ _
    | east y => exact B.g.ok.pos _ _
  flow := by
    intro v
    cases v with
    | sink => rfl
    | source =>
      change A.number+B.number=initial (A.span+2)+
        (step (A.rev.span+1) A.rev.number (A.span+2) +
        (step (B.rev.span+1) B.rev.number (A.span+2)+0))
      rw [SectionPair.rev_span,SectionPair.rev_span,SectionPair.rev_num,SectionPair.rev_num,h]
      simp [initial,step]
    | west x =>
      exact sum_backward A west (sink : V A B) source (fromEnd A B) (lastWays A B)
        (fun _ => rfl) (fun _ => rfl) rfl rfl rfl x
    | east y =>
      exact sum_backward B east (sink : V A B) source (fromEnd A B) (lastWays A B)
        (fun _ => rfl) (fun _ => rfl) rfl rfl (congrArg (·+2) h) y

variable (h : A.span=B.span) (e : Nat) (x : Int)
theorem sourceWeight (t : V A B) :
    (fuse A B h).g.weight source t e x = x^(depth A B t)*((paths A B t:Int)^e) := by
  obtain ⟨d,w⟩:=(root A B h).correct (root A B h).connected t
  unfold weight
  have p:=congr (congrArg (fun (D W : Nat) => x^D*(W:Int)^e) d) w
  exact p
theorem sinkWeight (t : V A B) :
    (fuse A B h).g.weight sink t e x = x^(fromEnd A B t)*((lastWays A B t:Int)^e) := by
  obtain ⟨d,w⟩:=(reverseRoot A B h).correct (root A B h).connected t
  unfold weight
  have p:=congr (congrArg (fun (D W : Nat) => x^D*(W:Int)^e) d) w
  exact p

theorem add_response :
    (fuse A B h).response e x=x*(A.response e x + B.response e x) := by
  have aux (D : Nat) (W : Nat) : x^(D+1)*(W:Int)^e=x*(x^D*(W:Int)^e) := by
    rw [Int.pow_succ,Int.mul_comm (x^D),Int.mul_assoc]
  have part (G : Net) (j : G.V) :
      (G.vertices.map fun v => x*(x^(G.D j v)*(G.W j v:Int)^e)).sum=x*G.row j e x :=
    scale G.vertices (fun v => G.weight j v e x) x
  change ((vertices A B).map fun v => (fuse A B h).g.weight source v e x).sum -
    ((vertices A B).map fun v => (fuse A B h).g.weight sink v e x).sum=_
  have rew (u : V A B → Int) :
      ((vertices A B).map u).sum = u source + (u sink +
      ((A.g.vertices.map (fun t => u (west t))).sum +
       (B.g.vertices.map (fun t => u (east t))).sum)) := by
    simp only [vertices,List.map_cons,List.map_append,List.sum_cons,List.sum_append,
      List.map_map,Function.comp_def]
  erw [show (fun v : V A B => (fuse A B h).g.weight source v e x) =
    (fun v : V A B => x^(depth A B v)*((paths A B v:Int)^e)) from funext (sourceWeight A B h e x),
    show (fun v : V A B => (fuse A B h).g.weight sink v e x) =
    (fun v : V A B => x^(fromEnd A B v)*((lastWays A B v:Int)^e)) from funext (sinkWeight A B h e x)]
  erw [rew,rew]
  simp only [depth,paths,fromEnd,lastWays,aux,part]
  unfold SectionPair.response
  rw [Int.mul_add,Int.mul_sub,Int.mul_sub]
  omega

end Bundle
end
end Geodesics
