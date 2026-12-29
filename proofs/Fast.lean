import Slim
namespace Geodesics.Slim
open Pyrene Synthesis Net Tarry
open Packed (Packet)
set_option autoImplicit false
noncomputable section

theorem zip (b : Nat) (l r : List Nat)
    (a : ∀ v∈l, 0<v ∧ v<2^b) (c : ∀ v∈r, 0<v ∧ v<2^b)
    (s : l.length=r.length) :
    Packet (depth b 1) (1+l.length*(tileSize b 1+1)) (transfer l r) := by
  induction l generalizing r with
  | nil =>
    have h : r=[] := by simpa using s.symm
    subst r
    rw [List.length_nil,Nat.zero_mul,Nat.add_zero]
    apply (Packed.nil _).change;intro e;rfl
  | cons v l ih =>
    cases r with
    | nil => simp at s
    | cons w r =>
      have t:=ih r (fun z q => a z (List.mem_cons_of_mem _ q))
         (fun z q => c z (List.mem_cons_of_mem _ q)) (by simpa using s)
      obtain ⟨p,u⟩:=a v (by simp)
      obtain ⟨h,f⟩:=c w (by simp)
      have y:=Slim.product b 1 v w 1 1 p u h f (by decide) (by decide) (by decide)
      apply ((y.join t).weaken (n:=1+(v::l).length*(tileSize b 1+1))
        (by rw [List.length_cons,Nat.succ_mul];omega)).change
      intro e
      change move v w (1*1) e+
        (moment (points l) e-moment (points r) e)=
        moment (((v:Int),1)::points l) e-moment (((w:Int),1)::points r) e
      rw [moment_cons,moment_cons,move];simp;omega

def size (k : Nat) := 1+limit k*(tileSize (bits k) 1+1)
def distance (k : Nat) := depth (bits k) 1

/-- Once the magnitude is free we can place the first disagreement
at exactly k with polynomial order and distance. No unrelated shell moves. -/
theorem flexible (k : Nat) (p : 0<k) :
    ∃ G H : Net, Admissible (size k) G H ∧ ¬G.Iso H ∧
       (∀ d e, e<k → G.atDistance d e=H.atDistance d e) ∧
       G.atDistance (distance k) k ≠ H.atDistance (distance k) k ∧
       (∀ d, d ≠ distance k → ∀ z : Int, G.cell d z=H.cell d z) := by
  obtain ⟨l,r,n,s,a,c,lo,hi⟩:=exact_order k p
  have bound : 1+l.length*(tileSize (bits k) 1+1)≤size k :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ n) _
  obtain ⟨G,H,ad,_,t⟩:=((zip _ _ _ a c s).weaken bound).extract
  have h : G.atDistance (distance k) k≠H.atDistance (distance k) k := by
    have u:=t (distance k) k
    rw [if_pos (show distance k=depth (bits k) 1 from rfl)] at u
    omega
  refine ⟨G,H,ad,fun iso => h (invariant_at_distance iso ad.2.2.2.2.1 _ _),?_,h,?_⟩
  · intro d e m
    have u:=t d e
    rw [lo e m,ite_self] at u;omega
  · intro d z v
    have u:=recover_cells (G:=G) (H:=H) (b:=difference l r) (D:=distance k)
      (fun i e => by rw [difference_moment];exact t i e) d v
    rw [if_neg z] at u;omega

theorem cheap (k : Nat) (p : 0<k) :
    size k≤130369*(Packed.level k)^3*k^7 ∧ distance k≤878*(Packed.level k)^2*k^3 := by
  obtain ⟨_,n,b⟩:=Tarry.address k p
  let w:=Packed.level k
  have wp : 0<w:=Nat.succ_pos _
  have x : 0<w^2*k^3 := Nat.mul_pos (Nat.pow_pos wp) (Nat.pow_pos p)
  change bits k≤290*w^2*k^3 at b
  rw [Nat.mul_assoc 290] at b
  have h : tileSize (bits k) 1+1≤8148*(w^2*k^3) := by
    unfold tileSize capacity;omega
  have t:=Nat.mul_le_mul n h
  have eq : 16*w*k^4*(8148*(w^2*k^3))=130368*(w^3*k^7) := by
    rw [show w^3=w*w^2 by rw [show (3:Nat)=1+2 by rfl,Nat.pow_add,Nat.pow_one],
        show k^7=k^4*k^3 from Nat.pow_add k 4 3,show 130368=16*8148 from rfl]
    ac_rfl
  rw [eq] at t
  have u : 0<w^3*k^7 :=Nat.mul_pos (Nat.pow_pos wp) (Nat.pow_pos p)
  change 1+limit k*(tileSize (bits k) 1+1)≤130369*w^3*k^7 ∧
    3*bits k+6+2*1≤878*w^2*k^3
  rw [Nat.mul_assoc 130369,Nat.mul_assoc 878];omega

theorem polynomial (k : Nat) (p : 0<k) :
    ∃ (G H : Net) (D : Nat),
      Admissible (130369*(Packed.level k)^3*k^7) G H ∧
      D≤878*(Packed.level k)^2*k^3 ∧ ¬G.Iso H ∧
      (∀ d e, e<k → G.atDistance d e=H.atDistance d e) ∧
      G.atDistance D k≠H.atDistance D k ∧
      (∀ d, d≠D → ∀ z : Int, G.cell d z=H.cell d z) := by
  obtain ⟨G,H,⟨b,c,f,j,x,y,g,r⟩,v,u,m,z⟩:=flexible k p
  obtain ⟨s,t⟩:=cheap k p
  exact ⟨G,H,distance k,⟨b,c,f,j,x,Nat.le_trans y s,g,r⟩,t,v,u,m,z⟩

end
end Geodesics.Slim
