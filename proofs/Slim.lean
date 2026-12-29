import Digit
import Dichotomy
namespace Geodesics.Slim
open Net Synthesis
open Packed (Packet move)
set_option autoImplicit false
noncomputable section

def capacity (k : Nat) := 7*k+3
def depth (k L : Nat) := 3*k+6+2*L
def tileSize (k L : Nat) := 4*capacity k + 3 + 6*2^L
def price (k L : Nat) := 2*tileSize k L+1
def move (q r c e : Nat) := (c:Int)*((q:Int)^e-(r:Int)^e)

theorem counter (k q r : Nat) (p : 0<q) (b : q<2^k) (t : 0<r) (g : r<2^k) :
    ∃ H : Shoulders, H.height=3*k+2 ∧ H.hi=q ∧ H.lo=r ∧ H.size≤1+2*capacity k := by
  obtain ⟨A,i,j,l⟩:=Abacus.represent k q p b
  obtain ⟨B,s,u,v⟩:=Abacus.represent k r t g
  have eq:=i.trans s.symm
  obtain ⟨a,h,o,w⟩:=Shoulders.specifications A B eq
  exact ⟨Shoulders.glue A B eq,by omega,by omega,by omega,by unfold capacity;omega⟩

theorem product (k L q r a b : Nat) (p : 0<q) (u : q<2^k)
    (t : 0<r) (v : r<2^k) (l : 0<L) (ha : a≤2^L) (hb : b≤2^L) :
    Packet (depth k L) (tileSize k L) (move q r (a*b)) := by
  obtain ⟨H,s,y,z,n⟩:=counter k q r p u t v
  obtain ⟨A,B,i,j,w,_,x⟩:=Leaves.realize L a l ha
  obtain ⟨U,V,h,o,g,_,f⟩:=Leaves.realize L b l hb
  refine ⟨Lens.tile H A B U V,Lens.tile H A B V U,Lens.tile_alt _ _ _ _ _ i j h o,
    Lens.tile_alt _ _ _ _ _ i j o h,?_,?_,Lens.tile_row _ _ _ _ _,?_⟩
  · rw [Lens.tile_size,Lens.tile_size];omega
  · rw [Lens.tile_size,tileSize];omega
  · intro e X
    have d : depth k L = H.height+4+L+L := by unfold depth;omega
    rw [Lens.amplify,x,f,y,z,d,Int.pow_add X (H.height+4+L) L,Int.pow_add X (H.height+4) L,move,Int.natCast_mul]
    ac_rfl

theorem packet (k L q r c : Nat) (p : 0<q) (u : q<2^k)
    (t : 0<r) (v : r<2^k) (l : 0<L) (hc : c≤2^L*2^L) :
    Packet (depth k L) (price k L) (move q r c) := by
  have pos : 0<2^L:=Nat.pow_pos (by decide)
  have a : c/2^L≤2^L:=Nat.div_le_of_le_mul (by rw [Nat.mul_comm];exact hc)
  have b:=Nat.mod_lt c pos
  have g:=product k L q r (c/2^L) (2^L) p u t v l a (Nat.le_refl _)
  have h:=product k L q r (c%2^L) 1 p u t v l (by omega) pos
  have j:= (g.join h).weaken (n:=price k L) (by unfold price;omega)
  apply j.change
  intro e
  have eq : (c/2^L)*(2^L) + c%2^L*1=c := by
    rw [Nat.mul_one,Nat.mul_comm,Nat.add_comm];exact Nat.mod_add_div _ _
  rw [move,move,move,← Int.add_mul,←Int.natCast_add,eq]

/-- Two connected subcubic bipartite graphs. All entries of their complete
distance and shortest-count tables agree except for a transfer of c pairs
from r to q at precisely 3k+6+2L. Each order is ≤ 8 capacity(k)+7+12·2^L. -/
theorem isolated (k L q r c : Nat) (p : 0<q) (u : q<2^k)
    (t : 0<r) (v : r<2^k) (l : 0<L) (hc : c≤2^L*2^L) :
    ∃ G H : Net, Admissible (price k L) G H ∧
      ∀ d z : Nat, G.cell d z - H.cell d z =
        if d=depth k L then (if q=z then (c:Int) else 0)-(if r=z then (c:Int) else 0)
        else 0 := by
  obtain ⟨G,H,s,_,w⟩:=(packet k L q r c p u t v l hc).extract
  let bins : Pyrene.Bins:=[((q:Int),(c:Int)),((r:Int),-(c:Int))]
  have e (i : Nat) : Pyrene.moment bins i=move q r c i := by
    simp only [bins,Pyrene.moment_cons,move,Int.mul_sub,Int.neg_mul]
    change _ + (_ + 0) = _
    omega
  refine ⟨G,H,s,?_⟩
  intro d z
  have cell:=recover_cells (G:=G) (H:=H) (D:=depth k L) (b:=bins)
    (fun i j => by rw [e]; exact w i j) d z
  rw [cell]
  simp [bins,Pyrene.coeff]
  (repeat' split) <;> omega

end
end Geodesics.Slim
