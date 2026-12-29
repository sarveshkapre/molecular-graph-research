import Amplify
import Leaves
namespace Geodesics.Packed
open Net Synthesis
set_option autoImplicit false
noncomputable section

def Packet (d m : Nat) (f : Nat → Int) : Prop :=
  ∃ A B : Twig, A.g.Alternating ∧ B.g.Alternating ∧
    A.g.vertices.length=B.g.vertices.length ∧ A.g.vertices.length≤m ∧
    (∀ e x, A.row e x=B.row e x) ∧
    (∀ e x, A.g.index e x-B.g.index e x=x^d*f e)

variable {d m n : Nat} {f g : Nat → Int}
theorem Packet.weaken (h : Packet d m f) (u : m≤n) : Packet d n f := by
  obtain ⟨A,B,a,b,p,q,r,t⟩:=h
  exact ⟨A,B,a,b,p,Nat.le_trans q u,r,t⟩

theorem Packet.change (h : Packet d m f) (same : ∀ e, f e=g e) : Packet d m g :=
  funext same ▸ h

theorem Packet.flip (h : Packet d m f) : Packet d m (fun e => -f e) := by
  obtain ⟨A,B,a,b,p,q,r,t⟩:=h
  refine ⟨B,A,b,a,p.symm,by omega,fun e x => (r e x).symm,?_⟩
  intro e x;rw [Int.mul_neg,←t];omega

theorem Packet.join (h : Packet d m f) (j : Packet d n g) :
    Packet d (m+n+1) (fun e => f e+g e) := by
  obtain ⟨A,B,a,b,p,q,r,t⟩:=h
  obtain ⟨C,D,c,l,u,v,s,y⟩:=j
  refine ⟨A.fork C,B.fork D,Twig.alt_fork a c,Twig.alt_fork b l,?_,?_,?_,?_⟩
  · rw [Twig.size_fork,Twig.size_fork,p,u]
  · rw [Twig.size_fork];omega
  · intro e x;rw [Twig.fork_row,Twig.fork_row,r,s]
  · intro e x
    have z:=Twig.fork_sum A C e x
    have w:=Twig.fork_sum B D e x
    rw [r,s,ordered_unordered,ordered_unordered,ordered_unordered,ordered_unordered,
      Twig.size_fork,p,u,Int.natCast_add,Int.natCast_add] at z
    rw [ordered_unordered,ordered_unordered,ordered_unordered,ordered_unordered,
      Twig.size_fork,Int.natCast_add,Int.natCast_add] at w
    rw [Int.mul_add,← t e x,← y e x]
    omega

theorem nil (d : Nat) : Packet d 1 (fun _ => 0) :=
  ⟨Twig.bud,Twig.bud,dot_alt,dot_alt,rfl,Nat.le_refl _,fun _ _ => rfl,by simp⟩

theorem Packet.extract (h : Packet d m f) :
    ∃ G H : Net, Admissible m G H ∧
      (∀ e x, G.index e x - H.index e x = x^d*f e) ∧
      (∀ i e, G.atDistance i e - H.atDistance i e = if i=d then f e else 0) := by
  obtain ⟨A,B,a,b,p,q,_,t⟩:=h
  refine ⟨A.g,B.g,?_,t,fun i e => coefficient _ _ _ _ _ _ (t e)⟩
  exact ⟨A.ok,B.ok,Net.bipartite _ a A.v,Net.bipartite _ b B.v,p,q,
    List.length_pos_of_mem (A.g.ok.all A.v),List.length_pos_of_mem (B.g.ok.all B.v)⟩

def depth (k L : Nat) := 2*k+7+2*L
def tileSize (k L : Nat) := 4*Binary.capacity k + 3 + 6*2^L
def price (k L : Nat) := 2*tileSize k L+1
def move (q r c e : Nat) := (c:Int)*((q:Int)^e-(r:Int)^e)

theorem counter (k q r : Nat) (p : 0<q) (b : q<2^k) (t : 0<r) (g : r<2^k) :
    ∃ H : Shoulders, H.height=2*k+3 ∧ H.hi=q ∧ H.lo=r ∧ H.size≤1+2*Binary.capacity k := by
  obtain ⟨A,i,j,l⟩:=Binary.represent k q p b
  obtain ⟨B,s,u,v⟩:=Binary.represent k r t g
  have eq:=i.trans s.symm
  obtain ⟨a,h,o,w⟩:=Shoulders.specifications A B eq
  exact ⟨Shoulders.glue A B eq,by omega,by omega,by omega,by omega⟩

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
from r to q at precisely 2k+7+2L. Each order is ≤ 8 capacity(k)+7+12·2^L. -/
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
end Geodesics.Packed
