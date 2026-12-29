import Program
namespace Geodesics.Packed
open Net Synthesis
set_option autoImplicit false
noncomputable section
def work (k L i : Nat) := 2^i*unitCost k L + 3*2^i + 2*radius k i + 2 + 2*L
def bound (k L i : Nat) := (L+1)*work k L i + 9*2^L

theorem planes (k L i : Nat) (s : List Item)
    (pk : 1<2^k) (p : 0<L) (v : valid k s) (size : s.length≤2^i)
    (j b : Nat) (w : Weight) (full : b*2^j=2^L) (lim : b*mass s w≤2^L*2^L) :
    ∃ m, Packet (shell k L i) m (fun e => (b:Int)*value s w e) ∧
       m+3*b≤(j+1)*work k L i + 9*2^L := by
  induction j generalizing b w with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at full
    subst b
    have ms:=Nat.le_of_mul_le_mul_left lim (Nat.pow_pos (by decide))
    have g:=bank k L i s w pk p v size (fun a ha => Nat.le_trans (each s w a ha) ms)
    refine ⟨_,g.scaleUp (2^L) p (Nat.le_refl _),?_⟩
    rw [Nat.one_mul,work];omega
  | succ j ih =>
    have h : b*2*2^j=2^L := by
      rw [Nat.pow_succ,Nat.mul_comm (2^j) 2,←Nat.mul_assoc] at full;exact full
    have cap : b≤2^L := by
      rw [←full];exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    have t : b*2*mass s (high w)≤2^L*2^L := by
      rw [Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left b (high_bound s w)) lim
    obtain ⟨m,q,r⟩:=ih (b*2) (high w) h t
    have small (a : Item) (_ : a∈s) : low w a≤2^L := by
      have f : 0<2^L := Nat.pow_pos (by decide)
      unfold low;omega
    have g:= (bank k L i s (low w) pk p v size small).scaleUp b p cap
    refine ⟨_,(g.join q).change ?_,?_⟩
    · intro e
      rw [split_value s w e,Int.mul_add,Int.natCast_mul,←Int.mul_assoc (b:Int) 2]
      rfl
    · have ms:=Nat.le_trans (low_bound s w) size
      rw [Nat.succ_mul (j+1) (work k L i)]
      have n : 2^i*unitCost k L+3*mass s (low w)+2*radius k i+1+2*L+1≤work k L i := by
        unfold work;omega
      omega

/-- Shared amplification for an arbitrary list of labelled transfers.
The dependence on the total mass is O(sqrt mass) plus a logarithmic
number of planes times their addressing cost. -/
theorem compile (k L i : Nat) (s : List Item) (w : Weight)
    (pk : 1<2^k) (p : 0<L) (v : valid k s) (size : s.length≤2^i)
    (lim : mass s w≤2^L*2^L) :
    Packet (shell k L i) (bound k L i) (value s w) := by
  obtain ⟨m,h,n⟩:=planes k L i s pk p v size L 1 w (Nat.one_mul _) (by simpa using lim)
  apply (h.weaken (n:=bound k L i) (by unfold bound;omega)).change
  intro e;simp

def bins (s : List Item) (w : Weight) : Pyrene.Bins :=
  s.flatMap (fun p => [((p.1:Int),(w p:Int)),((p.2:Int),-(w p:Int))])

theorem bins_value (s : List Item) (w : Weight) (e : Nat) :
    Pyrene.moment (bins s w) e=value s w e := by
  induction s with
  | nil => rfl
  | cons p t ih =>
    change Pyrene.moment (((p.1:Int),(w p:Int))::((p.2:Int),-(w p:Int))::bins t w) e=
      move p.1 p.2 (w p) e+value t w e
    rw [Pyrene.moment_cons,Pyrene.moment_cons,ih,move,Int.mul_sub,Int.neg_mul];dsimp only;omega

def flux (s : List Item) (w : Weight) (z : Nat) :=
  (s.map (fun p => (if p.1=z then (w p:Int) else 0)-(if p.2=z then (w p:Int) else 0))).sum

theorem bins_cell (s : List Item) (w : Weight) (z : Nat) :
    Pyrene.coeff (bins s w) z=flux s w z := by
  induction s with
  | nil => rfl
  | cons p t ih =>
    change Pyrene.coeff (((p.1:Int),(w p:Int))::((p.2:Int),-(w p:Int))::bins t w) z=
      _ - _ + flux t w z
    rw [Pyrene.coeff_cons,Pyrene.coeff_cons,ih]
    by_cases a : p.1=z <;> by_cases b : p.2=z <;> simp [a,b] <;> omega

theorem efficient (k L i : Nat) (s : List Item) (w : Weight)
    (pk : 1<2^k) (p : 0<L) (v : valid k s) (size : s.length≤2^i)
    (lim : mass s w≤2^L*2^L) :
    ∃ G H : Net, Admissible (bound k L i) G H ∧
      (∀ d e, G.atDistance d e-H.atDistance d e=if d=shell k L i then value s w e else 0) ∧
      (∀ d z : Nat, G.cell d z-H.cell d z=if d=shell k L i then flux s w z else 0) := by
  obtain ⟨G,H,a,_,t⟩:=(compile k L i s w pk p v size lim).extract
  refine ⟨G,H,a,t,?_⟩
  intro d z
  have y:=recover_cells (G:=G) (H:=H) (b:=bins s w) (D:=shell k L i)
    (fun x e => by rw [bins_value];exact t x e) d z
  rw [bins_cell] at y;exact y

end
end Geodesics.Packed
