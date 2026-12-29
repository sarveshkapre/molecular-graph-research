import Networks
namespace Geodesics.Saturate
open Classical
set_option autoImplicit false
noncomputable section

def capped (c : Nat) (l : List Nat) : Nat := l.foldr (fun q acc => min c (q+acc)) 0

theorem fold (c : Nat) (l : List Nat) :
    capped c (l.map (min c))=min c l.sum := by
  induction l with
  | nil => simp [capped]
  | cons x l ih =>
    change min c (min c x+capped c (l.map (min c)))=min c (x+l.sum)
    rw [ih];omega

variable (G : Net)
def ways (c : Nat) (s t : G.V) : Nat → Nat
  | 0 => if s=t then min c 1 else 0
  | n+1 => capped c ((G.near t).map fun u => ways c s u n)

theorem all (c : Nat) (s t : G.V) (n : Nat) :
    ways G c s t n=min c (G.walks s t n) := by
  induction n generalizing t with
  | zero => rw [ways,Net.walks];split <;> omega
  | succ n ih =>
    rw [ways,Net.walks,←fold,List.map_map]
    exact congrArg (capped c) (List.map_congr_left fun u _ => ih u)

theorem exact_bin (c : Nat) (s t : G.V) :
    ways G c s t (G.D s t)=min c (G.W s t) := by
  rw [all,G.first_count _ _ _ rfl]

/-- After first arrival, the four bins 1, 2, 3, 4-or-more can be stored
as 0..3. A distinct visited bit is required if zero visits is possible. -/
theorem two_bits (s t : G.V) :
    let code:=ways G 4 s t (G.D s t)-1
    code<4 ∧ code+1=min 4 (G.W s t) ∧ (code=3 ↔ 4≤G.W s t) := by
  dsimp only
  rw [exact_bin]
  have :=G.ok.pos s t;omega

end
end Geodesics.Saturate
