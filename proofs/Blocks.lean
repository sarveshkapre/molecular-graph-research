import Scores

/- Atomic blocks. All entries are untrusted data until checked by the kernel. -/
namespace Geodesics
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev dotData : Raw where
  V := Fin 1
  vertices := [0]
  near := fun i => ([
      []] : List (List (Fin 1)))[i.val]!
  D := fun i j => (([
      [0]] : List (List Nat))[i.val]!)[j.val]!
  W := fun i j => (([
      [1]] : List (List Nat))[i.val]!)[j.val]!

theorem dot_ok : Valid dotData := by
  constructor <;> decide +kernel
abbrev dot : Net := ⟨dotData, dot_ok⟩
theorem dot_deg : dot.Subcubic := by unfold Net.Subcubic; decide +kernel
theorem dot_alt : dot.Alternating := by unfold Net.Alternating; decide +kernel

abbrev diamondData : Raw where
  V := Fin 4
  vertices := [0,1,2,3]
  near := fun i => ([
      [1,3],
      [0,2],
      [1,3],
      [0,2]] : List (List (Fin 4)))[i.val]!
  D := fun i j => (([
      [0,1,2,1],
      [1,0,1,2],
      [2,1,0,1],
      [1,2,1,0]] : List (List Nat))[i.val]!)[j.val]!
  W := fun i j => (([
      [1,1,2,1],
      [1,1,1,2],
      [2,1,1,1],
      [1,2,1,1]] : List (List Nat))[i.val]!)[j.val]!

theorem diamond_ok : Valid diamondData := by
  constructor <;> decide +kernel
abbrev diamond : Net := ⟨diamondData, diamond_ok⟩
theorem diamond_deg : diamond.Subcubic := by unfold Net.Subcubic; decide +kernel
theorem diamond_alt : diamond.Alternating := by unfold Net.Alternating; decide +kernel

abbrev pentagonData : Raw where
  V := Fin 5
  vertices := [0,1,2,3,4]
  near := fun i => ([
      [1,4],
      [0,2],
      [1,3],
      [2,4],
      [3,0]] : List (List (Fin 5)))[i.val]!
  D := fun i j => (([
      [0,1,2,2,1],
      [1,0,1,2,2],
      [2,1,0,1,2],
      [2,2,1,0,1],
      [1,2,2,1,0]] : List (List Nat))[i.val]!)[j.val]!
  W := fun i j => (([
      [1,1,1,1,1],
      [1,1,1,1,1],
      [1,1,1,1,1],
      [1,1,1,1,1],
      [1,1,1,1,1]] : List (List Nat))[i.val]!)[j.val]!

theorem pentagon_ok : Valid pentagonData := by
  constructor <;> decide +kernel
abbrev pentagon : Net := ⟨pentagonData, pentagon_ok⟩
theorem pentagon_deg : pentagon.Subcubic := by unfold Net.Subcubic; decide +kernel

abbrev coreData : Raw where
  V := Fin 16
  vertices := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  near := fun i => ([
      [1,13],
      [0,2],
      [1,3],
      [2,4,14],
      [3,5],
      [4,6],
      [5,7,15],
      [6,8],
      [7,9],
      [8,10],
      [9,11,15],
      [10,12],
      [11,13],
      [0,12,14],
      [3,13,15],
      [6,10,14]] : List (List (Fin 16)))[i.val]!
  D := fun i j => (([
      [0,1,2,3,4,5,4,5,6,5,4,3,2,1,2,3],
      [1,0,1,2,3,4,5,6,7,6,5,4,3,2,3,4],
      [2,1,0,1,2,3,4,5,6,5,4,5,4,3,2,3],
      [3,2,1,0,1,2,3,4,5,4,3,4,3,2,1,2],
      [4,3,2,1,0,1,2,3,4,5,4,5,4,3,2,3],
      [5,4,3,2,1,0,1,2,3,4,3,4,5,4,3,2],
      [4,5,4,3,2,1,0,1,2,3,2,3,4,3,2,1],
      [5,6,5,4,3,2,1,0,1,2,3,4,5,4,3,2],
      [6,7,6,5,4,3,2,1,0,1,2,3,4,5,4,3],
      [5,6,5,4,5,4,3,2,1,0,1,2,3,4,3,2],
      [4,5,4,3,4,3,2,3,2,1,0,1,2,3,2,1],
      [3,4,5,4,5,4,3,4,3,2,1,0,1,2,3,2],
      [2,3,4,3,4,5,4,5,4,3,2,1,0,1,2,3],
      [1,2,3,2,3,4,3,4,5,4,3,2,1,0,1,2],
      [2,3,2,1,2,3,2,3,4,3,2,3,2,1,0,1],
      [3,4,3,2,3,2,1,2,3,2,1,2,3,2,1,0]] : List (List Nat))[i.val]!)[j.val]!
  W := fun i j => (([
      [1,1,1,2,2,3,1,1,3,2,2,1,1,1,1,1],
      [1,1,1,1,1,1,3,3,6,3,3,1,1,1,2,2],
      [1,1,1,1,1,1,2,2,3,1,1,3,2,2,1,1],
      [2,1,1,1,1,1,2,2,3,1,1,2,1,1,1,1],
      [2,1,1,1,1,1,1,1,1,3,2,3,1,1,1,2],
      [3,1,1,1,1,1,1,1,1,2,1,1,3,2,2,1],
      [1,3,2,2,1,1,1,1,1,2,1,1,2,1,1,1],
      [1,3,2,2,1,1,1,1,1,1,2,2,3,1,1,1],
      [3,6,3,3,1,1,1,1,1,1,1,1,1,3,2,2],
      [2,3,1,1,3,2,2,1,1,1,1,1,1,2,1,1],
      [2,3,1,1,2,1,1,2,1,1,1,1,1,2,1,1],
      [1,1,3,2,3,1,1,2,1,1,1,1,1,1,2,1],
      [1,1,2,1,1,3,2,3,1,1,1,1,1,1,1,2],
      [1,1,2,1,1,2,1,1,3,2,2,1,1,1,1,1],
      [1,2,1,1,1,2,1,1,2,1,1,2,1,1,1,1],
      [1,2,1,1,2,1,1,1,2,1,1,1,2,1,1,1]] : List (List Nat))[i.val]!)[j.val]!

theorem core_ok : Valid coreData := by
  constructor <;> decide +kernel
abbrev core : Net := ⟨coreData, core_ok⟩
theorem core_deg : core.Subcubic := by unfold Net.Subcubic; decide +kernel
theorem core_alt : core.Alternating := by unfold Net.Alternating; decide +kernel

theorem sum_perm {l r : List Int} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [List.sum_cons,ih]
  | swap x y l => simp only [List.sum_cons]; grind
  | trans h g a b => exact a.trans b

def Net.roster (G : Net) (s : G.V) :=
  G.vertices.map (fun v => (G.D s v, G.W s v))

def value (e : Nat) (x : Int) (t : Nat × Nat) := x^t.1 * (t.2 : Int)^e

theorem Net.row_eval (G : Net) (s : G.V) (e : Nat) (x : Int) :
    G.row s e x = ((G.roster s).map (value e x)).sum := by
  rw [Net.roster,List.map_map]; rfl

theorem core_sym (e : Nat) (x : Int) : core.row 7 e x = core.row 9 e x := by
  have h : (core.roster 7).Perm (core.roster 9) := by decide +kernel
  rw [Net.row_eval,Net.row_eval]
  exact sum_perm (h.map _)

theorem dot_row (e : Nat) (x : Int) : dot.row 0 e x = 1 := by
  have h : dot.roster 0 = [(0,1)] := by decide +kernel
  rw [Net.row_eval,h]
  simp [value,Int.one_pow]

theorem weight_known (G : Net) (s t : G.V) (d w : Nat)
    (h : G.D s t = d ∧ G.W s t = w) (e : Nat) (x : Int) :
    G.weight s t e x = x^d * (w : Int)^e := by
  rw [Net.weight,h.1,h.2]

theorem core_07 (e : Nat) (x : Int) : core.weight 7 0 e x = x^5 := by
  rw [weight_known _ _ _ 5 1 (by decide +kernel)]
  simp [Int.one_pow]
theorem core_09 (e : Nat) (x : Int) : core.weight 9 0 e x = x^5 * 2^e := by
  rw [weight_known _ _ _ 5 2 (by decide +kernel)]
  rfl
theorem core_27 (e : Nat) (x : Int) : core.weight 7 2 e x = x^5 * 2^e := by
  rw [weight_known _ _ _ 5 2 (by decide +kernel)]
  rfl
theorem core_29 (e : Nat) (x : Int) : core.weight 9 2 e x = x^5 := by
  rw [weight_known _ _ _ 5 1 (by decide +kernel)]
  simp [Int.one_pow]

theorem diamond_weight (e : Nat) (x : Int) : diamond.weight 2 0 e x = x^2 * 2^e := by
  rw [weight_known _ _ _ 2 2 (by decide +kernel)]
  rfl

end Geodesics
