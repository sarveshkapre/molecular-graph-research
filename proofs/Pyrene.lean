import Std
namespace Pyrene

/-- Vertices 0 through 13 form the perimeter, with two internal vertices. -/
def adj : Nat → List Nat
  | 0 => [1,13]
  | 1 => [0,2]
  | 2 => [1,3]
  | 3 => [2,4,14]
  | 4 => [3,5]
  | 5 => [4,6]
  | 6 => [5,7,15]
  | 7 => [6,8]
  | 8 => [7,9]
  | 9 => [8,10]
  | 10 => [9,11,15]
  | 11 => [10,12]
  | 12 => [11,13]
  | 13 => [0,12,14]
  | 14 => [3,13,15]
  | 15 => [6,10,14]
  | _ => []

/-- Count walks of given length. At the first positive length all such walks are shortest. -/
def walks (v w : Nat) : Nat → Nat
  | 0 => if v = w then 1 else 0
  | k+1 => ((adj v).map (fun u => walks u w k)).sum

abbrev Term := Nat × Nat

/-- Shortest distance and multiplicity, searching lengths 0 through 6.
    The sentinel (7,0) marks a failure to reach the target. -/
def route (v w : Nat) : Term :=
  ((List.range 7).findSome? fun k =>
    let n := walks v w k
    if n == 0 then none else some (k,n)).getD (7,0)

def insertTerm (x : Term) : List Term → List Term
  | [] => [x]
  | y::ys => if x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2) then x::y::ys else y::insertTerm x ys

def profile (v : Nat) := ((List.range 16).map (route v)).foldr insertTerm []

theorem core_pairs :
    route 0 2 = (2,1) ∧ route 7 9 = (2,1) ∧
    route 0 7 = (5,1) ∧ route 2 9 = (5,1) ∧
    route 0 9 = (5,2) ∧ route 2 7 = (5,2) := by
  decide +kernel

theorem right_symmetry :
    profile 7 = profile 9 ∧ (7,0) ∉ profile 7 := by
  decide +kernel

def term (e : Nat) (x : Int) (t : Term) : Int :=
  x ^ t.1 * (t.2 : Int) ^ e

abbrev Arm := List Term

def score (e : Nat) (x : Int) (arm : Arm) : Int :=
  (arm.map (term e x)).sum

def join (u b v : Term) : Term :=
  (u.1 + b.1 + v.1, u.2 * b.2 * v.2)

def cross (e : Nat) (x : Int) (a : Arm) (p : Term) (b : Arm) : Int :=
  (a.map fun u => (b.map fun v => term e x (join u p v)).sum).sum

theorem term_join (e : Nat) (x : Int) (u p v : Term) :
    term e x (join u p v) = term e x u * term e x p * term e x v := by
  simp only [join, term, Int.pow_add, Int.natCast_mul, Int.mul_pow]
  ac_rfl

theorem row_sum (e : Nat) (x : Int) (u p : Term) (b : Arm) :
    (b.map fun v => term e x (join u p v)).sum =
      term e x u * term e x p * score e x b := by
  induction b with
  | nil => simp [score]
  | cons v b ih =>
    simp only [score, List.map_cons, List.sum_cons, term_join] at ih ⊢
    rw [ih, Int.mul_add]

theorem cross_formula (e : Nat) (x : Int) (a : Arm) (p : Term) (b : Arm) :
    cross e x a p b = score e x a * term e x p * score e x b := by
  induction a with
  | nil => simp [cross, score]
  | cons u a ih =>
    simp only [score, cross, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, row_sum]; unfold score; grind
/-- Includes each contribution once. The constant contains core-core and
    within-arm pairs, unaltered by moving the entire arm. -/
def combined (e : Nat) (x fixed : Int) (a b c d : Arm) : Int :=
  fixed + cross e x a (0,1) (profile 0) + cross e x b (0,1) (profile 2) +
  cross e x c (0,1) (profile 7) + cross e x d (0,1) (profile 9) +
  cross e x a (route 0 2) b + cross e x c (route 7 9) d +
  cross e x a (route 0 7) c + cross e x b (route 2 9) d +
  cross e x a (route 0 9) d + cross e x b (route 2 7) c

theorem core_swap (e : Nat) (x fixed : Int) (a b c d : Arm) :
    combined e x fixed a b c d - combined e x fixed a b d c =
    x^5 * ((2:Int)^e - 1) * (score e x a - score e x b) * (score e x d - score e x c) := by
  obtain ⟨hab,hcd,hac,hbd,had,hbc⟩ := core_pairs
  simp only [combined, cross_formula, hab,hcd,hac,hbd,had,hbc,right_symmetry.1]
  have h1 : term e x (5,1) = x ^ 5 := by simp [term, Int.one_pow]
  have h2 : term e x (5,2) = x ^ 5 * (2:Int)^e := by simp [term]
  rw [h1, h2]
  generalize x ^ 5 = y
  generalize (2:Int)^e = z
  grind

theorem distances_preserved (x fixed : Int) (a b c d : Arm) :
    combined 0 x fixed a b c d = combined 0 x fixed a b d c := by
  have h := core_swap 0 x fixed a b c d
  simp at h
  omega

/-- If a longer arm has one extra atom at distance eight with two shortest paths,
    switching its position at both sides leaves a single monomial. -/
theorem long_pair (x fixed : Int) (u : Arm) :
    combined 1 x fixed u ((8,2)::u) ((8,2)::u) u -
      combined 1 x fixed u ((8,2)::u) u ((8,2)::u) = 4 * x^21 := by
  rw [core_swap]
  have h : score 1 x ((8,2)::u) = x^8 * 2 + score 1 x u := by
    simp [score,term]
  rw [h]
  have hx : x ^ 21 = (x ^ 5 * x ^ 8) * x ^ 8 := by
    rw [← Int.pow_add, ← Int.pow_add]
  rw [hx]
  generalize x ^ 5 = y
  generalize x ^ 8 = z
  grind

def bigArm : Arm := [(1,1),(2,1),(3,1),(4,1),(4,1),(5,1),(5,1),(6,1),(6,2),
  (7,1),(7,1),(7,2),(8,1),(8,1),(8,2),(9,1),(9,1),(9,1),(9,2),
  (10,1),(10,1),(10,1),(11,1),(11,1),(12,1)]

theorem big_pair (fixed : Int) :
    combined 1 1 fixed bigArm [] [] bigArm -
      combined 1 1 fixed bigArm [] bigArm [] = 841 := by
  rw [core_swap]
  decide +kernel
/-- A pair of arms with the same total shortest-route count at every depth. -/
def four : Arm := [(1,1),(2,1),(2,1),(3,2)]
def five : Arm := [(1,1),(2,1),(2,1),(3,1),(3,1)]

theorem rings_tie (x fixed : Int) :
    combined 1 x fixed four five five four = combined 1 x fixed four five four five := by
  have h : score 1 x four = score 1 x five := by
    simp [score,term,four,five,Int.pow_succ]
    grind
  have p := core_swap 1 x fixed four five five four
  rw [h] at p
  simp at p
  omega

theorem rings_second (x fixed : Int) :
    combined 2 x fixed four five five four - combined 2 x fixed four five four five = 12 * x^11 := by
  rw [core_swap]
  have h : score 2 x four - score 2 x five = 2*x^3 := by
    simp [score,term,four,five,Int.pow_succ]
    grind
  rw [h]
  have hx : x ^ 11 = (x ^ 5 * x ^ 3) * x ^ 3 := by
    rw [← Int.pow_add, ← Int.pow_add]
  rw [hx]
  generalize x ^ 5 = y
  generalize x ^ 3 = z
  grind

theorem score_append (e : Nat) (x : Int) (a b : Arm) :
    score e x (a ++ b) = score e x a + score e x b := by
  simp only [score, List.map_append, List.sum_append]

def doubleWays (a : Arm) : Arm := a.map (fun p => (p.1,2*p.2))

def copies (a : Arm) : Nat → Arm
  | 0 => []
  | n+1 => a ++ copies a n

theorem copies_score (a : Arm) (e : Nat) (x : Int) (n : Nat) :
    score e x (copies a n) = (n : Int) * score e x a := by
  induction n with
  | zero => simp [copies,score]
  | succ n ih =>
    rw [copies, score_append, ih]
    simp only [Int.natCast_succ]
    grind

theorem double_score (a : Arm) (e : Nat) (x : Int) :
    score e x (doubleWays a) = (2:Int)^e * score e x a := by
  induction a with
  | nil => simp [score,doubleWays]
  | cons u a ih =>
    simp only [score, doubleWays, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.mul_add]
    congr 1
    simp [term, Int.mul_pow]
    ac_rfl

/-- Lists of added leaves only. The common supporting tree and paths cancel. -/
def arms (depth : Nat) : Nat → Arm × Arm
  | 0 => ([(depth,1)], [])
  | t+1 =>
    let (a,b) := arms depth t
    (doubleWays a ++ copies b (2^t), doubleWays b ++ copies a (2^t))

def gap (e : Nat) : Nat → Int
  | 0 => 1
  | t+1 => ((2:Int)^e - 2^t) * gap e t

theorem gap_formula (e d k : Nat) (x : Int) :
    score e x (arms d k).1 - score e x (arms d k).2 = gap e k * x^d := by
  induction k with
  | zero => simp [arms, score, term, gap, Int.one_pow]
  | succ k ih =>
    simp only [arms,score_append,double_score,copies_score,gap,Int.natCast_pow]
    rw [Int.mul_assoc, ← ih]
    have hc : ((2:Nat) : Int) = 2 := by rfl
    simp only [hc]
    grind
theorem below (e k : Nat) (h : e < k) : gap e k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [gap]
    by_cases he : e = k
    · rw [he]; simp
    · rw [ih (by omega)]; simp

theorem positive_gap (e k : Nat) (h : k ≤ e) : 0 < gap e k := by
  induction k with
  | zero => simp [gap]
  | succ k ih =>
    rw [gap]
    exact Int.mul_pos (Int.sub_pos_of_lt (Int.pow_lt_pow_of_lt (by decide) h)) (ih (by omega))

/-- The supporting profiles can be arbitrary, provided they are common. -/
def delta (k e d : Nat) (x fixed : Int) (support : Arm) : Int :=
  let a := support ++ (arms d k).1
  let b := support ++ (arms d k).2
  combined e x fixed a b b a - combined e x fixed a b a b

theorem delta_eq (k e d : Nat) (x fixed : Int) (support : Arm) :
    delta k e d x fixed support =
    x^5 * ((2:Int)^e - 1) * (gap e k * x^d) * (gap e k * x^d) := by
  simp only [delta, core_swap, score_append]
  rw [← gap_formula]
  grind

/-- A single pair of profiles agrees on every lower order at every integer,
    but differs strictly at order k, already at evaluation x = 1. -/
theorem strict_moments (k d : Nat) (hk : 0 < k) (s : Arm) :
    (∀ (e : Nat), e < k → ∀ (x fixed : Int), delta k e d x fixed s = 0) ∧
    (∀ fixed, 0 < delta k k d 1 fixed s) := by
  constructor
  · intro e he x fixed
    rw [delta_eq,below e k he]
    simp
  · intro fixed
    rw [delta_eq]
    have g := positive_gap k k (by omega)
    have p : (1:Int) < 2^k := by
      have hr := Int.pow_lt_pow_of_lt (a := 2) (by decide) hk
      simpa using hr
    simp only [Int.one_pow, Int.one_mul, Int.mul_one]
    exact Int.mul_pos (Int.mul_pos (Int.sub_pos_of_lt p) g) g
def shortA : Arm := [(1,1),(2,1)]
def shortB : Arm := [(1,1),(2,1),(2,1),(3,1),(3,1),(4,2)]

theorem additional_pair (x fixed : Int) :
    combined 1 x fixed shortA shortB shortB shortA -
    combined 1 x fixed shortA shortB shortA shortB =
    x^9 + 4*x^10 + 8*x^11 + 8*x^12 + 4*x^13 := by
  rw [core_swap]
  simp [score,term,shortA,shortB,Int.pow_succ]
  grind

theorem shared_prediction (p : Int) (scale : Nat) :
    p - 385 * (scale : Int) ≥ 31 * (scale : Int) ∨
    447 * (scale : Int) - p ≥ 31 * (scale : Int) := by
  omega
/-- Signed differences of multiplicity bins at one fixed distance. -/
abbrev Bins := List (Int × Int)
def moment (s : Bins) (e : Nat) : Int :=
  (s.map fun p => p.2 * p.1 ^ e).sum

def removeAt (q : Int) (s : Bins) : Bins :=
  s.map fun p => (p.1, p.2 * (p.1 - q))

theorem shift (q : Int) (s : Bins) (e : Nat) :
    moment (removeAt q s) e = moment s (e+1) - q * moment s e := by
  induction s with
  | nil => simp [moment,removeAt]
  | cons p s ih =>
    have step (p : Int × Int) (s : Bins) (j : Nat) :
        moment (p :: s) j = p.2 * p.1^j + moment s j := by
      simp only [moment, List.map_cons, List.sum_cons]
    change moment ((p.1,p.2*(p.1-q))::removeAt q s) e = _
    rw [step,ih,step,step]
    simp only [Int.pow_succ]
    grind

/-- If the first n moments of an n-term signed sum vanish, all its moments vanish.
    No assumption that the terms are distinct is required. -/
theorem vanish (s : Bins) (h : ∀ i, i < s.length → moment s i = 0) :
    ∀ i, moment s i = 0 := by
  generalize hn : s.length = n
  induction n generalizing s with
  | zero =>
    have hs : s = [] := by simpa using hn
    simp [hs,moment]
  | succ m ih =>
    cases s with
    | nil => simp [moment]
    | cons p tail =>
      have step (j : Nat) : moment (removeAt p.1 tail) j =
          moment (p::tail) (j+1) - p.1 * moment (p::tail) j := by
        rw [shift]
        have add (i : Nat) : moment (p::tail) i = p.2*p.1^i + moment tail i := by
          simp only [moment, List.map_cons, List.sum_cons]
        rw [add,add,Int.pow_succ]
        grind
      have ht := ih (removeAt p.1 tail) (by
        intro i hi
        simp only [removeAt,List.length_map] at hi
        rw [step,h _ (by simp; omega),h _ (by simp; omega)]
        simp) (by simpa [removeAt] using hn)
      intro i
      induction i with
      | zero => exact h 0 (by simp)
      | succ n inn =>
        have he := ht n
        rw [step,inn] at he
        simpa using he

theorem bins_needed (s : Bins) (k : Nat) (lo : ∀ i, i < k → moment s i = 0)
    (hi : moment s k ≠ 0) : k+1 ≤ s.length := by
  apply Classical.byContradiction
  intro h
  exact hi (vanish s (fun i hi => lo i (by omega)) k)
/-- No factor at t=0 here. It will be provided by the scaffold. -/
def balanced (depth : Nat) : Nat → Arm × Arm
  | 0 => ([(depth,1)], [])
  | t+1 =>
    let (a,b) := balanced depth t
    (doubleWays a ++ copies b (2^(t+1)), doubleWays b ++ copies a (2^(t+1)))

theorem balanced_gap (e d k : Nat) (x : Int) :
    ((2:Int)^e - 1) * (score e x (balanced d k).1 - score e x (balanced d k).2) =
    gap e (k+1) * x^d := by
  induction k with
  | zero => simp [balanced,score,term,gap,Int.one_pow]
  | succ k ih =>
    have hc : ((2:Nat) : Int) = 2 := by rfl
    simp only [balanced, score_append, double_score, copies_score, Int.natCast_pow, hc]
    rw [gap, Int.mul_assoc, ← ih]
    generalize (2:Int)^e = y
    generalize (2:Int)^(k+1) = z
    grind

/-- One fixed leaf at the first site, the second empty, the last two switched. -/
def single (n e d : Nat) (x fixed : Int) (support : Arm) : Int :=
  let a := support ++ (balanced d n).1
  let b := support ++ (balanced d n).2
  combined e x fixed [(1,1)] [] b a - combined e x fixed [(1,1)] [] a b

theorem single_formula (n e d : Nat) (x fixed : Int) (s : Arm) :
    single n e d x fixed s = x^(6+d) * gap e (n+1) := by
  have leaf : score e x [(1,1)] = x := by simp [score,term,Int.one_pow,Int.pow_one]
  have zero : score e x [] = 0 := by simp [score]
  simp only [single,core_swap,score_append,leaf,zero]
  have h := balanced_gap e d n x
  have hx : x^(6+d) = x^5*x*x^d := by rw [Int.pow_add,Int.pow_succ x 5]
  rw [hx]
  generalize (2:Int)^e = y at *
  generalize x^5 = z at *
  generalize x^d = w at *
  grind

theorem strict_single (n d : Nat) (s : Arm) :
    (∀ (e : Nat), e < n+1 → ∀ (x fixed : Int), single n e d x fixed s = 0) ∧
    (∀ fixed, 0 < single n (n+1) d 1 fixed s) := by
  constructor
  · intro e he x fixed
    rw [single_formula, below e _ he, Int.mul_zero]
  · intro fixed
    rw [single_formula,Int.one_pow,Int.one_mul]
    exact positive_gap _ _ (by omega)
/-- Coefficients in ascending order, evaluated by Horner's rule. -/
def atInt (t : Int) : List Int → Int
  | [] => 0
  | x::xs => x + t * atInt t xs

def step (q carry : Int) : List Int → List Int
  | [] => [carry]
  | x::xs => (carry - q*x) :: step q x xs

theorem step_spec (t q c : Int) (xs : List Int) :
    atInt t (step q c xs) = c + (t - q)*atInt t xs := by
  induction xs generalizing c with
  | nil => simp [step,atInt]
  | cons x xs ih =>
    simp only [step,atInt,ih]
    grind

theorem step_len (q c : Int) (xs : List Int) :
    (step q c xs).length = xs.length+1 := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp only [step,List.length_cons,ih]

def coefficients : Nat → List Int
  | 0 => [1]
  | t+1 => step (2^t) 0 (coefficients t)

theorem coeff_eval (k e : Nat) :
    atInt (2^e) (coefficients k) = gap e k := by
  induction k with
  | zero => simp [coefficients,atInt,gap]
  | succ k ih => rw [coefficients,step_spec,ih,gap,Int.zero_add]

theorem coeff_len (k : Nat) : (coefficients k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [coefficients,step_len,ih]

def bins (q : Int) : List Int → Bins
  | [] => []
  | x::xs => (q,x) :: bins (q*2) xs

theorem bins_len (q : Int) (xs : List Int) : (bins q xs).length = xs.length := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => simp only [bins,List.length_cons,ih]

theorem bins_spec (q : Int) (xs : List Int) (e : Nat) :
    moment (bins q xs) e = q^e * atInt (2^e) xs := by
  induction xs generalizing q with
  | nil => simp [bins,moment,atInt]
  | cons x xs ih =>
    rw [bins,atInt]
    change x * q^e + moment (bins (q*2) xs) e = _
    rw [ih, Int.mul_pow]
    generalize q^e = b
    generalize (2:Int)^e = t
    grind

def witness (k : Nat) : Bins := bins 1 (coefficients k)

theorem witness_spec (k e : Nat) :
    moment (witness k) e = gap e k := by
  rw [witness,bins_spec,Int.one_pow,Int.one_mul,coeff_eval]

/-- At distance 6+d the single-switch difference has a representation of
    minimum possible length, even among arbitrary integer-weighted bins. -/
theorem sharp (n d : Nat) (s : Arm) :
    (witness (n+1)).length = n+2 ∧
    (∀ e x f, single n e d x f s = x^(6+d) * moment (witness (n+1)) e) ∧
    (∀ b : Bins, (∀ e, moment b e = single n e d 1 0 s) → n+2 ≤ b.length) := by
  refine ⟨by rw [witness,bins_len,coeff_len], ?_, ?_⟩
  · intro e x f
    rw [single_formula,witness_spec]
  · intro b hb
    apply bins_needed b (n+1)
    · exact fun e he => (hb e).trans ((strict_single n d s).1 e he 1 0)
    · rw [hb (n+1)]
      have hp := (strict_single n d s).2 0
      omega

theorem small_table :
    witness 3 = [(1,-8),(2,14),(4,-7),(8,1)] := by
  decide +kernel
#print axioms strict_single
#print axioms bins_needed
#print axioms witness_spec
#print axioms sharp
#print axioms small_table
#print axioms core_swap
#print axioms rings_tie
#print axioms rings_second
#print axioms strict_moments
#print axioms core_pairs
#print axioms right_symmetry
#print axioms distances_preserved
#print axioms long_pair
#print axioms big_pair
#print axioms additional_pair
#print axioms shared_prediction
end Pyrene
