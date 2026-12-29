import Std

/-!
A certificate for an ordinary finite simple connected undirected graph.
Only the adjacency list supplies walk counts. The distance and count tables
are checked locally and then proved correct for ALL lengths up to first arrival.
-/
namespace Geodesics
set_option autoImplicit false

structure Raw where
  V : Type
  vertices : List V
  near : V → List V
  D : V → V → Nat
  W : V → V → Nat

/-- Put one unit at distance zero, then propagate only along predecessor edges. -/
def step (d w : Nat) (r : Nat) := if d + 1 = r then w else 0
def initial (r : Nat) : Nat := if r = 0 then 1 else 0
def incoming (G : Raw) (s t : G.V) :=
  ((G.near t).map (fun u => step (G.D s u) (G.W s u) (G.D s t))).sum

structure Valid (G : Raw) : Prop where
  all : ∀ v, v ∈ G.vertices
  once : G.vertices.Nodup
  simple : ∀ t, (G.near t).Nodup
  noLoops : ∀ t, t ∉ G.near t
  undirected : ∀ t u, u ∈ G.near t ↔ t ∈ G.near u
  zero : ∀ s t, G.D s t = 0 ↔ s = t
  symD : ∀ s t, G.D s t = G.D t s
  symW : ∀ s t, G.W s t = G.W t s
  pos : ∀ s t, 0 < G.W s t
  lip : ∀ s t u, u ∈ G.near t → G.D s t ≤ G.D s u + 1
  flow : ∀ s t, G.W s t = initial (G.D s t) + incoming G s t

structure Net extends Raw where
  ok : Valid toRaw

namespace Net
variable (G : Net)

noncomputable section
open Classical
/-- Last-step decomposition counts length-n walks with the given endpoints. -/
def walks (s t : G.V) : Nat → Nat
  | 0 => if s = t then 1 else 0
  | n+1 => ((G.near t).map (fun u => walks s u n)).sum

theorem no_earlier (s t : G.V) (n : Nat) (hn : n < G.D s t) :
    G.walks s t n = 0 := by
  induction n generalizing t with
  | zero =>
    have ne : s ≠ t := fun h => by have := (G.ok.zero s t).2 h; omega
    simp [walks,ne]
  | succ n ih =>
    rw [walks]
    have h : (G.near t).map (fun u => G.walks s u n) = (G.near t).map (fun _ => (0 : Nat)) :=
      List.map_congr_left fun u hu => ih u (by have := G.ok.lip s t u hu; omega)
    rw [h]
    generalize G.near t = l
    clear hn
    induction l with
    | nil => rfl
    | cons v l hl => simpa using hl

theorem selfD (t : G.V) : G.D t t = 0 := (G.ok.zero t t).2 rfl
theorem selfW (t : G.V) : G.W t t = 1 := by
  have h := G.ok.flow t t
  unfold incoming at h
  rw [G.selfD] at h
  have z : ∀ l : List G.V, (l.map (fun u => step (G.D t u) (G.W t u) 0)).sum = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons v l ih => simp only [List.map_cons,List.sum_cons,ih]; simp [step]
  rw [z] at h
  exact h

theorem first_count (s t : G.V) (n : Nat) (hn : G.D s t = n) :
    G.walks s t n = G.W s t := by
  induction n generalizing t with
  | zero =>
    have h := (G.ok.zero s t).1 hn
    subst t
    simp [walks,G.selfW]
  | succ n ih =>
    rw [walks,G.ok.flow]
    unfold incoming
    rw [hn]
    have h0 : initial (n+1) = 0 := by simp [initial]
    rw [h0, Nat.zero_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u hu
    have := G.ok.lip s t u hu
    by_cases h : G.D s u = n
    · rw [ih u h]; simp [step,h]
    · rw [G.no_earlier s u n (by omega)]
      simp [step,h]

/-- Each vertex pair is connected. First length is D, with W shortest walks. -/
theorem certified (s t : G.V) :
    (∀ n, n < G.D s t → G.walks s t n = 0) ∧
    G.walks s t (G.D s t) = G.W s t ∧ 0 < G.W s t :=
  ⟨G.no_earlier s t,G.first_count s t _ rfl,G.ok.pos s t⟩
end

/-- The same parity on no edge is a convenient stronger certificate. -/
def Alternating : Prop := ∀ s t u, u ∈ G.near t →
  G.D s t = G.D s u + 1 ∨ G.D s u = G.D s t + 1

def Subcubic : Prop := ∀ v, (G.near v).length ≤ 3
def Free (v : G.V) := (G.near v).length ≤ 2
end Net
end Geodesics
