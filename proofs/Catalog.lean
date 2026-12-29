import Induce
/-!
Certificate checker for a finite census of connected subcubic graphs.
Arbitrary names, keys and suggested maps are untrusted. A key need only be
necessary for moment agreement. Every equality is checked against a full
histogram or against the explicitly exceptional pair. No injective encoding
assumption is needed. No assumption that an enumerator is complete is needed.
-/
namespace Geodesics.Census
open Pyrene Net
set_option autoImplicit false

variable {n : Nat}

def low (G H : Net) := ∀ d e, e<3 → G.atDistance d e = H.atDistance d e
def same (G H : Net) := ∀ d z, G.cell d z = H.cell d z

theorem all_moments (G H : Net) (he : ∀ d e, G.atDistance d e = H.atDistance d e) :
    same G H := by
  intro d z
  have a := invert (atLength G.histogram d) (atLength H.histogram d) [] (by
    intro i;change G.atDistance d i - H.atDistance d i = 0
    rw [he];omega) z
  change G.cell d z - H.cell d z = 0 at a
  omega

def rank (s : Arm) : Int := score 0 (2^8) s + (2:Int)^80*score 1 (2^8) s +
  (2:Int)^160*score 2 (2^8) s

theorem rank_eq (G H : Net) (h : low G H) : rank G.histogram = rank H.histogram := by
  have xs (e : Nat) (he : e<3) :
      score e (2^8) G.histogram = score e (2^8) H.histogram := by
    let l := lengths G.histogram e
    let r := lengths H.histogram e
    have z : ∀ q, coeff (l ++ opposite r) q=0 := by
      intro q
      rw [coeff_add,minus_coeff]
      by_cases b : ∃ d : Nat, q=2^d
      · obtain ⟨d,rfl⟩ := b
        simp only [l,r,lengths_coeff]
        change G.atDistance d e + -H.atDistance d e=0
        rw [h d e he];omega
      have outside (s : Arm) : q ∉ (lengths s e).map Prod.fst := by
        intro hq
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
        exact b ⟨_,rfl⟩
      rw [coeff_out l q (outside _),coeff_out r q (outside _)];rfl
    have a := zero_if_empty _ z 8
    rw [mom_add,minus_moment] at a
    simp only [l,r,lengths_spec] at a
    omega
  rw [rank,rank,xs _ (by decide : 0<3),xs _ (by decide : 1<3),xs _ (by decide : 2<3)]

structure Mark where
  code : Int
  payload : Option Arm
  deriving DecidableEq

def Meaning (G : Net) (m : Mark) : Prop :=
  rank G.histogram=m.code ∧
  match m.payload with
    | none => G.vertices.length=9 ∧ (Cages.A.Iso G ∨ Cages.B.Iso G)
    | some s => ∀ d e, G.atDistance d e = moment (atLength s d) e

def Ready (S : Shape n) (m : Mark) :=
  ∀ G : Net, G.vertices.length=n → Fits G S → Meaning G m

structure Card (n : Nat) where
  s : Shape n
  m : Mark
  useful : Ready s m

abbrev raw (S : Shape n) (D W : Fin n → Fin n → Nat) : Raw :=
  ⟨Fin n,List.finRange n,S,D,W⟩

theorem ready {S : Shape n} {D W : Fin n → Fin n → Nat} (ok : Valid (raw S D W))
    {a : Arm} {k : Int} (u : (Net.mk _ ok).histogram.Perm a)
    (v : rank a=k) : Ready S ⟨k,some a⟩ := by
  intro G h fit
  let T := Net.mk _ ok
  obtain ⟨f,inj,adj⟩:=fit
  have i : T.Iso G := ⟨f,inj,onto G f inj h,adj⟩
  have size : T.vertices.length=G.vertices.length :=
    List.length_finRange.trans h.symm
  have e : ∀ d e, G.atDistance d e = T.atDistance d e :=
    fun d e => (invariant_at_distance i size e d).symm
  constructor
  · change rank G.histogram = k
    rw [rank_eq G T (fun d r _ => e d r),← v]
    have z (j : Nat) : score j (2^8) T.histogram = score j (2^8) a := sum_perm (u.map _)
    rw [rank,rank,z,z,z]
  change ∀ d e, G.atDistance d e = moment (atLength a d) e
  intro d r
  rw [e]
  have t : (atLength T.histogram d).Perm (atLength a d) := u.map _
  exact sum_perm (t.map _)

def special : Mark := ⟨rank Cages.A.histogram,none⟩

def cardA : Card 9 := ⟨Cages.A.near,special,by
  intro G h fit
  obtain ⟨f,inj,adj⟩:=fit
  have i : Cages.A.Iso G := ⟨f,inj,onto G f inj h,adj⟩
  exact ⟨rank_eq G Cages.A (fun d e _ => (invariant_at_distance i h.symm e d).symm), h,.inl i⟩⟩

def cardB : Card 9 := ⟨Cages.B.near,special,by
  intro G h fit
  obtain ⟨f,inj,adj⟩:=fit
  have i : Cages.B.Iso G := ⟨f,inj,onto G f inj h,adj⟩
  have t : low G Cages.A := by
    intro d e he
    rw [← invariant_at_distance i h.symm]
    obtain ⟨a,b,c,_⟩ := Cages.separation d
    have : e=0 ∨ e=1 ∨ e=2 := by omega
    rcases this with rfl|rfl|rfl <;> exact (by first | exact a.symm | exact b.symm | exact c.symm)
  exact ⟨rank_eq _ _ t,h,.inr i⟩⟩

end Geodesics.Census
