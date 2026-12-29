import Iso

/-! The two 34-vertex graph examples. Bond types and hydrogens are not present. -/
namespace Geodesics.Rings
open Net Device
set_option autoImplicit false

def sq : Twig := ⟨diamond, 0, diamond_deg, by unfold Net.Free; decide +kernel⟩
def pent : Twig := ⟨pentagon, 0, pentagon_deg, by unfold Net.Free; decide +kernel⟩

def A := Device.four pent sq sq pent
def B := Device.four sq pent sq pent

theorem sizes : A.vertices.length = 34 ∧ B.vertices.length = 34 := by
  constructor <;> rfl

theorem degree_bound : A.Subcubic ∧ B.Subcubic :=
  ⟨four_degree_ok _ _ _ _,four_degree_ok _ _ _ _⟩

theorem twig_gap (e : Nat) (x : Int) :
    sq.row e x - pent.row e x = x^2 * (2^e - 2) := by
  have hs : sq.g.roster sq.v = [(0,1),(1,1),(2,2),(1,1)] := by decide +kernel
  have ht : pent.g.roster pent.v = [(0,1),(1,1),(2,1),(2,1),(1,1)] := by decide +kernel
  simp only [Twig.row,row_eval,hs,ht,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value]
  simp only [Int.natCast_one,Int.one_pow]
  generalize (2:Int)^e = y
  grind

theorem ordered (e : Nat) (x : Int) :
    A.total e x - B.total e x =
      2*x^11*((2:Int)^e-1)*(2^e-2)^2 := by
  have algebra (q : Int) :
      2*x^7*(q-1)*(x^2*(q-2))*(x^2*(q-2)) =
      2*x^11*(q-1)*(q-2)^2 := by grind
  rw [A,B,four_change,twig_gap]
  exact algebra _

theorem pair_formula (e : Nat) (x : Int) :
    A.index e x - B.index e x = x^11*((2:Int)^e-1)*(2^e-2)^2 := by
  have h := ordered e x
  rw [ordered_unordered,ordered_unordered,sizes.1,sizes.2,
      Int.mul_assoc 2,Int.mul_assoc 2] at h
  omega

theorem ring_moments (d : Nat) :
    A.atDistance d 0 = B.atDistance d 0 ∧
    A.atDistance d 1 = B.atDistance d 1 ∧
    A.atDistance d 2 - B.atDistance d 2 = (if d = 11 then 12 else 0) := by
  have k (e : Nat) := coefficient A.histogram B.histogram e 11 d
    (((2:Int)^e-1)*(2^e-2)^2) (fun x => by
        change A.index e x - B.index e x = _
        rw [pair_formula,Int.mul_assoc])
  unfold Net.atDistance
  have h0 := k 0
  have h1 := k 1
  have h2 := k 2
  have z : ((2:Int)^0-1)*(2^0-2)^2 = 0 := by decide
  have o : ((2:Int)^1-1)*(2^1-2)^2 = 0 := by decide
  have t : ((2:Int)^2-1)*(2^2-2)^2 = 12 := by decide
  rw [z,ite_self] at h0
  rw [o,ite_self] at h1
  rw [t] at h2
  exact ⟨by omega,by omega,h2⟩

theorem distinct : ¬A.Iso B := by
  intro h
  have h1 := Net.invariant h 2 1
  have h2 := ordered 2 1
  have k : 2*(1:Int)^11*(2^2-1)*(2^2-2)^2 = 24 := by decide
  rw [k] at h2
  omega
set_option maxHeartbeats 1500000 in
theorem checks : B.index 0 1 = 561 ∧ B.index 1 1 = 897 ∧ B.index 2 1 = 1875 := by
  decide +kernel
end Geodesics.Rings
