import Identify
namespace Geodesics.LocalRoutes
set_option autoImplicit false
noncomputable section
open Classical
variable {G : Net} {x y : G.V}

def Pred (G : Net) (x y : G.V) (n : Nat) :=
  (G.near y).filter fun a => decide (G.D x a=n)

theorem count_pred {n : Nat} (d : G.D x y=n+1)
    (h : ∀ a, G.D x a=n → G.W x a=1) :
    G.W x y=(Pred G x y n).length := by
  rw [G.ok.flow]
  unfold incoming initial Pred
  rw [d,if_neg (Nat.succ_ne_zero n),Nat.zero_add]
  generalize G.near y=l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons,ih]
    by_cases q : G.D x a=n
    · simp [step,q,h a q,Nat.add_comm]
    · simp [step,q]

theorem pair_pred {n : Nat} (d : G.D x y=n+1)
    (h : ∀ a, G.D x a=n → G.W x a=1) (u : 2≤G.W x y) :
    ∃ a b, a∈G.near y ∧ b∈G.near y ∧ G.D x a=n ∧ G.D x b=n ∧ a≠b := by
  rw [count_pred d h] at u
  have hd : (Pred G x y n).Nodup:=(G.ok.simple _).filter _
  match e:Pred G x y n with
  | [] | [_] => rw [e] at u;simp at u
  | a::b::l =>
    have ha : a∈Pred G x y n:=by rw [e];simp
    have hb : b∈Pred G x y n:=by rw [e];simp
    simp only [Pred,List.mem_filter,decide_eq_true_eq] at ha hb
    rw [e] at hd
    exact ⟨a,b,ha.1,hb.1,ha.2,hb.2,fun eq =>
      (List.nodup_cons.mp hd).1 (by rw [eq];simp)⟩

theorem triple_pred {n : Nat} (d : G.D x y=n+1)
    (h : ∀ a, G.D x a=n → G.W x a=1) (u : 3≤G.W x y) :
    ∃ a b c, a∈G.near y ∧ b∈G.near y ∧ c∈G.near y ∧
      G.D x a=n ∧ G.D x b=n ∧ G.D x c=n ∧ a≠b ∧ b≠c ∧ a≠c := by
  rw [count_pred d h] at u
  have hd : (Pred G x y n).Nodup:=(G.ok.simple _).filter _
  match e:Pred G x y n with
  | [] | [_] | [_,_] => rw [e] at u;simp at u
  | a::b::c::l =>
    have ha : a∈Pred G x y n:=by rw [e];simp
    have hb : b∈Pred G x y n:=by rw [e];simp
    have hc : c∈Pred G x y n:=by rw [e];simp
    simp only [Pred,List.mem_filter,decide_eq_true_eq] at ha hb hc
    rw [e] at hd
    simp only [List.nodup_cons,List.mem_cons,not_or] at hd
    exact ⟨a,b,c,ha.1,hb.1,hc.1,ha.2,hb.2,hc.2,hd.1.1,hd.2.1.1,hd.1.2.1⟩

theorem down {n : Nat} (d : G.D x y=n+1) :
    ∃ a∈G.near y, G.D x a=n := by
  have ne : x≠y:=by intro e;subst y;rw [G.selfD] at d;omega
  obtain ⟨a,k,e⟩:=Census.precursor G x y ne
  have t:=G.ok.lip x y a k
  exact ⟨a,k,by omega⟩

theorem first (d : G.D x y=1) : x∈G.near y := by
  obtain ⟨a,e,h⟩:=down (n:=0) d
  rwa [(G.ok.zero _ _).mp h]

theorem first_unit (d : G.D x y=1) : G.W x y=1 := (unit (first d)).2
end
end Geodesics.LocalRoutes
