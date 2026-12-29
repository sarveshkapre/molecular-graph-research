import Sharp
/-!
Port exchange without any degree bound on substituents. We need this for
a four-valent carbon in the third empirical example.
-/
namespace Geodesics.Exchange
open Net Sum
set_option autoImplicit false
structure Rooted where
  g : Net
  v : g.V
def Rooted.row (A : Rooted) := A.g.row A.v

abbrev add (G : Net) (i : G.V) (A : Rooted) := bridge G A.g i A.v
abbrev both (G : Net) (i j : G.V) (A B : Rooted) :=
  add (add G i A) (inl j) B
theorem add_row (G : Net) (i j : G.V) (A : Rooted) (e : Nat) (x : Int) :
    (add G i A).row (inl j) e x = G.row j e x + G.weight i j e x * (x * A.row e x) :=
  row_left G A.g i A.v j e x

theorem single (G : Net) (i : G.V) (A : Rooted) (e : Nat) (x : Int) :
    (add G i A).index e x =
      G.index e x + A.g.index e x + x*G.row i e x*A.row e x := by
  have h := total_bridge G A.g i A.v e x
  have hv : (bridge G A.g i A.v).vertices.length =
      G.vertices.length + A.g.vertices.length := by
    change (G.vertices.map (@inl _ A.g.V) ++ A.g.vertices.map (@inr G.V _)).length = _
    simp
  rw [ordered_unordered,ordered_unordered,ordered_unordered,hv,Int.natCast_add] at h
  rw [add,Rooted.row]
  rw [Int.mul_assoc 2 x,Int.mul_assoc 2 (x*_)] at h
  omega

theorem swap (G : Net) (i j : G.V) (A B : Rooted) (e : Nat) (x : Int) :
    (both G i j A B).index e x - (both G i j B A).index e x =
      x*(G.row i e x - G.row j e x)*(A.row e x-B.row e x) := by
  have algebra (g u v a b p q z : Int) :
      g + u + x*p*a + v + x*(q+z*(x*a))*b -
      (g+v+x*p*b+u+x*(q+z*(x*b))*a) = x*(p-q)*(a-b) := by grind
  rw [both,both,single,single,single,single,add_row,add_row]
  exact algebra ..

def two (A : Rooted) (j : Fin 16) := both core 0 j A A
theorem delta (A : Rooted) (e : Nat) (x : Int) :
    (add core 0 A).row (inl 9) e x - (add core 0 A).row (inl 7) e x =
    x^6 * (2^e-1) * A.row e x := by
  rw [add_row,add_row,weight_sym core 0 9,weight_sym core 0 7,core_sym,core_09,core_07]
  have alg (a p y r : Int) : a + p*y*(x*r) - (a+p*(x*r)) = p*x*(y-1)*r := by grind
  rw [Int.pow_succ x 5]
  exact alg ..

theorem change_pair (A : Rooted) (e : Nat) (x : Int) :
    (two A 9).index e x - (two A 7).index e x =
      x^7*(2^e-1)*A.row e x*A.row e x := by
  have alg (v u a b y r : Int) (h : a-b=x^6*(y-1)*r) :
      v+u+x*a*r - (v+u+x*b*r) = x^7*(y-1)*r*r := by grind
  rw [two,two,both,both,single,single (add core 0 A) (inl 7)]
  exact alg _ _ _ _ _ _ (delta A e x)

def four (A B : Rooted) (U V : Rooted) :=
  both (both core 0 2 A B) (inl (inl 9)) (inl (inl 7)) U V

theorem change_four (A B U V : Rooted) (e : Nat) (x : Int) :
    (four A B U V).index e x - (four A B V U).index e x =
      x^7*(2^e-1)*(A.row e x-B.row e x)*(U.row e x-V.row e x) := by
  have aux : (both core 0 2 A B).row (inl (inl 9)) e x -
      (both core 0 2 A B).row (inl (inl 7)) e x =
      x^6*(2^e-1)*(A.row e x-B.row e x) := by
    have a (u v y p q : Int) (h : u-v=x^6*(y-1)*p) :
        u + x^5 * (x*q) - (v + x^5*y*(x*q)) = x^6*(y-1)*(p-q) := by grind
    unfold both
    rw [add_row _ _ _ B,add_row _ _ _ B]
    unfold add
    rw [weight_left,weight_left,
      weight_sym core 2 9,weight_sym core 2 7,core_29,core_27]
    exact a _ _ _ _ _ (delta A e x)
  rw [four,four,swap,aux,Int.pow_succ x 6]
  ac_rfl
end Geodesics.Exchange
