import TrimOps
/-! Integer combinations of translates with a common shift budget.
Repeated translates must be collected before the energy estimate. -/
namespace Geodesics.Trim
set_option autoImplicit false
set_option maxHeartbeats 1100000

inductive Hull (f : Vec) : Nat → Vec → Prop where
  | self : Hull f 0 f
  | pad {n x} : Hull f n x → Hull f (n+1) x
  | shift {n x} : Hull f n x → Hull f (n+1) (up x)
  | plus {n x y} : Hull f n x → Hull f n y → Hull f n (add x y)
  | times {n x} : Hull f n x → ∀ c, Hull f n (mul c x)

variable {f g x y : Vec} {n h : Nat}

theorem Hull.any (f : Vec) (n : Nat) : Hull f n f := by
  induction n with
  | zero => exact .self
  | succ _ ih => exact ih.pad

theorem Hull.none (f : Vec) (n : Nat) : Hull f n nilv := by
  have t : mul 0 f=nilv := by funext i;simp [mul,nilv]
  rw [←t];exact (Hull.any f n).times _

theorem Hull.minus (a : Hull f n x) (b : Hull f n y) : Hull f n (sub x y) := by
  rw [show sub x y=add x (mul (-1) y) by funext i;simp [add,mul,sub];omega]
  exact a.plus (b.times _)

theorem Hull.comp (a : Hull f h g) (b : Hull g n x) : Hull f (h+n) x := by
  induction b with
  | self => exact a
  | pad _ ih => exact ih.pad
  | shift _ ih => exact ih.shift
  | plus _ _ s t => exact s.plus t
  | times _ c ih => exact ih.times c

theorem Hull.deriv (a : Hull f n x) : Hull (der f) n (der x) := by
  induction a with
  | self => exact .self
  | pad _ ih => exact ih.pad
  | shift _ ih => rw [der_up];exact ih.shift
  | plus _ _ s t => rw [der_add];exact s.plus t
  | @times _ x _ c ih =>
    rw [show der (mul c x)=mul c (der x) by unfold der;rw [up_mul];funext i;simp only [mul,sub,Int.mul_sub]]
    exact ih.times c

theorem Hull.order (a : Hull f n x) (j : Nat) : Hull (jet j f) n (jet j x) := by
  induction j with
  | zero => exact a
  | succ _ ih => exact ih.deriv

theorem Hull.sumBox (f : Vec) (L : Nat) : Hull f L (box L f) := by
  induction L with
  | zero => exact Hull.none _ _
  | succ L ih => exact (Hull.any f _).plus ih.shift

theorem Hull.res (f : Vec) (L : Nat) : ∃ v, Hull f L v ∧ rest L f=der v := by
  induction L with
  | zero =>
    refine ⟨nilv,Hull.none _ _,?_⟩
    funext i;cases i <;> simp [rest,box,sub,der,up,mul,nilv]
  | succ L ih =>
    obtain ⟨u,hu,eq⟩:=ih
    refine ⟨add u (box L f),(hu.plus (Hull.sumBox f L)).pad,?_⟩
    rw [der_add,←eq]
    unfold rest;rw [box]
    funext i;simp only [add,sub,mul,der,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

def form (f : Vec) (n : Nat) (w : Vec) : Vec :=
  fun i => tot (n+1) fun j => w j*roll j f i

theorem Hull.collect (a : Hull f n g) : ∃ w, g=form f n w := by
  induction a with
  | self =>
    refine ⟨fun _ => 1,?_⟩
    funext i;simp [form,tot,roll]
  | @pad n x _ ih =>
    obtain ⟨w,e⟩:=ih
    refine ⟨fun i => if i<n+1 then w i else 0,?_⟩
    rw [e];funext i;unfold form
    change _=tot (n+1) _ + (if n+1<n+1 then w (n+1) else 0)*roll (n+1) f i
    rw [if_neg (Nat.lt_irrefl _),Int.zero_mul,Int.add_zero];apply ext
    intro j hj;simp only [if_pos hj]
  | @shift n x _ ih =>
    obtain ⟨w,e⟩:=ih
    refine ⟨up w,?_⟩
    rw [e];funext i;unfold form
    cases i with
    | zero =>
      rw [up,show (fun j => up w j*roll j f 0)=(fun _ => 0) by
            funext j;cases j <;> simp [up,roll],constant,Int.mul_zero]
    | succ i =>
      rw [up,show (fun j => up w j*roll j f (i+1))=up (fun j => w j*roll j f i) by
            funext j;cases j <;> simp [up,roll],tot_up]
  | plus _ _ s t =>
    obtain ⟨u,rfl⟩:=s;obtain ⟨v,rfl⟩:=t
    refine ⟨add u v,?_⟩
    funext i;simp only [add,form,Int.add_mul];rw [←Geodesics.Trim.plus]
  | times _ c ih =>
    obtain ⟨u,rfl⟩:=ih
    refine ⟨mul c u,?_⟩
    funext i;unfold mul form;rw [←scale];apply ext;intro j _
    simp only [Int.mul_assoc]
end Geodesics.Trim
