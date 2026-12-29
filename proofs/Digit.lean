import Abacus
namespace Geodesics.Abacus
open Sum Node Tube
set_option autoImplicit false
noncomputable section
open Classical
variable (A : State) (c : Bool)

theorem gate : (graph A c).Root (inl A.s) (depth A) (ways A c) where
  zero := by
    rintro (v|v)
    · change A.d v=0 ↔ inl (β:=Node) v=inl A.s
      simp [A.cert.zero]
    · cases v <;> simp [depth,graph,V]
  lip := by intro v u h;have := slope A c v u h;omega
  pos := by
    rintro (v|v)
    · exact A.cert.pos v
    · have := A.cert.pos A.a
      cases v <;> simp only [ways] <;> omega
  flow := by
    rintro (v|v)
    · have aux : ((tail A c v).map fun u =>
          step (depth A u) (ways A c u) (A.d v)).sum=0 := by
        have h:= A.last v
        unfold tail
        repeat' first | split | simp [step,depth,show A.d A.a+1+1≠A.d v by omega]
      change A.w v = initial (A.d v) +
         (((A.B.near v).map inl ++ tail A c v).map fun u =>
            step (depth A u) (ways A c u) (A.d v)).sum
      rw [List.map_append,List.sum_append,aux,Nat.add_zero,List.map_map]
      exact A.cert.flow v
    · change ways A c (inr v) = initial (depth A (inr v)) + incomingAt (near A c) (depth A) (ways A c) (inr v)
      cases c <;> cases v <;> simp [ways,initial,incomingAt,depth,near,step,A.sync,A.unit] <;> omega

theorem start_deg : (near A c (inl A.s)).length≤2 := by
  have p:=A.diff
  have h:=(A.cert.zero A.s).mpr rfl
  have s:A.s≠A.a:=by intro a;rw [a] at h;omega
  have t:A.s≠A.b:=by intro a;rw [a,A.sync] at h;omega
  simpa [near,tail,s,t] using A.start

def push : State where
  B := graph A c
  s := inl A.s
  a := inr acc
  b := inr wire
  ab := by intro h; cases h
  d := depth A
  w := ways A c
  cert := gate A c
  rise := slope A c
  deg := degree A c
  start := start_deg A c
  accept := Nat.le_refl 1
  supply := Nat.le_refl 1
  unit := rfl
  sync := rfl
  diff := Nat.succ_pos _
  last := by
    rintro (v|v)
    · change A.d v≤A.d A.a + 3
      have := A.last v;omega
    · cases v <;> simp [depth] <;> omega

theorem push_size : (push A c).B.vertices.length = A.B.vertices.length+7 := by
  change (A.B.vertices.map (@inl A.B.V Node) ++ fresh.map inr).length = _
  simp [fresh]

def tube : Tube where
  g := A.B.net A.cert.connected
  a := A.s
  b := A.a
  diff := by intro h;have := (A.cert.zero A.a).mpr h.symm; have := A.diff; omega
  small := A.deg
  front := A.start
  back := Nat.le_trans A.accept (by decide)
  alt := coloring _ _ A.rise
  bounded := by intro v;rw [(A.cert.correct _ v).1,(A.cert.correct _ A.a).1];exact A.last v

theorem fill (k q : Nat) (lo : 2^k≤q) (hi : q<2^(k+1)) :
    ∃ T : State, T.w T.a=q ∧ T.d T.a=3*k+1 ∧ T.B.vertices.length=7*k+3 := by
  induction k generalizing q with
  | zero =>
    have h : q=1:=by simp at lo hi;omega
    exact ⟨start,h.symm,rfl,rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ] at lo hi
    obtain ⟨T,v,d,n⟩:=ih (q/2) (by omega) (by omega)
    let bit:=decide (q%2=1)
    have h : bit.toNat=q%2 := by
      by_cases t : q%2=1
      · simp [bit,t]
      · have t':q%2=0:=by omega
        simp [bit,t']
    refine ⟨push T bit,?_,?_,?_⟩
    · change 2*T.w T.a + bit.toNat = q
      omega
    · change T.d T.a+3=_
      omega
    · rw [push_size,n];omega

/-- Any q in the given bit budget, both ports free and all vertices
at most as far from the source as the target. -/
theorem represent (k q : Nat) (p : 0<q) (u : q<2^k) :
    ∃ T : Tube, T.span=3*k+1 ∧ T.number=q ∧ T.size≤7*k+3 := by
  let j:=q.log2
  have a : j<k := (Nat.log2_lt (by omega)).mpr u
  obtain ⟨A,e,d,s⟩:=fill j q (Nat.log2_self_le (by omega)) Nat.lt_log2_self
  have v : (tube A).span=3*j+1:=((A.cert.correct _ A.a).1).trans d
  have w : (tube A).number=q:=((A.cert.correct _ A.a).2).trans e
  have g : (tube A).size=7*j+3:=s
  let b:=3*k-3*j-2
  obtain ⟨h,i,l⟩:=line_spec b
  refine ⟨cat (line b) (tube A),?_,?_,?_⟩
  · rw [cat_span,v,h];unfold b;omega
  · rw [cat_num,w,i,Nat.one_mul]
  · rw [cat_size,g,l];unfold b;omega

end
end Geodesics.Abacus
