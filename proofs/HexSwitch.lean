import HexAdd

/-! The cap switch and its exact change for an arbitrary attachment. -/
namespace Geodesics.Hex
open Edge HexCaps
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
noncomputable section
abbrev probeA : Edge :=
  ⟨A,AP,AQ,ADegree.2.2.2.2.2.2,by unfold Net.Alternating;decide +kernel⟩
abbrev capA : Tile :=
  ⟨probeA,.first,ADegree.2.2.2.1,ADegree.2.2.2.2.1⟩
def exitA : Port probeA :=
  ⟨AW,AV,ADegree.2.2.2.2.2.1,by unfold Inside;decide +kernel,by unfold Inside;decide +kernel,
    ADegree.2.2.1,ADegree.2.1⟩

abbrev probeB : Edge :=
  ⟨B,BP,BQ,BDegree.2.2.2.2.2.2,by unfold Net.Alternating;decide +kernel⟩
abbrev capB : Tile :=
  ⟨probeB,.second,BDegree.2.2.2.1,BDegree.2.2.2.2.1⟩
def exitB : Port probeB :=
  ⟨BW,BV,BDegree.2.2.2.2.2.1,by unfold Inside;decide +kernel,by unfold Inside;decide +kernel,
    BDegree.2.2.1,BDegree.2.1⟩

theorem outlet : exitA.edge.readings.Perm exitB.edge.readings := by
  have p : (exitA.edge.g.vertices.map exitA.edge.ray).Perm
      (exitB.edge.g.vertices.map exitB.edge.ray) := sameOutlet
  exact (exitA.edge.full.symm.trans (p.trans exitB.edge.full)).cons_inv.cons_inv

theorem inlet : (probeA.readings++deficit).Perm (probeB.readings++surplus) := by
  have p : (probeA.g.vertices.map probeA.ray++deficit).Perm
      (probeB.g.vertices.map probeB.ray++surplus) := probeChange
  exact ((probeA.full.symm.append_right deficit).trans (p.trans
    (probeB.full.append_right surplus))).cons_inv.cons_inv

theorem closed (R : Tile) : Twin (capA.paste R exitA) (capB.paste R exitB) := by
  have x : probeA.ray exitA.x = probeB.ray exitB.x := by decide +kernel
  have y : probeA.ray exitA.y = probeB.ray exitB.y := by decide +kernel
  apply (capA.pasteRead R exitA).trans
  refine List.Perm.trans ?_ (capB.pasteRead R exitB).symm
  exact outlet.append (by rw [show capA.e.ray exitA.x=capB.e.ray exitB.x from x,
    show capA.e.ray exitA.y=capB.e.ray exitB.y from y])

def changeBy (s : List Ray) (f : Test) :=
  interact surplus s f-interact deficit s f

theorem switch (R : Tile) (n : Nat) (r : Cost R n) :
    Found (n+4) (fun f => score A f-score B f+changeBy R.e.readings f) := by
  refine ⟨_,_,?_,closed R,fun f => ?_⟩
  · have w:=pasteCost capA R exitA 5 n (by rfl) r
    rw [show 5+n-1=n+4 by omega] at w
    exact w
  · have e := interact_perm inlet (List.Perm.refl R.e.readings) f
    have k := capA.pasteVal R exitA f
    have l := capB.pasteVal R exitB f
    change _ = score A f-score B f+changeBy R.e.readings f
    rw [k,l]
    unfold changeBy
    simp only [interact,sum_append] at e ⊢
    omega

theorem change_append (s t : List Ray) (f : Test) :
    changeBy (s++t) f=changeBy s f+changeBy t f := by
  simp only [changeBy,interact,sum_append,sum_plus]
  omega

theorem increment {R S : Tile} {n : Nat} (r : Cost R n) (s : Cost S (n+1))
    {u : List Ray} (h : S.e.readings.Perm (R.e.readings++u)) :
    Found (2*n+9) (changeBy u) := by
  have w := (switch S (n+1) s).sub (switch R n r)
  rw [show n+1+4+(n+4)=2*n+9 by omega] at w
  apply w.congr
  intro f
  have q : changeBy S.e.readings f=changeBy (R.e.readings++u) f := by
    unfold changeBy
    rw [interact_perm (List.Perm.refl surplus) h,interact_perm (List.Perm.refl deficit) h]
  rw [q,change_append]
  omega

#print axioms increment
end
end Geodesics.Hex
