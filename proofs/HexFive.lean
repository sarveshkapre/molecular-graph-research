import HexSwitch
namespace Geodesics.Hex
open Edge HexCaps
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
noncomputable section
abbrev probeE : Edge :=
  ⟨E,EP,EQ,EDegree.2.2.2.2.2.2,by unfold Net.Alternating;decide +kernel⟩
abbrev capE : Tile :=
  ⟨probeE,.third,EDegree.2.2.2.1,EDegree.2.2.2.2.1⟩
def exitE : Port probeE :=
  ⟨EW,EV,EDegree.2.2.2.2.2.1,by unfold Inside;decide +kernel,by unfold Inside;decide +kernel,
    EDegree.2.2.1,EDegree.2.1⟩

abbrev probeF : Edge :=
  ⟨F,FP,FQ,FDegree.2.2.2.2.2.2,by unfold Net.Alternating;decide +kernel⟩
abbrev capF : Tile :=
  ⟨probeF,.fourth,FDegree.2.2.2.1,FDegree.2.2.2.2.1⟩
def exitF : Port probeF :=
  ⟨FW,FV,FDegree.2.2.2.2.2.1,by unfold Inside;decide +kernel,by unfold Inside;decide +kernel,
    FDegree.2.2.1,FDegree.2.1⟩

theorem outlet5 : exitE.edge.readings.Perm exitF.edge.readings := by
  have p : (exitE.edge.g.vertices.map exitE.edge.ray).Perm
      (exitF.edge.g.vertices.map exitF.edge.ray) := sameOutlet5
  exact (exitE.edge.full.symm.trans (p.trans exitF.edge.full)).cons_inv.cons_inv

theorem inlet5 : (probeE.readings++deficit5).Perm (probeF.readings++surplus5) := by
  have p : (probeE.g.vertices.map probeE.ray++deficit5).Perm
      (probeF.g.vertices.map probeF.ray++surplus5) := probeChange5
  exact ((probeE.full.symm.append_right deficit5).trans (p.trans
    (probeF.full.append_right surplus5))).cons_inv.cons_inv

theorem closed5 (R : Tile) : Twin (capE.paste R exitE) (capF.paste R exitF) := by
  have x : probeE.ray exitE.x = probeF.ray exitF.x := by decide +kernel
  have y : probeE.ray exitE.y = probeF.ray exitF.y := by decide +kernel
  apply (capE.pasteRead R exitE).trans
  refine List.Perm.trans ?_ (capF.pasteRead R exitF).symm
  exact outlet5.append (by rw [show capE.e.ray exitE.x=capF.e.ray exitF.x from x,
    show capE.e.ray exitE.y=capF.e.ray exitF.y from y])

def changeBy5 (s : List Ray) (f : Test) :=
  interact surplus5 s f-interact deficit5 s f

theorem switch5 (R : Tile) (n : Nat) (r : Cost R n) :
    Found (n+5) (fun f => score E f-score F f+changeBy5 R.e.readings f) := by
  refine ⟨_,_,?_,closed5 R,fun f => ?_⟩
  · have w:=pasteCost capE R exitE 6 n (by rfl) r
    rw [show 6+n-1=n+5 by omega] at w
    exact w
  · have e := interact_perm inlet5 (List.Perm.refl R.e.readings) f
    have k := capE.pasteVal R exitE f
    have l := capF.pasteVal R exitF f
    change _ = score E f-score F f+changeBy5 R.e.readings f
    rw [k,l]
    unfold changeBy5
    simp only [interact,sum_append] at e ⊢
    omega

theorem change_append5 (s t : List Ray) (f : Test) :
    changeBy5 (s++t) f=changeBy5 s f+changeBy5 t f := by
  simp only [changeBy5,interact,sum_append,sum_plus]
  omega

theorem increment5 {R S : Tile} {n : Nat} (r : Cost R n) (s : Cost S (n+1))
    {u : List Ray} (h : S.e.readings.Perm (R.e.readings++u)) :
    Found (2*n+11) (changeBy5 u) := by
  have w := (switch5 S (n+1) s).sub (switch5 R n r)
  rw [show n+1+5+(n+5)=2*n+11 by omega] at w
  apply w.congr
  intro f
  have q : changeBy5 S.e.readings f=changeBy5 (R.e.readings++u) f := by
    unfold changeBy5
    rw [interact_perm (List.Perm.refl surplus5) h,interact_perm (List.Perm.refl deficit5) h]
  rw [q,change_append5]
  omega


#print axioms increment5
end
end Geodesics.Hex
