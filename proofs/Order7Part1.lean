import Forest

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000

def v7_50S : Shape 7 := fun i => ([[1,2,3],[0,4],[0,5,6],[0,5,6],[1],[2,3,6],[2,3,5]] : List (List (Fin 7))).getD i.val []
def v7_50D (i j : Fin 7) : Nat := (([[0,1,1,1,2,2,2],[1,0,2,2,1,3,3],[1,2,0,2,3,1,1],[1,2,2,0,3,1,1],[2,1,3,3,0,4,4],[2,3,1,1,4,0,1],[2,3,1,1,4,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v7_50W (i j : Fin 7) : Nat := (([[1,1,1,1,1,2,2],[1,1,1,1,1,2,2],[1,1,1,3,1,1,1],[1,1,3,1,1,1,1],[1,1,1,1,1,2,2],[2,2,1,1,2,1,1],[2,2,1,1,2,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v7_50V : Valid (raw v7_50S v7_50D v7_50W) := by constructor <;> decide +kernel
def v7_50A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,3),(3,1),(3,1),(3,2),(3,2),(4,2),(4,2)]
theorem v7_50U : (Net.mk _ v7_50V).histogram.Perm v7_50A := by decide +kernel
def v7_50 : Card 7 := ⟨v7_50S,⟨50463932156357843099496943276756132014445014673664405539072,some v7_50A⟩,ready v7_50V v7_50U (by decide +kernel)⟩

def v7_51S : Shape 7 := fun i => ([[1,2,3],[0,4,6],[0,6],[0,6],[1,5],[4],[1,2,3]] : List (List (Fin 7))).getD i.val []
def v7_51D (i j : Fin 7) : Nat := (([[0,1,1,1,2,3,2],[1,0,2,2,1,2,1],[1,2,0,2,3,4,1],[1,2,2,0,3,4,1],[2,1,3,3,0,1,2],[3,2,4,4,1,0,3],[2,1,1,1,2,3,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v7_51W (i j : Fin 7) : Nat := (([[1,1,1,1,1,1,3],[1,1,2,2,1,1,1],[1,2,1,2,2,2,1],[1,2,2,1,2,2,1],[1,1,2,2,1,1,1],[1,1,2,2,1,1,1],[3,1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v7_51V : Valid (raw v7_51S v7_51D v7_51W) := by constructor <;> decide +kernel
def v7_51A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,3),(3,1),(3,1),(3,2),(3,2),(4,2),(4,2)]
theorem v7_51U : (Net.mk _ v7_51V).histogram.Perm v7_51A := by decide +kernel
def v7_51 : Card 7 := ⟨v7_51S,⟨50464314906098640415000385803527749256391173656644583622656,some v7_51A⟩,ready v7_51V v7_51U (by decide +kernel)⟩

def v7_52S : Shape 7 := fun i => ([[1,2,3],[0,4,6],[0,6],[0],[1,5],[4,6],[1,2,5]] : List (List (Fin 7))).getD i.val []
def v7_52D (i j : Fin 7) : Nat := (([[0,1,1,1,2,3,2],[1,0,2,2,1,2,1],[1,2,0,2,3,2,1],[1,2,2,0,3,4,3],[2,1,3,3,0,1,2],[3,2,2,4,1,0,1],[2,1,1,3,2,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v7_52W (i j : Fin 7) : Nat := (([[1,1,1,1,1,3,2],[1,1,2,1,1,2,1],[1,2,1,1,3,1,1],[1,1,1,1,1,3,2],[1,1,3,1,1,1,2],[3,2,1,3,1,1,1],[2,1,1,2,2,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v7_52V : Valid (raw v7_52S v7_52D v7_52W) := by constructor <;> decide +kernel
def v7_52A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2),(3,1),(3,2),(3,3),(3,3),(4,3)]
theorem v7_52U : (Net.mk _ v7_52V).histogram.Perm v7_52A := by decide +kernel
def v7_52 : Card 7 := ⟨v7_52S,⟨57059792590100209589160116690176262681517704895083391223808,some v7_52A⟩,ready v7_52V v7_52U (by decide +kernel)⟩

def v7_53S : Shape 7 := fun i => ([[1,2,3],[0,4,6],[0,5,6],[0,5,6],[1],[2,3],[1,2,3]] : List (List (Fin 7))).getD i.val []
def v7_53D (i j : Fin 7) : Nat := (([[0,1,1,1,2,2,2],[1,0,2,2,1,3,1],[1,2,0,2,3,1,1],[1,2,2,0,3,1,1],[2,1,3,3,0,4,2],[2,3,1,1,4,0,2],[2,1,1,1,2,2,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v7_53W (i j : Fin 7) : Nat := (([[1,1,1,1,1,2,3],[1,1,2,2,1,4,1],[1,2,1,3,2,1,1],[1,2,3,1,2,1,1],[1,1,2,2,1,4,1],[2,4,1,1,4,1,2],[3,1,1,1,1,2,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v7_53V : Valid (raw v7_53S v7_53D v7_53W) := by constructor <;> decide +kernel
def v7_53A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2),(2,3),(2,3),(3,2),(3,2),(3,4),(4,4)]
theorem v7_53U : (Net.mk _ v7_53V).histogram.Perm v7_53A := by decide +kernel
def v7_53 : Card 7 := ⟨v7_53S,⟨101025557536146114203313886784566471091967001405319446792448,some v7_53A⟩,ready v7_53V v7_53U (by decide +kernel)⟩

def v7_54S : Shape 7 := fun i => ([[1,2,6],[0,3,6],[0,4],[1,5],[2],[3],[0,1]] : List (List (Fin 7))).getD i.val []
def v7_54D (i j : Fin 7) : Nat := (([[0,1,1,2,2,3,1],[1,0,2,1,3,2,1],[1,2,0,3,1,4,2],[2,1,3,0,4,1,2],[2,3,1,4,0,5,3],[3,2,4,1,5,0,3],[1,1,2,2,3,3,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v7_54W (i j : Fin 7) : Nat := (([[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v7_54V : Valid (raw v7_54S v7_54D v7_54W) := by constructor <;> decide +kernel
def v7_54A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1),(3,1),(3,1),(4,1),(4,1),(5,1)]
theorem v7_54U : (Net.mk _ v7_54V).histogram.Perm v7_54A := by decide +kernel
def v7_54 : Card 7 := ⟨v7_54S,⟨1619615424677871666983603592465367447056561080482037246592768,some v7_54A⟩,ready v7_54V v7_54U (by decide +kernel)⟩

def v7_55S : Shape 7 := fun i => ([[1,2,6],[0,3],[0,4,6],[1,5],[2],[3],[0,2]] : List (List (Fin 7))).getD i.val []
def v7_55D (i j : Fin 7) : Nat := (([[0,1,1,2,2,3,1],[1,0,2,1,3,2,2],[1,2,0,3,1,4,1],[2,1,3,0,4,1,3],[2,3,1,4,0,5,2],[3,2,4,1,5,0,4],[1,2,1,3,2,4,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v7_55W (i j : Fin 7) : Nat := (([[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v7_55V : Valid (raw v7_55S v7_55D v7_55W) := by constructor <;> decide +kernel
def v7_55A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1),(3,1),(4,1),(4,1),(4,1),(5,1)]
theorem v7_55U : (Net.mk _ v7_55V).histogram.Perm v7_55A := by decide +kernel
def v7_55 : Card 7 := ⟨v7_55S,⟨1625868006484604493525705653508155157456901494207099699595008,some v7_55A⟩,ready v7_55V v7_55U (by decide +kernel)⟩

def v7_56S : Shape 7 := fun i => ([[1,2,3],[0,4],[0,5],[0],[1,6],[2],[4]] : List (List (Fin 7))).getD i.val []
def v7_56D (i j : Fin 7) : Nat := (([[0,1,1,1,2,2,3],[1,0,2,2,1,3,2],[1,2,0,2,3,1,4],[1,2,2,0,3,3,4],[2,1,3,3,0,4,1],[2,3,1,3,4,0,5],[3,2,4,4,1,5,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v7_56W (i j : Fin 7) : Nat := (([[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v7_56V : Valid (raw v7_56S v7_56D v7_56W) := by constructor <;> decide +kernel
def v7_56A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1),(3,1),(3,1),(4,1),(4,1),(4,1),(5,1)]
theorem v7_56U : (Net.mk _ v7_56V).histogram.Perm v7_56A := by decide +kernel
def v7_56 : Card 7 := ⟨v7_56S,⟨1625892526039113928590728240020728345347112790080014449509888,some v7_56A⟩,ready v7_56V v7_56U (by decide +kernel)⟩

def v7_57S : Shape 7 := fun i => ([[1,2],[0,3],[0,4,6],[1,5],[2,6],[3],[2,4]] : List (List (Fin 7))).getD i.val []
def v7_57D (i j : Fin 7) : Nat := (([[0,1,1,2,2,3,2],[1,0,2,1,3,2,3],[1,2,0,3,1,4,1],[2,1,3,0,4,1,4],[2,3,1,4,0,5,1],[3,2,4,1,5,0,5],[2,3,1,4,1,5,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v7_57W (i j : Fin 7) : Nat := (([[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v7_57V : Valid (raw v7_57S v7_57D v7_57W) := by constructor <;> decide +kernel
def v7_57A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1),(3,1),(4,1),(4,1),(4,1),(5,1),(5,1)]
theorem v7_57U : (Net.mk _ v7_57V).histogram.Perm v7_57A := by decide +kernel
def v7_57 : Card 7 := ⟨v7_57S,⟨3232805954962623464949615427680545119838139151289263646377728,some v7_57A⟩,ready v7_57V v7_57U (by decide +kernel)⟩

def v7_58S : Shape 7 := fun i => ([[1,2,3],[0,4],[0],[0],[1,5],[4,6],[5]] : List (List (Fin 7))).getD i.val []
def v7_58D (i j : Fin 7) : Nat := (([[0,1,1,1,2,3,4],[1,0,2,2,1,2,3],[1,2,0,2,3,4,5],[1,2,2,0,3,4,5],[2,1,3,3,0,1,2],[3,2,4,4,1,0,1],[4,3,5,5,2,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v7_58W (i j : Fin 7) : Nat := (([[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v7_58V : Valid (raw v7_58S v7_58D v7_58W) := by constructor <;> decide +kernel
def v7_58A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1),(3,1),(4,1),(4,1),(4,1),(5,1),(5,1)]
theorem v7_58U : (Net.mk _ v7_58V).histogram.Perm v7_58A := by decide +kernel
def v7_58 : Card 7 := ⟨v7_58S,⟨3232806050369450349910957928017169918234599117421064871085568,some v7_58A⟩,ready v7_58V v7_58U (by decide +kernel)⟩

def v7_59S : Shape 7 := fun i => ([[1,2,6],[0,3],[0,4,6],[1,5],[2,6],[3],[0,2,4]] : List (List (Fin 7))).getD i.val []
def v7_59D (i j : Fin 7) : Nat := (([[0,1,1,2,2,3,1],[1,0,2,1,3,2,2],[1,2,0,3,1,4,1],[2,1,3,0,4,1,3],[2,3,1,4,0,5,1],[3,2,4,1,5,0,4],[1,2,1,3,1,4,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v7_59W (i j : Fin 7) : Nat := (([[1,1,1,1,2,1,1],[1,1,1,1,2,1,1],[1,1,1,1,1,1,1],[1,1,1,1,2,1,1],[2,2,1,2,1,2,1],[1,1,1,1,2,1,1],[1,1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v7_59V : Valid (raw v7_59S v7_59D v7_59W) := by constructor <;> decide +kernel
def v7_59A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,2),(3,1),(3,1),(3,1),(3,2),(4,1),(4,1),(4,2),(5,2)]
theorem v7_59U : (Net.mk _ v7_59V).histogram.Perm v7_59A := by decide +kernel
def v7_59 : Card 7 := ⟨v7_59S,⟨6465587196189783952501120275752666252616009670847616711460864,some v7_59A⟩,ready v7_59V v7_59U (by decide +kernel)⟩

def v7_60S : Shape 7 := fun i => ([[1,2,3],[0,4],[0,6],[0,6],[1,5],[4],[2,3]] : List (List (Fin 7))).getD i.val []
def v7_60D (i j : Fin 7) : Nat := (([[0,1,1,1,2,3,2],[1,0,2,2,1,2,3],[1,2,0,2,3,4,1],[1,2,2,0,3,4,1],[2,1,3,3,0,1,4],[3,2,4,4,1,0,5],[2,3,1,1,4,5,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v7_60W (i j : Fin 7) : Nat := (([[1,1,1,1,1,1,2],[1,1,1,1,1,1,2],[1,1,1,2,1,1,1],[1,1,2,1,1,1,1],[1,1,1,1,1,1,2],[1,1,1,1,1,1,2],[2,2,1,1,2,2,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v7_60V : Valid (raw v7_60S v7_60D v7_60W) := by constructor <;> decide +kernel
def v7_60A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(3,1),(3,1),(3,1),(3,2),(4,1),(4,1),(4,2),(5,2)]
theorem v7_60U : (Net.mk _ v7_60V).histogram.Perm v7_60A := by decide +kernel
def v7_60 : Card 7 := ⟨v7_60S,⟨6465587578939524749816623718279437869857955829830596889544448,some v7_60A⟩,ready v7_60V v7_60U (by decide +kernel)⟩

def v7_61S : Shape 7 := fun i => ([[1,2,6],[0,3,6],[0,4,6],[1,5],[2],[3],[0,1,2]] : List (List (Fin 7))).getD i.val []
def v7_61D (i j : Fin 7) : Nat := (([[0,1,1,2,2,3,1],[1,0,2,1,3,2,1],[1,2,0,3,1,4,1],[2,1,3,0,4,1,2],[2,3,1,4,0,5,2],[3,2,4,1,5,0,3],[1,1,1,2,2,3,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v7_61W (i j : Fin 7) : Nat := (([[1,1,1,1,1,1,1],[1,1,2,1,2,1,1],[1,2,1,2,1,2,1],[1,1,2,1,2,1,1],[1,2,1,2,1,2,1],[1,1,2,1,2,1,1],[1,1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v7_61V : Valid (raw v7_61S v7_61D v7_61W) := by constructor <;> decide +kernel
def v7_61A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,2),(3,1),(3,1),(3,2),(3,2),(4,2),(4,2),(5,2)]
theorem v7_61U : (Net.mk _ v7_61V).histogram.Perm v7_61A := by decide +kernel
def v7_61 : Card 7 := ⟨v7_61S,⟨6478215055227490180812046702673435634949517992147141230200832,some v7_61A⟩,ready v7_61V v7_61U (by decide +kernel)⟩

def v7_62S : Shape 7 := fun i => ([[1,2,3],[0,4],[0,5],[0,5],[1],[2,3,6],[5]] : List (List (Fin 7))).getD i.val []
def v7_62D (i j : Fin 7) : Nat := (([[0,1,1,1,2,2,3],[1,0,2,2,1,3,4],[1,2,0,2,3,1,2],[1,2,2,0,3,1,2],[2,1,3,3,0,4,5],[2,3,1,1,4,0,1],[3,4,2,2,5,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v7_62W (i j : Fin 7) : Nat := (([[1,1,1,1,1,2,2],[1,1,1,1,1,2,2],[1,1,1,2,1,1,1],[1,1,2,1,1,1,1],[1,1,1,1,1,2,2],[2,2,1,1,2,1,1],[2,2,1,1,2,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v7_62V : Valid (raw v7_62S v7_62D v7_62W) := by constructor <;> decide +kernel
def v7_62A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(3,1),(3,1),(3,2),(3,2),(4,2),(4,2),(5,2)]
theorem v7_62U : (Net.mk _ v7_62V).histogram.Perm v7_62A := by decide +kernel
def v7_62 : Card 7 := ⟨v7_62S,⟨6478215437977230978127550145200207252191464151130121408284416,some v7_62A⟩,ready v7_62V v7_62U (by decide +kernel)⟩

def v7_63S : Shape 7 := fun i => ([[1,2],[0,3],[0,4],[1,5],[2,6],[3],[4]] : List (List (Fin 7))).getD i.val []
def v7_63D (i j : Fin 7) : Nat := (([[0,1,1,2,2,3,3],[1,0,2,1,3,2,4],[1,2,0,3,1,4,2],[2,1,3,0,4,1,5],[2,3,1,4,0,5,1],[3,2,4,1,5,0,6],[3,4,2,5,1,6,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v7_63W (i j : Fin 7) : Nat := (([[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v7_63V : Valid (raw v7_63S v7_63D v7_63W) := by constructor <;> decide +kernel
def v7_63A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1),(3,1),(4,1),(4,1),(4,1),(5,1),(5,1),(6,1)]
theorem v7_63U : (Net.mk _ v7_63V).histogram.Perm v7_63A := by decide +kernel
def v7_63 : Card 7 := ⟨v7_63S,⟨414608945284889989584535540202324948677325190660196148772668928,some v7_63A⟩,ready v7_63V v7_63U (by decide +kernel)⟩

end Geodesics.Census
