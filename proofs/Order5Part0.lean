import Forest

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000

def v5_0S : Shape 5 := fun i => ([[1,2],[0,3],[0,4],[1,4],[2,3]] : List (List (Fin 5))).getD i.val []
def v5_0D (i j : Fin 5) : Nat := (([[0,1,1,2,2],[1,0,2,1,2],[1,2,0,2,1],[2,1,2,0,1],[2,2,1,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v5_0W (i j : Fin 5) : Nat := (([[1,1,1,1,1],[1,1,1,1,1],[1,1,1,1,1],[1,1,1,1,1],[1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v5_0V : Valid (raw v5_0S v5_0D v5_0W) := by constructor <;> decide +kernel
def v5_0A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1)]
theorem v5_0U : (Net.mk _ v5_0V).histogram.Perm v5_0A := by decide +kernel
def v5_0 : Card 5 := ⟨v5_0S,⟨480775578616373823972284560258586082574428880681370880,some v5_0A⟩,ready v5_0V v5_0U (by decide +kernel)⟩

def v5_1S : Shape 5 := fun i => ([[1,2,4],[0,3],[0,4],[1,4],[0,2,3]] : List (List (Fin 5))).getD i.val []
def v5_1D (i j : Fin 5) : Nat := (([[0,1,1,2,1],[1,0,2,1,2],[1,2,0,2,1],[2,1,2,0,1],[1,2,1,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v5_1W (i j : Fin 5) : Nat := (([[1,1,1,2,1],[1,1,1,1,2],[1,1,1,1,1],[2,1,1,1,1],[1,2,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v5_1V : Valid (raw v5_1S v5_1D v5_1W) := by constructor <;> decide +kernel
def v5_1A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,2),(2,2)]
theorem v5_1U : (Net.mk _ v5_1V).histogram.Perm v5_1A := by decide +kernel
def v5_1 : Card 5 := ⟨v5_1S,⟨960054579556120803356328229097880594993999437363414528,some v5_1A⟩,ready v5_1V v5_1U (by decide +kernel)⟩

def v5_2S : Shape 5 := fun i => ([[1,2,3],[0,3,4],[0,4],[0,1,4],[1,2,3]] : List (List (Fin 5))).getD i.val []
def v5_2D (i j : Fin 5) : Nat := (([[0,1,1,1,2],[1,0,2,1,1],[1,2,0,2,1],[1,1,2,0,1],[2,1,1,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v5_2W (i j : Fin 5) : Nat := (([[1,1,1,1,3],[1,1,2,1,1],[1,2,1,2,1],[1,1,2,1,1],[3,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v5_2V : Valid (raw v5_2S v5_2D v5_2W) := by constructor <;> decide +kernel
def v5_2A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,2),(2,2),(2,3)]
theorem v5_2U : (Net.mk _ v5_2V).histogram.Perm v5_2A := by decide +kernel
def v5_2 : Card 5 := ⟨v5_2S,⟨1630895523104103890035165276330963755365912384318408448,some v5_2A⟩,ready v5_2V v5_2U (by decide +kernel)⟩

def v5_3S : Shape 5 := fun i => ([[1,2,3],[0,4],[0,4],[0,4],[1,2,3]] : List (List (Fin 5))).getD i.val []
def v5_3D (i j : Fin 5) : Nat := (([[0,1,1,1,2],[1,0,2,2,1],[1,2,0,2,1],[1,2,2,0,1],[2,1,1,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v5_3W (i j : Fin 5) : Nat := (([[1,1,1,1,3],[1,1,2,2,1],[1,2,1,2,1],[1,2,2,1,1],[3,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v5_3V : Valid (raw v5_3S v5_3D v5_3W) := by constructor <;> decide +kernel
def v5_3A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,2),(2,2),(2,2),(2,3)]
theorem v5_3U : (Net.mk _ v5_3V).histogram.Perm v5_3A := by decide +kernel
def v5_3 : Card 5 := ⟨v5_3S,⟨2013645263901419393477692047948205701524895364496492032,some v5_3A⟩,ready v5_3V v5_3U (by decide +kernel)⟩

def v5_4S : Shape 5 := fun i => ([[1,2,4],[0,3,4],[0],[1],[0,1]] : List (List (Fin 5))).getD i.val []
def v5_4D (i j : Fin 5) : Nat := (([[0,1,1,2,1],[1,0,2,1,1],[1,2,0,3,2],[2,1,3,0,2],[1,1,2,2,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v5_4W (i j : Fin 5) : Nat := (([[1,1,1,1,1],[1,1,1,1,1],[1,1,1,1,1],[1,1,1,1,1],[1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v5_4V : Valid (raw v5_4S v5_4D v5_4W) := by constructor <;> decide +kernel
def v5_4A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(3,1)]
theorem v5_4U : (Net.mk _ v5_4V).histogram.Perm v5_4A := by decide +kernel
def v5_4 : Card 5 := ⟨v5_4S,⟨24904923261166477504058460508648079833904169994206577920,some v5_4A⟩,ready v5_4V v5_4U (by decide +kernel)⟩

def v5_5S : Shape 5 := fun i => ([[1,2,4],[0,3],[0,4],[1],[0,2]] : List (List (Fin 5))).getD i.val []
def v5_5D (i j : Fin 5) : Nat := (([[0,1,1,2,1],[1,0,2,1,2],[1,2,0,3,1],[2,1,3,0,3],[1,2,1,3,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v5_5W (i j : Fin 5) : Nat := (([[1,1,1,1,1],[1,1,1,1,1],[1,1,1,1,1],[1,1,1,1,1],[1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v5_5V : Valid (raw v5_5S v5_5D v5_5W) := by constructor <;> decide +kernel
def v5_5A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(3,1),(3,1)]
theorem v5_5U : (Net.mk _ v5_5V).histogram.Perm v5_5A := by decide +kernel
def v5_5 : Card 5 := ⟨v5_5S,⟨49329070943716581184144636457037573585233911107731784960,some v5_5A⟩,ready v5_5V v5_5U (by decide +kernel)⟩

def v5_6S : Shape 5 := fun i => ([[1,2,3],[0,4],[0],[0],[1]] : List (List (Fin 5))).getD i.val []
def v5_6D (i j : Fin 5) : Nat := (([[0,1,1,1,2],[1,0,2,2,1],[1,2,0,2,3],[1,2,2,0,3],[2,1,3,3,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v5_6W (i j : Fin 5) : Nat := (([[1,1,1,1,1],[1,1,1,1,1],[1,1,1,1,1],[1,1,1,1,1],[1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v5_6V : Valid (raw v5_6S v5_6D v5_6W) := by constructor <;> decide +kernel
def v5_6A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1)]
theorem v5_6U : (Net.mk _ v5_6V).histogram.Perm v5_6A := by decide +kernel
def v5_6 : Card 5 := ⟨v5_6S,⟨49424477770601542526644973081835970045200042908956492800,some v5_6A⟩,ready v5_6V v5_6U (by decide +kernel)⟩

def v5_7S : Shape 5 := fun i => ([[1,2,4],[0,3,4],[0,4],[1],[0,1,2]] : List (List (Fin 5))).getD i.val []
def v5_7D (i j : Fin 5) : Nat := (([[0,1,1,2,1],[1,0,2,1,1],[1,2,0,3,1],[2,1,3,0,2],[1,1,1,2,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v5_7W (i j : Fin 5) : Nat := (([[1,1,1,1,1],[1,1,2,1,1],[1,2,1,2,1],[1,1,2,1,1],[1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v5_7V : Valid (raw v5_7S v5_7D v5_7W) := by constructor <;> decide +kernel
def v5_7A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,2),(3,2)]
theorem v5_7U : (Net.mk _ v5_7V).histogram.Perm v5_7A := by decide +kernel
def v5_7 : Card 5 := ⟨v5_7S,⟨98656645309756535523700991616292973325500791183999436288,some v5_7A⟩,ready v5_7V v5_7U (by decide +kernel)⟩

def v5_8S : Shape 5 := fun i => ([[1,2,3],[0,4],[0,4],[0],[1,2]] : List (List (Fin 5))).getD i.val []
def v5_8D (i j : Fin 5) : Nat := (([[0,1,1,1,2],[1,0,2,2,1],[1,2,0,2,1],[1,2,2,0,3],[2,1,1,3,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v5_8W (i j : Fin 5) : Nat := (([[1,1,1,1,2],[1,1,2,1,1],[1,2,1,1,1],[1,1,1,1,2],[2,1,1,2,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v5_8V : Valid (raw v5_8S v5_8D v5_8W) := by constructor <;> decide +kernel
def v5_8A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,2),(2,2),(3,2)]
theorem v5_8U : (Net.mk _ v5_8V).histogram.Perm v5_8A := by decide +kernel
def v5_8 : Card 5 := ⟨v5_8S,⟨99039395050553851027143518387910215271659774164177519872,some v5_8A⟩,ready v5_8V v5_8U (by decide +kernel)⟩

def v5_9S : Shape 5 := fun i => ([[1,2],[0,3],[0,4],[1],[2]] : List (List (Fin 5))).getD i.val []
def v5_9D (i j : Fin 5) : Nat := (([[0,1,1,2,2],[1,0,2,1,3],[1,2,0,3,1],[2,1,3,0,4],[2,3,1,4,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v5_9W (i j : Fin 5) : Nat := (([[1,1,1,1,1],[1,1,1,1,1],[1,1,1,1,1],[1,1,1,1,1],[1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v5_9V : Valid (raw v5_9S v5_9D v5_9W) := by constructor <;> decide +kernel
def v5_9A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(3,1),(3,1),(4,1)]
theorem v5_9U : (Net.mk _ v5_9V).histogram.Perm v5_9A := by decide +kernel
def v5_9 : Card 5 := ⟨v5_9S,⟨6326430432185978188308792191817935864136943509084934702080,some v5_9A⟩,ready v5_9V v5_9U (by decide +kernel)⟩

end Geodesics.Census
