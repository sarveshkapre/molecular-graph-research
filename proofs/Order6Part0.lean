import Forest

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000

def v6_0S : Shape 6 := fun i => ([[1,2,4],[0,3],[0,4,5],[1,5],[0,2,5],[2,3,4]] : List (List (Fin 6))).getD i.val []
def v6_0D (i j : Fin 6) : Nat := (([[0,1,1,2,1,2],[1,0,2,1,2,2],[1,2,0,2,1,1],[2,1,2,0,2,1],[1,2,1,2,0,1],[2,2,1,1,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_0W (i j : Fin 6) : Nat := (([[1,1,1,1,1,2],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[2,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_0V : Valid (raw v6_0S v6_0D v6_0W) := by constructor <;> decide +kernel
def v6_0A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,2)]
theorem v6_0U : (Net.mk _ v6_0V).histogram.Perm v6_0A := by decide +kernel
def v6_0 : Card 6 := ⟨v6_0S,⟨960802868394434225650448674807526380071428599363078144,some v6_0A⟩,ready v6_0V v6_0U (by decide +kernel)⟩

def v6_1S : Shape 6 := fun i => ([[1,2,3],[0,4],[0,5],[0,5],[1,5],[2,3,4]] : List (List (Fin 6))).getD i.val []
def v6_1D (i j : Fin 6) : Nat := (([[0,1,1,1,2,2],[1,0,2,2,1,2],[1,2,0,2,2,1],[1,2,2,0,2,1],[2,1,2,2,0,1],[2,2,1,1,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_1W (i j : Fin 6) : Nat := (([[1,1,1,1,1,2],[1,1,1,1,1,1],[1,1,1,2,1,1],[1,1,2,1,1,1],[1,1,1,1,1,1],[2,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_1V : Valid (raw v6_1S v6_1D v6_1W) := by constructor <;> decide +kernel
def v6_1A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2)]
theorem v6_1U : (Net.mk _ v6_1V).histogram.Perm v6_1A := by decide +kernel
def v6_1 : Card 6 := ⟨v6_1S,⟨1343552609191749729092975446424768326230411579541161728,some v6_1A⟩,ready v6_1V v6_1U (by decide +kernel)⟩

def v6_2S : Shape 6 := fun i => ([[1,2,3],[0,4,5],[0,4],[0,5],[1,2,5],[1,3,4]] : List (List (Fin 6))).getD i.val []
def v6_2D (i j : Fin 6) : Nat := (([[0,1,1,1,2,2],[1,0,2,2,1,1],[1,2,0,2,1,2],[1,2,2,0,2,1],[2,1,1,2,0,1],[2,1,2,1,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_2W (i j : Fin 6) : Nat := (([[1,1,1,1,2,2],[1,1,2,2,1,1],[1,2,1,1,1,1],[1,2,1,1,1,1],[2,1,1,1,1,1],[2,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_2V : Valid (raw v6_2S v6_2D v6_2W) := by constructor <;> decide +kernel
def v6_2A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2)]
theorem v6_2U : (Net.mk _ v6_2V).histogram.Perm v6_2A := by decide +kernel
def v6_2 : Card 6 := ⟨v6_2S,⟨1822831610131496708477019115264062838649982136223205376,some v6_2A⟩,ready v6_2V v6_2U (by decide +kernel)⟩

def v6_3S : Shape 6 := fun i => ([[1,2,4],[0,3,5],[0,4,5],[1,4,5],[0,2,3],[1,2,3]] : List (List (Fin 6))).getD i.val []
def v6_3D (i j : Fin 6) : Nat := (([[0,1,1,2,1,2],[1,0,2,1,2,1],[1,2,0,2,1,1],[2,1,2,0,1,1],[1,2,1,1,0,2],[2,1,1,1,2,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_3W (i j : Fin 6) : Nat := (([[1,1,1,2,1,2],[1,1,2,1,2,1],[1,2,1,2,1,1],[2,1,2,1,1,1],[1,2,1,1,1,2],[2,1,1,1,2,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_3V : Valid (raw v6_3S v6_3D v6_3W) := by constructor <;> decide +kernel
def v6_3A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]
theorem v6_3U : (Net.mk _ v6_3V).histogram.Perm v6_3A := by decide +kernel
def v6_3 : Card 6 := ⟨v6_3S,⟨2302110611071243687861062784103357351069552692905249024,some v6_3A⟩,ready v6_3V v6_3U (by decide +kernel)⟩

def v6_4S : Shape 6 := fun i => ([[1,2,3],[0,4,5],[0,4,5],[0,4,5],[1,2,3],[1,2,3]] : List (List (Fin 6))).getD i.val []
def v6_4D (i j : Fin 6) : Nat := (([[0,1,1,1,2,2],[1,0,2,2,1,1],[1,2,0,2,1,1],[1,2,2,0,1,1],[2,1,1,1,0,2],[2,1,1,1,2,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_4W (i j : Fin 6) : Nat := (([[1,1,1,1,3,3],[1,1,3,3,1,1],[1,3,1,3,1,1],[1,3,3,1,1,1],[3,1,1,1,1,3],[3,1,1,1,3,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_4V : Valid (raw v6_4S v6_4D v6_4W) := by constructor <;> decide +kernel
def v6_4A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3)]
theorem v6_4U : (Net.mk _ v6_4V).histogram.Perm v6_4A := by decide +kernel
def v6_4 : Card 6 := ⟨v6_4S,⟨5175539750194785297282963935379162155940714108263205120,some v6_4A⟩,ready v6_4V v6_4U (by decide +kernel)⟩

def v6_5S : Shape 6 := fun i => ([[1,2,3],[0,4],[0,5],[0],[1,5],[2,4]] : List (List (Fin 6))).getD i.val []
def v6_5D (i j : Fin 6) : Nat := (([[0,1,1,1,2,2],[1,0,2,2,1,2],[1,2,0,2,2,1],[1,2,2,0,3,3],[2,1,2,3,0,1],[2,2,1,3,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_5W (i j : Fin 6) : Nat := (([[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_5V : Valid (raw v6_5S v6_5D v6_5W) := by constructor <;> decide +kernel
def v6_5A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1)]
theorem v6_5U : (Net.mk _ v6_5V).histogram.Perm v6_5A := by decide +kernel
def v6_5 : Card 6 := ⟨v6_5S,⟨49712568973352210109881283674364461316470323249909532160,some v6_5A⟩,ready v6_5V v6_5U (by decide +kernel)⟩

def v6_6S : Shape 6 := fun i => ([[1,2,5],[0,3,5],[0,4],[1],[2,5],[0,1,4]] : List (List (Fin 6))).getD i.val []
def v6_6D (i j : Fin 6) : Nat := (([[0,1,1,2,2,1],[1,0,2,1,2,1],[1,2,0,3,1,2],[2,1,3,0,3,2],[2,2,1,3,0,1],[1,1,2,2,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_6W (i j : Fin 6) : Nat := (([[1,1,1,1,2,1],[1,1,1,1,1,1],[1,1,1,1,1,2],[1,1,1,1,1,1],[2,1,1,1,1,1],[1,1,2,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_6V : Valid (raw v6_6S v6_6D v6_6W) := by constructor <;> decide +kernel
def v6_6A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(3,1),(3,1)]
theorem v6_6U : (Net.mk _ v6_6V).histogram.Perm v6_6A := by decide +kernel
def v6_6 : Card 6 := ⟨v6_6S,⟨50191847974291957089265327343203755828889893806591575808,some v6_6A⟩,ready v6_6V v6_6U (by decide +kernel)⟩

def v6_7S : Shape 6 := fun i => ([[1,2,4],[0,3,4],[0],[1],[0,1,5],[4]] : List (List (Fin 6))).getD i.val []
def v6_7D (i j : Fin 6) : Nat := (([[0,1,1,2,1,2],[1,0,2,1,1,2],[1,2,0,3,2,3],[2,1,3,0,2,3],[1,1,2,2,0,1],[2,2,3,3,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_7W (i j : Fin 6) : Nat := (([[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_7V : Valid (raw v6_7S v6_7D v6_7W) := by constructor <;> decide +kernel
def v6_7A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1)]
theorem v6_7U : (Net.mk _ v6_7V).histogram.Perm v6_7A := by decide +kernel
def v6_7 : Card 6 := ⟨v6_7S,⟨74136716655902313789967459622753955067800064363434739200,some v6_7A⟩,ready v6_7V v6_7U (by decide +kernel)⟩

def v6_8S : Shape 6 := fun i => ([[1,2,4],[0,3,5],[0,4],[1,5],[0,2],[1,3]] : List (List (Fin 6))).getD i.val []
def v6_8D (i j : Fin 6) : Nat := (([[0,1,1,2,1,2],[1,0,2,1,2,1],[1,2,0,3,1,3],[2,1,3,0,3,1],[1,2,1,3,0,3],[2,1,3,1,3,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_8W (i j : Fin 6) : Nat := (([[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_8V : Valid (raw v6_8S v6_8D v6_8W) := by constructor <;> decide +kernel
def v6_8A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1),(3,1)]
theorem v6_8U : (Net.mk _ v6_8V).histogram.Perm v6_8A := by decide +kernel
def v6_8 : Card 6 := ⟨v6_8S,⟨98465457511567456127553298946345052359163673675735238400,some v6_8A⟩,ready v6_8V v6_8U (by decide +kernel)⟩

def v6_9S : Shape 6 := fun i => ([[1,2,3],[0,4,5],[0],[0],[1,5],[1,4]] : List (List (Fin 6))).getD i.val []
def v6_9D (i j : Fin 6) : Nat := (([[0,1,1,1,2,2],[1,0,2,2,1,1],[1,2,0,2,3,3],[1,2,2,0,3,3],[2,1,3,3,0,1],[2,1,3,3,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_9W (i j : Fin 6) : Nat := (([[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_9V : Valid (raw v6_9S v6_9D v6_9W) := by constructor <;> decide +kernel
def v6_9A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1),(3,1)]
theorem v6_9U : (Net.mk _ v6_9V).histogram.Perm v6_9A := by decide +kernel
def v6_9 : Card 6 := ⟨v6_9S,⟨98560864338452417470053635571143448819129805476959946240,some v6_9A⟩,ready v6_9V v6_9U (by decide +kernel)⟩

def v6_10S : Shape 6 := fun i => ([[1,2,3],[0,4,5],[0],[0],[1],[1]] : List (List (Fin 6))).getD i.val []
def v6_10D (i j : Fin 6) : Nat := (([[0,1,1,1,2,2],[1,0,2,2,1,1],[1,2,0,2,3,3],[1,2,2,0,3,3],[2,1,3,3,0,2],[2,1,3,3,2,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_10W (i j : Fin 6) : Nat := (([[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_10V : Valid (raw v6_10S v6_10D v6_10W) := by constructor <;> decide +kernel
def v6_10A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1),(3,1)]
theorem v6_10U : (Net.mk _ v6_10V).histogram.Perm v6_10A := by decide +kernel
def v6_10 : Card 6 := ⟨v6_10S,⟨98656271165337378812553972195941845279095937278184654080,some v6_10A⟩,ready v6_10V v6_10U (by decide +kernel)⟩

def v6_11S : Shape 6 := fun i => ([[1,2],[0,3,5],[0,4],[1,5],[2,5],[1,3,4]] : List (List (Fin 6))).getD i.val []
def v6_11D (i j : Fin 6) : Nat := (([[0,1,1,2,2,2],[1,0,2,1,2,1],[1,2,0,3,1,2],[2,1,3,0,2,1],[2,2,1,2,0,1],[2,1,2,1,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_11W (i j : Fin 6) : Nat := (([[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,2,1,1],[1,1,2,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_11V : Valid (raw v6_11S v6_11D v6_11W) := by constructor <;> decide +kernel
def v6_11A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,2)]
theorem v6_11U : (Net.mk _ v6_11V).histogram.Perm v6_11A := by decide +kernel
def v6_11 : Card 6 := ⟨v6_11S,⟨98752800425479810288495448686801015570544352147223807744,some v6_11A⟩,ready v6_11V v6_11U (by decide +kernel)⟩

def v6_12S : Shape 6 := fun i => ([[1,2,4],[0,3,5],[0,4,5],[1,5],[0,2],[1,2,3]] : List (List (Fin 6))).getD i.val []
def v6_12D (i j : Fin 6) : Nat := (([[0,1,1,2,1,2],[1,0,2,1,2,1],[1,2,0,2,1,1],[2,1,2,0,3,1],[1,2,1,3,0,2],[2,1,1,1,2,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_12W (i j : Fin 6) : Nat := (([[1,1,1,1,1,2],[1,1,2,1,1,1],[1,2,1,1,1,1],[1,1,1,1,2,1],[1,1,1,2,1,1],[2,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_12V : Valid (raw v6_12S v6_12D v6_12W) := by constructor <;> decide +kernel
def v6_12A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(3,2)]
theorem v6_12U : (Net.mk _ v6_12V).histogram.Perm v6_12A := by decide +kernel
def v6_12 : Card 6 := ⟨v6_12S,⟨99232079426419557267879492355640310082963922703905851392,some v6_12A⟩,ready v6_12V v6_12U (by decide +kernel)⟩

def v6_13S : Shape 6 := fun i => ([[1,2,3],[0,4,5],[0,5],[0],[1,5],[1,2,4]] : List (List (Fin 6))).getD i.val []
def v6_13D (i j : Fin 6) : Nat := (([[0,1,1,1,2,2],[1,0,2,2,1,1],[1,2,0,2,2,1],[1,2,2,0,3,3],[2,1,2,3,0,1],[2,1,1,3,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_13W (i j : Fin 6) : Nat := (([[1,1,1,1,1,2],[1,1,2,1,1,1],[1,2,1,1,1,1],[1,1,1,1,1,2],[1,1,1,1,1,1],[2,1,1,2,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_13V : Valid (raw v6_13S v6_13D v6_13W) := by constructor <;> decide +kernel
def v6_13A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(3,1),(3,2)]
theorem v6_13U : (Net.mk _ v6_13V).histogram.Perm v6_13A := by decide +kernel
def v6_13 : Card 6 := ⟨v6_13S,⟨123751633935854622290466004928828200294259795618655766272,some v6_13A⟩,ready v6_13V v6_13U (by decide +kernel)⟩

def v6_14S : Shape 6 := fun i => ([[1,2,3],[0,4,5],[0,4,5],[0],[1,2,5],[1,2,4]] : List (List (Fin 6))).getD i.val []
def v6_14D (i j : Fin 6) : Nat := (([[0,1,1,1,2,2],[1,0,2,2,1,1],[1,2,0,2,1,1],[1,2,2,0,3,3],[2,1,1,3,0,1],[2,1,1,3,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_14W (i j : Fin 6) : Nat := (([[1,1,1,1,2,2],[1,1,3,1,1,1],[1,3,1,1,1,1],[1,1,1,1,2,2],[2,1,1,2,1,1],[2,1,1,2,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_14V : Valid (raw v6_14S v6_14D v6_14W) := by constructor <;> decide +kernel
def v6_14A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,2),(2,2),(2,3),(3,2),(3,2)]
theorem v6_14U : (Net.mk _ v6_14V).histogram.Perm v6_14A := by decide +kernel
def v6_14 : Card 6 := ⟨v6_14S,⟨197982260840965270578345519561685727920001610377674950656,some v6_14A⟩,ready v6_14V v6_14U (by decide +kernel)⟩

def v6_15S : Shape 6 := fun i => ([[1,2,3],[0,4,5],[0,5],[0,5],[1],[1,2,3]] : List (List (Fin 6))).getD i.val []
def v6_15D (i j : Fin 6) : Nat := (([[0,1,1,1,2,2],[1,0,2,2,1,1],[1,2,0,2,3,1],[1,2,2,0,3,1],[2,1,3,3,0,2],[2,1,1,1,2,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_15W (i j : Fin 6) : Nat := (([[1,1,1,1,1,3],[1,1,2,2,1,1],[1,2,1,2,2,1],[1,2,2,1,2,1],[1,1,2,2,1,1],[3,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_15V : Valid (raw v6_15S v6_15D v6_15W) := by constructor <;> decide +kernel
def v6_15A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,3),(3,2),(3,2)]
theorem v6_15U : (Net.mk _ v6_15V).histogram.Perm v6_15A := by decide +kernel
def v6_15 : Card 6 := ⟨v6_15S,⟨198365010581762586081788046333302969866160593357853034240,some v6_15A⟩,ready v6_15V v6_15U (by decide +kernel)⟩

def v6_16S : Shape 6 := fun i => ([[1,2,3],[0,4,5],[0,5],[0],[1],[1,2]] : List (List (Fin 6))).getD i.val []
def v6_16D (i j : Fin 6) : Nat := (([[0,1,1,1,2,2],[1,0,2,2,1,1],[1,2,0,2,3,1],[1,2,2,0,3,3],[2,1,3,3,0,2],[2,1,1,3,2,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_16W (i j : Fin 6) : Nat := (([[1,1,1,1,1,2],[1,1,2,1,1,1],[1,2,1,1,2,1],[1,1,1,1,1,2],[1,1,2,1,1,1],[2,1,1,2,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_16V : Valid (raw v6_16S v6_16D v6_16W) := by constructor <;> decide +kernel
def v6_16A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(3,1),(3,2),(3,2)]
theorem v6_16U : (Net.mk _ v6_16V).histogram.Perm v6_16A := by decide +kernel
def v6_16 : Card 6 := ⟨v6_16S,⟨221830974406852352514253195087640534970925570345469871616,some v6_16A⟩,ready v6_16V v6_16U (by decide +kernel)⟩

def v6_17S : Shape 6 := fun i => ([[1,2],[0,3],[0,4],[1,5],[2,5],[3,4]] : List (List (Fin 6))).getD i.val []
def v6_17D (i j : Fin 6) : Nat := (([[0,1,1,2,2,3],[1,0,2,1,3,2],[1,2,0,3,1,2],[2,1,3,0,2,1],[2,3,1,2,0,1],[3,2,2,1,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_17W (i j : Fin 6) : Nat := (([[1,1,1,1,1,2],[1,1,1,1,2,1],[1,1,1,2,1,1],[1,1,2,1,1,1],[1,2,1,1,1,1],[2,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_17V : Valid (raw v6_17S v6_17D v6_17W) := by constructor <;> decide +kernel
def v6_17A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,2),(3,2),(3,2)]
theorem v6_17U : (Net.mk _ v6_17V).histogram.Perm v6_17A := by decide +kernel
def v6_17 : Card 6 := ⟨v6_17S,⟨294816074540590309393569492379627288463909769799627310592,some v6_17A⟩,ready v6_17V v6_17U (by decide +kernel)⟩

def v6_18S : Shape 6 := fun i => ([[1,2,3],[0,4,5],[0,4,5],[0,5],[1,2],[1,2,3]] : List (List (Fin 6))).getD i.val []
def v6_18D (i j : Fin 6) : Nat := (([[0,1,1,1,2,2],[1,0,2,2,1,1],[1,2,0,2,1,1],[1,2,2,0,3,1],[2,1,1,3,0,2],[2,1,1,1,2,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_18W (i j : Fin 6) : Nat := (([[1,1,1,1,2,3],[1,1,3,2,1,1],[1,3,1,2,1,1],[1,2,2,1,4,1],[2,1,1,4,1,2],[3,1,1,1,2,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_18V : Valid (raw v6_18S v6_18D v6_18W) := by constructor <;> decide +kernel
def v6_18A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,2),(2,2),(2,2),(2,2),(2,3),(2,3),(3,4)]
theorem v6_18U : (Net.mk _ v6_18V).histogram.Perm v6_18A := by decide +kernel
def v6_18 : Card 6 := ⟨v6_18S,⟨395578404641360815252924889771019530854164473911926196224,some v6_18A⟩,ready v6_18V v6_18U (by decide +kernel)⟩

def v6_19S : Shape 6 := fun i => ([[1,2,3],[0,4,5],[0,4],[0,5],[1,2],[1,3]] : List (List (Fin 6))).getD i.val []
def v6_19D (i j : Fin 6) : Nat := (([[0,1,1,1,2,2],[1,0,2,2,1,1],[1,2,0,2,1,3],[1,2,2,0,3,1],[2,1,1,3,0,2],[2,1,3,1,2,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_19W (i j : Fin 6) : Nat := (([[1,1,1,1,2,2],[1,1,2,2,1,1],[1,2,1,1,1,3],[1,2,1,1,3,1],[2,1,1,3,1,1],[2,1,3,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_19V : Valid (raw v6_19S v6_19D v6_19W) := by constructor <;> decide +kernel
def v6_19A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2),(3,3),(3,3)]
theorem v6_19U : (Net.mk _ v6_19V).histogram.Perm v6_19A := by decide +kernel
def v6_19 : Card 6 := ⟨v6_19S,⟨443085392263784213150886627716959012414354507232505628416,some v6_19A⟩,ready v6_19V v6_19U (by decide +kernel)⟩

def v6_20S : Shape 6 := fun i => ([[1,2,5],[0,3,5],[0,4],[1],[2],[0,1]] : List (List (Fin 6))).getD i.val []
def v6_20D (i j : Fin 6) : Nat := (([[0,1,1,2,2,1],[1,0,2,1,3,1],[1,2,0,3,1,2],[2,1,3,0,4,2],[2,3,1,4,0,3],[1,1,2,2,3,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_20W (i j : Fin 6) : Nat := (([[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_20V : Valid (raw v6_20S v6_20D v6_20W) := by constructor <;> decide +kernel
def v6_20A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1),(4,1)]
theorem v6_20U : (Net.mk _ v6_20V).histogram.Perm v6_20A := by decide +kernel
def v6_20 : Card 6 := ⟨v6_20S,⟨6351142671071278959572114678358853849159543530539412948480,some v6_20A⟩,ready v6_20V v6_20U (by decide +kernel)⟩

def v6_21S : Shape 6 := fun i => ([[1,2,3],[0,4],[0,5],[0],[1],[2]] : List (List (Fin 6))).getD i.val []
def v6_21D (i j : Fin 6) : Nat := (([[0,1,1,1,2,2],[1,0,2,2,1,3],[1,2,0,2,3,1],[1,2,2,0,3,3],[2,1,3,3,0,4],[2,3,1,3,4,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_21W (i j : Fin 6) : Nat := (([[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_21V : Valid (raw v6_21S v6_21D v6_21W) := by constructor <;> decide +kernel
def v6_21A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1),(3,1),(4,1)]
theorem v6_21U : (Net.mk _ v6_21V).histogram.Perm v6_21A := by decide +kernel
def v6_21 : Card 6 := ⟨v6_21S,⟨6375662225580714024594701190932041739370839403454162863360,some v6_21A⟩,ready v6_21V v6_21U (by decide +kernel)⟩

def v6_22S : Shape 6 := fun i => ([[1,2],[0,3,5],[0,4],[1,5],[2],[1,3]] : List (List (Fin 6))).getD i.val []
def v6_22D (i j : Fin 6) : Nat := (([[0,1,1,2,2,2],[1,0,2,1,3,1],[1,2,0,3,1,3],[2,1,3,0,4,1],[2,3,1,4,0,4],[2,1,3,1,4,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_22W (i j : Fin 6) : Nat := (([[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_22V : Valid (raw v6_22S v6_22D v6_22W) := by constructor <;> decide +kernel
def v6_22A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1),(4,1),(4,1)]
theorem v6_22U : (Net.mk _ v6_22V).histogram.Perm v6_22A := by decide +kernel
def v6_22 : Card 6 := ⟨v6_22S,⟨12628148625486655605354261897094953743251286996715391157760,some v6_22A⟩,ready v6_22V v6_22U (by decide +kernel)⟩

def v6_23S : Shape 6 := fun i => ([[1,2,3],[0,4],[0],[0],[1,5],[4]] : List (List (Fin 6))).getD i.val []
def v6_23D (i j : Fin 6) : Nat := (([[0,1,1,1,2,3],[1,0,2,2,1,2],[1,2,0,2,3,4],[1,2,2,0,3,4],[2,1,3,3,0,1],[3,2,4,4,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_23W (i j : Fin 6) : Nat := (([[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_23V : Valid (raw v6_23S v6_23D v6_23W) := by constructor <;> decide +kernel
def v6_23A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1),(4,1),(4,1)]
theorem v6_23U : (Net.mk _ v6_23V).histogram.Perm v6_23A := by decide +kernel
def v6_23 : Card 6 := ⟨v6_23S,⟨12628244032313540566696762233719752139711253128516615865600,some v6_23A⟩,ready v6_23V v6_23U (by decide +kernel)⟩

def v6_24S : Shape 6 := fun i => ([[1,2,5],[0,3,5],[0,4],[1,5],[2],[0,1,3]] : List (List (Fin 6))).getD i.val []
def v6_24D (i j : Fin 6) : Nat := (([[0,1,1,2,2,1],[1,0,2,1,3,1],[1,2,0,3,1,2],[2,1,3,0,4,1],[2,3,1,4,0,3],[1,1,2,1,3,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_24W (i j : Fin 6) : Nat := (([[1,1,1,2,1,1],[1,1,1,1,1,1],[1,1,1,2,1,1],[2,1,2,1,2,1],[1,1,1,2,1,1],[1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_24V : Valid (raw v6_24S v6_24D v6_24W) := by constructor <;> decide +kernel
def v6_24A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,2),(3,1),(3,1),(3,2),(4,2)]
theorem v6_24U : (Net.mk _ v6_24V).histogram.Perm v6_24A := by decide +kernel
def v6_24 : Card 6 := ⟨v6_24S,⟨25256199599279911309099130671386356525785835015617638565632,some v6_24A⟩,ready v6_24V v6_24U (by decide +kernel)⟩

def v6_25S : Shape 6 := fun i => ([[1,2,3],[0,4],[0,5],[0,5],[1],[2,3]] : List (List (Fin 6))).getD i.val []
def v6_25D (i j : Fin 6) : Nat := (([[0,1,1,1,2,2],[1,0,2,2,1,3],[1,2,0,2,3,1],[1,2,2,0,3,1],[2,1,3,3,0,4],[2,3,1,1,4,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_25W (i j : Fin 6) : Nat := (([[1,1,1,1,1,2],[1,1,1,1,1,2],[1,1,1,2,1,1],[1,1,2,1,1,1],[1,1,1,1,1,2],[2,2,1,1,2,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_25V : Valid (raw v6_25S v6_25D v6_25W) := by constructor <;> decide +kernel
def v6_25A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,2),(2,2),(3,1),(3,1),(3,2),(4,2)]
theorem v6_25U : (Net.mk _ v6_25V).histogram.Perm v6_25A := by decide +kernel
def v6_25 : Card 6 := ⟨v6_25S,⟨25256582349020708624602573198157973767731993998597816649216,some v6_25A⟩,ready v6_25V v6_25U (by decide +kernel)⟩

def v6_26S : Shape 6 := fun i => ([[1,2,5],[0,3,5],[0,4,5],[1],[2],[0,1,2]] : List (List (Fin 6))).getD i.val []
def v6_26D (i j : Fin 6) : Nat := (([[0,1,1,2,2,1],[1,0,2,1,3,1],[1,2,0,3,1,1],[2,1,3,0,4,2],[2,3,1,4,0,2],[1,1,1,2,2,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_26W (i j : Fin 6) : Nat := (([[1,1,1,1,1,1],[1,1,2,1,2,1],[1,2,1,2,1,1],[1,1,2,1,2,1],[1,2,1,2,1,1],[1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_26V : Valid (raw v6_26S v6_26D v6_26W) := by constructor <;> decide +kernel
def v6_26A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,2),(3,2),(3,2),(4,2)]
theorem v6_26U : (Net.mk _ v6_26V).histogram.Perm v6_26A := by decide +kernel
def v6_26 : Card 6 := ⟨v6_26S,⟨25305335237558923870620245173023591476499875176316177549056,some v6_26A⟩,ready v6_26V v6_26U (by decide +kernel)⟩

def v6_27S : Shape 6 := fun i => ([[1,2,3],[0,4],[0,4],[0],[1,2,5],[4]] : List (List (Fin 6))).getD i.val []
def v6_27D (i j : Fin 6) : Nat := (([[0,1,1,1,2,3],[1,0,2,2,1,2],[1,2,0,2,1,2],[1,2,2,0,3,4],[2,1,1,3,0,1],[3,2,2,4,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_27W (i j : Fin 6) : Nat := (([[1,1,1,1,2,2],[1,1,2,1,1,1],[1,2,1,1,1,1],[1,1,1,1,2,2],[2,1,1,2,1,1],[2,1,1,2,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_27V : Valid (raw v6_27S v6_27D v6_27W) := by constructor <;> decide +kernel
def v6_27A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(3,2),(3,2),(4,2)]
theorem v6_27U : (Net.mk _ v6_27V).histogram.Perm v6_27A := by decide +kernel
def v6_27 : Card 6 := ⟨v6_27S,⟨25305717987299721186123687699795208718446034159296355632640,some v6_27A⟩,ready v6_27V v6_27U (by decide +kernel)⟩

def v6_28S : Shape 6 := fun i => ([[1,2],[0,3],[0,4],[1,5],[2],[3]] : List (List (Fin 6))).getD i.val []
def v6_28D (i j : Fin 6) : Nat := (([[0,1,1,2,2,3],[1,0,2,1,3,2],[1,2,0,3,1,4],[2,1,3,0,4,1],[2,3,1,4,0,5],[3,2,4,1,5,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v6_28W (i j : Fin 6) : Nat := (([[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v6_28V : Valid (raw v6_28S v6_28D v6_28W) := by constructor <;> decide +kernel
def v6_28A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1),(4,1),(4,1),(5,1)]
theorem v6_28U : (Net.mk _ v6_28V).histogram.Perm v6_28A := by decide +kernel
def v6_28 : Card 6 := ⟨v6_28S,⟨1619566192510332511990606536406109714520948910210680562648320,some v6_28A⟩,ready v6_28V v6_28U (by decide +kernel)⟩

end Geodesics.Census
