import Forest

/- Generated certificates, see analysis/generate_census.py.
   Each permutation, walk table and histogram is checked by Lean. -/
namespace Geodesics.Census
open Tree
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000

def v4_0S : Shape 4 := fun i => ([[1,2,3],[0,2,3],[0,1,3],[0,1,2]] : List (List (Fin 4))).getD i.val []
def v4_0D (i j : Fin 4) : Nat := (([[0,1,1,1],[1,0,1,1],[1,1,0,1],[1,1,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v4_0W (i j : Fin 4) : Nat := (([[1,1,1,1],[1,1,1,1],[1,1,1,1],[1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v4_0V : Valid (raw v4_0S v4_0D v4_0W) := by constructor <;> decide +kernel
def v4_0A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)]
theorem v4_0U : (Net.mk _ v4_0V).histogram.Perm v4_0A := by decide +kernel
def v4_0 : Card 4 := ⟨v4_0S,⟨2244866514940266882360861759962269646261924734699008,some v4_0A⟩,ready v4_0V v4_0U (by decide +kernel)⟩

def v4_1S : Shape 4 := fun i => ([[1,2,3],[0,3],[0],[0,1]] : List (List (Fin 4))).getD i.val []
def v4_1D (i j : Fin 4) : Nat := (([[0,1,1,1],[1,0,2,1],[1,2,0,2],[1,1,2,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v4_1W (i j : Fin 4) : Nat := (([[1,1,1,1],[1,1,1,1],[1,1,1,1],[1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v4_1V : Valid (raw v4_1S v4_1D v4_1W) := by constructor <;> decide +kernel
def v4_1A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(2,1),(2,1)]
theorem v4_1U : (Net.mk _ v4_1V).histogram.Perm v4_1A := by decide +kernel
def v4_1 : Card 4 := ⟨v4_1S,⟨193058520284862951883034111356755189578525527184114688,some v4_1A⟩,ready v4_1V v4_1U (by decide +kernel)⟩

def v4_2S : Shape 4 := fun i => ([[1,2,3],[0],[0],[0]] : List (List (Fin 4))).getD i.val []
def v4_2D (i j : Fin 4) : Nat := (([[0,1,1,1],[1,0,2,2],[1,2,0,2],[1,2,2,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v4_2W (i j : Fin 4) : Nat := (([[1,1,1,1],[1,1,1,1],[1,1,1,1],[1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v4_2V : Valid (raw v4_2S v4_2D v4_2W) := by constructor <;> decide +kernel
def v4_2A : Pyrene.Arm := [(1,1),(1,1),(1,1),(2,1),(2,1),(2,1)]
theorem v4_2U : (Net.mk _ v4_2V).histogram.Perm v4_2A := by decide +kernel
def v4_2 : Card 4 := ⟨v4_2S,⟨288465347169824294383370736155151649544657328408822528,some v4_2A⟩,ready v4_2V v4_2U (by decide +kernel)⟩

def v4_3S : Shape 4 := fun i => ([[1,2,3],[0,3],[0,3],[0,1,2]] : List (List (Fin 4))).getD i.val []
def v4_3D (i j : Fin 4) : Nat := (([[0,1,1,1],[1,0,2,1],[1,2,0,1],[1,1,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v4_3W (i j : Fin 4) : Nat := (([[1,1,1,1],[1,1,2,1],[1,2,1,1],[1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v4_3V : Valid (raw v4_3S v4_3D v4_3W) := by constructor <;> decide +kernel
def v4_3A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(1,1),(2,2)]
theorem v4_3U : (Net.mk _ v4_3V).histogram.Perm v4_3A := by decide +kernel
def v4_3 : Card 4 := ⟨v4_3S,⟨384994607312255770324887633377204215805244904912782592,some v4_3A⟩,ready v4_3V v4_3U (by decide +kernel)⟩

def v4_4S : Shape 4 := fun i => ([[1,2],[0,3],[0,3],[1,2]] : List (List (Fin 4))).getD i.val []
def v4_4D (i j : Fin 4) : Nat := (([[0,1,1,2],[1,0,2,1],[1,2,0,1],[2,1,1,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v4_4W (i j : Fin 4) : Nat := (([[1,1,1,2],[1,1,2,1],[1,2,1,1],[2,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v4_4V : Valid (raw v4_4S v4_4D v4_4W) := by constructor <;> decide +kernel
def v4_4A : Pyrene.Arm := [(1,1),(1,1),(1,1),(1,1),(2,2),(2,2)]
theorem v4_4U : (Net.mk _ v4_4V).histogram.Perm v4_4A := by decide +kernel
def v4_4 : Card 4 := ⟨v4_4S,⟨767744348109571273767414404994446161964227885090866176,some v4_4A⟩,ready v4_4V v4_4U (by decide +kernel)⟩

def v4_5S : Shape 4 := fun i => ([[1,2],[0,3],[0],[1]] : List (List (Fin 4))).getD i.val []
def v4_5D (i j : Fin 4) : Nat := (([[0,1,1,2],[1,0,2,1],[1,2,0,3],[2,1,3,0]] : List (List Nat)).getD i.val []).getD j.val 0
def v4_5W (i j : Fin 4) : Nat := (([[1,1,1,1],[1,1,1,1],[1,1,1,1],[1,1,1,1]] : List (List Nat)).getD i.val []).getD j.val 0
theorem v4_5V : Valid (raw v4_5S v4_5D v4_5W) := by constructor <;> decide +kernel
def v4_5A : Pyrene.Arm := [(1,1),(1,1),(1,1),(2,1),(2,1),(3,1)]
theorem v4_5U : (Net.mk _ v4_5V).histogram.Perm v4_5A := by decide +kernel
def v4_5 : Card 4 := ⟨v4_5S,⟨24712613029719927974469546684544645400874398441934029568,some v4_5A⟩,ready v4_5V v4_5U (by decide +kernel)⟩

end Geodesics.Census
