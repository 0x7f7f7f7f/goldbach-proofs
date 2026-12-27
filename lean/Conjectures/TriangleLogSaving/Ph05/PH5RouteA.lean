import Conjectures.TriangleLogSaving.Ph05.PH5Coordinates
import Conjectures.TriangleLogSaving.Ph05.PH5Route0
import Conjectures.TriangleLogSaving.Ph05.PH5Route2
import Conjectures.TriangleLogSaving.Ph05.PH5RouteT
import Conjectures.TriangleLogSaving.Ph05.PH5Stationary

/- Each packed entry specifies a new row and a pointer into a certified
   support list. A zero entry is valid only for a separately listed branch. -/
namespace F.PH5Route
open F.PH5Layout (doubleMenu tripleMenu pool followers step)
open F.PH5Support (keyCount keySet field entry)

def common (v : ℕ) (Z : List ℕ) : Prop :=
  v ∈ [2,4,8,9,13,14,15,17,20,23,25,27,32,54,55,63,67,86,87,157,193] ∧
    v ∉ Z ∧ (v = 8 → ∀ x ∈ Z, x ∉ [18,19,109,110])
instance (v : ℕ) (Z : List ℕ) : Decidable (common v Z) := by
  unfold common
  infer_instance

def key (p : Fin 5) (Z : List ℕ) (i : ℕ) : Prop :=
  i < keyCount p ∧ field (entry p i) 0 ∈ Z ∧ field (entry p i) 1 ∈ Z ∧
    field (entry p i) 2 ∈ Z ∧ field (entry p i) 3 ∈ Z
instance (p : Fin 5) (Z : List ℕ) (i : ℕ) : Decidable (key p Z i) := by
  unfold key
  infer_instance

def holes (d : Fin 4) := ![holes0,holes1,holes2,holes3] d
def dw (d : Fin 4) := ![double0,double1,double2,double3] d
def tw (a : Fin 6) := ![triple0,triple1,triple2,triple3,triple4,triple5] a
def ti (a : Fin 6) : Fin 5 := ![2,4,3,3,2,2] a
def extra (a : Fin 6) : ℕ := ![43,43,441,630,43,441] a

def doubleRule (d : Fin 4) (Z : List ℕ) (n : ℕ) : Prop :=
  (n = 0 ∧ ∃ t ∈ holes d, t.1 = Z) ∨
  (common (n % 8192) Z ∧ key d.castSucc ((n % 8192) :: Z) (n >>> 13))
instance (d : Fin 4) (Z : List ℕ) (n : ℕ) : Decidable (doubleRule d Z n) := by
  unfold doubleRule
  infer_instance

def twoKeys (Z : List ℕ) (v b c : ℕ) : Prop :=
  b < keyCount 2 ∧ c < keyCount 2 ∧
    keySet 2 b = (43 :: (Z ++ [v])).toFinset ∧
    keySet 2 c = (441 :: (Z ++ [v])).toFinset
instance (Z : List ℕ) (v b c : ℕ) : Decidable (twoKeys Z v b c) := by
  unfold twoKeys
  infer_instance

def tripleRule (a : Fin 6) (Z : List ℕ) (n : ℕ) : Prop :=
  common (n % 8192) Z ∧
  (a = 0 → twoKeys Z (n % 8192) ((n >>> 13) % 8192) (n >>> 26)) ∧
  (a ≠ 0 → key (ti a) (extra a :: n % 8192 :: Z) ((n >>> 13) % 8192))
instance (a : Fin 6) (Z : List ℕ) (n : ℕ) : Decidable (tripleRule a Z n) := by
  unfold tripleRule
  infer_instance

theorem key.rows {p : Fin 5} {Z : List ℕ} {i : ℕ} (k : key p Z i) :
    ∀ x ∈ keySet p i, x ∈ Z := by
  obtain ⟨_,ha,hb,hc,hd⟩ := k
  intro x hx
  simp only [keySet,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc
  exact hd

def start (x : ℕ) : ℕ := (0x7300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003981cbf00000000000000000000000000000000000000000000000000000000003979cb6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003945c8e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038f5c58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070b4000000000000000000000000000000000000000000000dfc6f0f71c000000000000000000000036700000000000001ad400000000000000000000000000d3867f80000000000000000000000000000000000000000000000000000000000cbe8000000000c6d60900000000000000000000bb75a94000000000000000000000000000000000000000000000000000000000000000000015b20000000000000a5f800273c00093e80000011448113c01afc0005e128190580000000000c6648e00000000002580000000000000 >>> (13*x)) % 8192
def column (x : ℕ) := (followers x).flatMap fun y =>
  ((followers y).filter (step x)).map fun z => [x,y,z]
def checkedD (d : Fin 4) (x : ℕ) : Bool := (column x).zipIdx.all fun z =>
  decide (doubleRule d z.1 ((dw d >>> (26*(start x + z.2))) % 2^26))
def checkedT (a : Fin 6) : Bool := tripleMenu.zipIdx.all fun z =>
  decide (tripleRule a z.1 ((tw a >>> (39*z.2)) % 2^39))

theorem join {f : ℕ → Bool} {P Q : List ℕ} (p : ∀ x ∈ P, f x = true)
    (q : ∀ x ∈ Q, f x = true) : ∀ x ∈ P ++ Q, f x = true :=
  fun x h => (List.mem_append.mp h).elim (p x) (q x)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch0_0 : ∀ x ∈ [2], checkedD 0 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch0_1 : ∀ x ∈ [4], checkedD 0 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch0_2 : ∀ x ∈ [8], checkedD 0 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch0_3 : ∀ x ∈ [9], checkedD 0 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch0_4 : ∀ x ∈ [13], checkedD 0 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch0_5 : ∀ x ∈ [14], checkedD 0 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch0_6 : ∀ x ∈ [15, 17], checkedD 0 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch0_7 : ∀ x ∈ [18, 19], checkedD 0 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch0_8 : ∀ x ∈ [20, 23], checkedD 0 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch0_9 : ∀ x ∈ [25, 27, 32], checkedD 0 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch0_10 : ∀ x ∈ [54, 55, 62, 63], checkedD 0 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch0_11 : ∀ x ∈ [67, 86, 87, 96, 101, 109, 110, 111, 126, 156, 157, 192, 193, 255, 292, 293, 312, 313, 482], checkedD 0 x = true := by decide +kernel
theorem d0 : ∀ x ∈ pool, checkedD 0 x = true :=
  join batch0_0 (join batch0_1 (join batch0_2 (join batch0_3 (join batch0_4 (join batch0_5 (join batch0_6 (join batch0_7 (join batch0_8 (join batch0_9 (join batch0_10 (batch0_11)))))))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch1_0 : ∀ x ∈ [2], checkedD 1 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch1_1 : ∀ x ∈ [4], checkedD 1 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch1_2 : ∀ x ∈ [8], checkedD 1 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch1_3 : ∀ x ∈ [9], checkedD 1 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch1_4 : ∀ x ∈ [13], checkedD 1 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch1_5 : ∀ x ∈ [14], checkedD 1 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch1_6 : ∀ x ∈ [15, 17], checkedD 1 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch1_7 : ∀ x ∈ [18, 19], checkedD 1 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch1_8 : ∀ x ∈ [20, 23], checkedD 1 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch1_9 : ∀ x ∈ [25, 27, 32], checkedD 1 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch1_10 : ∀ x ∈ [54, 55, 62, 63], checkedD 1 x = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem batch1_11 : ∀ x ∈ [67, 86, 87, 96, 101, 109, 110, 111, 126, 156, 157, 192, 193, 255, 292, 293, 312, 313, 482], checkedD 1 x = true := by decide +kernel
theorem d1 : ∀ x ∈ pool, checkedD 1 x = true :=
  join batch1_0 (join batch1_1 (join batch1_2 (join batch1_3 (join batch1_4 (join batch1_5 (join batch1_6 (join batch1_7 (join batch1_8 (join batch1_9 (join batch1_10 (batch1_11)))))))))))

end F.PH5Route
