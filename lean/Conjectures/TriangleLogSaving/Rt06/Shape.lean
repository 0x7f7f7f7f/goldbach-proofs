import Conjectures.TriangleLogSaving.Rt06.Setup
import Conjectures.TriangleLogSaving.Rq10.Exam

noncomputable section
namespace RT6
open JR11Code Finset RQTenData RQTenRefine JG11
def paths : Finset Route := {(0, 1, 2), (3, 8, 17), (25, 28, 31), (32, 40, 48), (49, 51, 64), (69, 73, 76), (77, 81, 84), (85, 90, 95), (98, 105, 108), (110, 113, 115), (116, 120, 124), (126, 127, 129), (130, 134, 138), (139, 140, 147), (149, 151, 154), (163, 166, 169), (5, 11, 12), (14, 16, 19), (26, 27, 33), (36, 38, 39), (41, 45, 46), (54, 55, 61), (65, 67, 72), (74, 78, 79), (4, 7, 9), (10, 13, 15), (21, 23, 30), (42, 44, 57), (58, 59, 60), (63, 71, 80), (86, 88, 91), (92, 96, 101), (6, 18, 20), (22, 24, 29), (34, 35, 37), (43, 47, 50), (52, 53, 56), (62, 66, 68), (70, 75, 82), (83, 87, 93)}
def possible := (paths ×ˢ paths).filter fun e => e.1.1 < e.2.1

def freeRows := ((range 175).filter fun i =>
  (row i \ RQTenPub.U).card = 1 ∨ (row i \ RQTenPub.U).card = 3).biUnion
  (fun i => row i \ RQTenPub.U)

def goalRows := ((RQTenPub.B ∪ RQTenPub.T).filter fun i =>
  row i \ RQTenPub.U ⊆ freeRows)

def freeSet : Finset ℕ := {89,94,97,99,102,103,106,107,112,114,117,118,119,121,122,123,125,128,131,132,135,136,137,141,142,143,144,145,146,150,152,153,155,156,160,162,164,165,167,168,170}
def shortC : Finset ℕ := {1,7,10,11,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,109,112,113,114,115,116,117,119,123,124,125,126,127,129,131,132,133,134,135,136,137,143,144,145,146,148,149,151,153,154,155,157,160,161,162,165,168,169,170,171,172,174}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
lemma free_eq : freeRows = freeSet := by
  rw [freeRows,RQTenPub.fixed_eq,RQTenPub.full]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
lemma goal_eq : goalRows = shortC := by
  rw [goalRows,free_eq,RQTenPub.cheap_eq,RQTenPub.trio_eq,RQTenPub.fixed_eq,RQTenPub.full]
  decide +kernel

def attempt (e : Exchange) (J : Finset ℕ) : Prop :=
  ∃ g : ℕ → ℕ, turn (sourceF6 e) g ∧ RQTenPub.short g J

/-- Modes for edges only, the left test, the right test and their union. -/
def rowsOf (b : ℕ) : Finset ℕ :=
  if b = 0 then RQTenPub.eSet else if b = 1 then RQTenPub.bSet
  else if b = 2 then shortC else RQTenPub.bSet ∪ shortC

def attests (m : ℕ) (e : Exchange) (b : ℕ) : Prop :=
  RQTenPub.certified m false = true ∧ (∀ i ∈ rowsOf b, RQTenPub.cheap m i = true) ∧
  twist (sourceF6 e) (q ∘ RQTenPub.unpack m)

lemma ofTest {m : ℕ} {e : Exchange} {b : ℕ} (h : attests m e b) :
    attempt e (rowsOf b) :=
  ⟨_,(turn_iff _ _).mpr h.2.2,RQTenPub.witness h.1 h.2.1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma need (b : ℕ) (hb : b = 1 ∨ b = 2 ∨ b = 3) :
    ∀ r ∈ range 73, (safeRows b).testBit r = true →
    RQTenData.side false r = true ∧ ∀ i ∈ [number.get r,nested.get r,third.get r],
      i ∈ rowsOf b ∧ i < 175 := by
  rcases hb with rfl|rfl|rfl <;> decide +kernel

end RT6
end
