import Conjectures.TriangleLogSaving.Rt08.Setup
import Conjectures.TriangleLogSaving.Rq10.Exam

noncomputable section
namespace RT8
open JR11Code Finset RQTenData RQTenRefine JG11
def paths : Finset Route := {(0, 1, 2), (3, 8, 17), (25, 28, 31), (32, 40, 48), (49, 51, 64), (69, 73, 76), (77, 81, 84), (85, 90, 95), (98, 105, 108), (110, 113, 115), (116, 120, 124), (126, 127, 129), (130, 134, 138), (139, 140, 147), (149, 151, 154), (163, 166, 169), (5, 11, 12), (14, 16, 19), (26, 27, 33), (36, 38, 39), (41, 45, 46), (54, 55, 61), (65, 67, 72), (74, 78, 79), (4, 7, 9), (10, 13, 15), (21, 23, 30), (42, 44, 57), (58, 59, 60), (63, 71, 80), (86, 88, 91), (92, 96, 101), (6, 18, 20), (22, 24, 29), (34, 35, 37), (43, 47, 50), (52, 53, 56), (62, 66, 68), (70, 75, 82), (83, 87, 93)}
def possible := (paths ×ˢ paths).filter fun e => e.1.1 < e.2.1
def τ := Equiv.swap (77 : ℕ) 85 * Equiv.swap (81 : ℕ) 90 * Equiv.swap (84 : ℕ) 95 *
  Equiv.swap (4 : ℕ) 21 * Equiv.swap (7 : ℕ) 23 * Equiv.swap (9 : ℕ) 30 *
  Equiv.swap (10 : ℕ) 42 * Equiv.swap (13 : ℕ) 44 * Equiv.swap (15 : ℕ) 57 *
  Equiv.swap (62 : ℕ) 70 * Equiv.swap (66 : ℕ) 75 * Equiv.swap (68 : ℕ) 82

def freeRows := ((range 175).filter fun i =>
  (row i \ RQTenPub.U).card = 1 ∨ (row i \ RQTenPub.U).card = 3).biUnion
  (fun i => row i \ RQTenPub.U)

def goalRows := ((RQTenPub.B ∪ RQTenPub.T).filter fun i =>
  row i \ RQTenPub.U ⊆ freeRows) ∪ {0,108,110,141,163}

def freeSet : Finset ℕ := {89,94,97,99,102,103,106,107,112,114,117,118,119,121,122,123,125,128,131,132,135,136,137,141,142,143,144,145,146,150,152,153,155,156,160,162,164,165,167,168,170}
def required : Finset ℕ := {0,1,7,10,11,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,112,113,114,115,116,117,119,123,124,125,126,127,129,131,132,133,134,135,136,137,141,143,144,145,146,148,149,151,153,154,155,157,160,161,162,163,165,168,169,170,171,172,174}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
lemma free_eq : freeRows = freeSet := by
  rw [freeRows,RQTenPub.fixed_eq,RQTenPub.full]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
lemma goal_eq : goalRows = required := by
  rw [goalRows,free_eq,RQTenPub.cheap_eq,RQTenPub.trio_eq,RQTenPub.fixed_eq,RQTenPub.full]
  decide +kernel

def attempt (e : Exchange) (J : Finset ℕ) : Prop :=
  ∃ g : ℕ → ℕ, turn (sourceF8 e) g ∧ RQTenPub.short g J

def witness : ℕ := 0x65aa89f2884139a419b15968566908893990a1117976a30a28e2221a446958b03a0986b6c805e248a741e7c867d7e094263087716348120050189507f0f3312294007568d3b9159730c7b00797a70a14c61a7256f62029c575f3f1b646954768fa9a5477555388352724d6d87923c65685b3e944a2f5d454451a61d3d100d5339368c37432b2d1835264971679d820e27313260232c4b4faa6e489e1a044e2e5c2aa358140b3a1f19781c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma perm : RQTenPub.certified witness false = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma small : ∀ i ∈ required, RQTenPub.cheap witness i = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma preserves : twist (fun x => fzero (τ x)) (q ∘ RQTenPub.unpack witness) := by
  unfold twist
  decide +kernel

lemma positive : ∃ g : ℕ → ℕ, turn (fun x => fzero (τ x)) g ∧ RQTenPub.short g required :=
  ⟨_,(turn_iff _ _).mpr preserves,RQTenPub.witness perm small⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma need : ∀ r ∈ range 73, safeRows.testBit r = true →
    RQTenData.side false r = true ∧ ∀ i ∈ [number.get r,nested.get r,third.get r],
      i ∈ required ∧ i < 175 := by decide +kernel

end RT8
end
