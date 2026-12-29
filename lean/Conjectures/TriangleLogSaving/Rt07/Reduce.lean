import Conjectures.TriangleLogSaving.Rt07.Cases
import Conjectures.TriangleLogSaving.Rt07.LocalProof
import Conjectures.TriangleLogSaving.Rt07.AllPrices
import Conjectures.TriangleLogSaving.Rt07.Replay

noncomputable section
namespace Crossing
open RQTenRefine RQTenData

def scopeCheck (r : ℕ) : Bool :=
  decide (∀ i ∈ [number.get r,nested.get r,third.get r],
    (i ∈ small ∨ (i = 144 ∧ r = 63)) ∧ i < 175 ∧
    (∀ y ∈ fixed i, (access.get r).testBit (baseline.get y) = true) ∧
    ∀ x ∈ scope r, ∀ y ∈ part i x, ∀ a ∈ xlist x,
      (access.get r).testBit (readChoice a y) = true)

def link (z k : ℕ) : Bool :=
  let e := slot (boards.get z) k
  let r := nums.get e
  decide (e < count ∧ r < 73 ∧ (r = 63 → z = 37) ∧
    (modes.get e = z ∨ (modes.get e = 0 ∧ access.get r &&& changed.get z = 0)))

def checkBoard (z : ℕ) : Bool := z == 1 || (List.range 51).all (link z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt0 : (List.range 10).all (fun j => (checkBoard) (0+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt10 : (List.range 10).all (fun j => (checkBoard) (10+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt20 : (List.range 10).all (fun j => (checkBoard) (20+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt30 : (List.range 10).all (fun j => (checkBoard) (30+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt40 : (List.range 10).all (fun j => (checkBoard) (40+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt50 : (List.range 10).all (fun j => (checkBoard) (50+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt60 : (List.range 10).all (fun j => (checkBoard) (60+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt70 : (List.range 10).all (fun j => (checkBoard) (70+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt80 : (List.range 10).all (fun j => (checkBoard) (80+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt90 : (List.range 10).all (fun j => (checkBoard) (90+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt100 : (List.range 10).all (fun j => (checkBoard) (100+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt110 : (List.range 10).all (fun j => (checkBoard) (110+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt120 : (List.range 10).all (fun j => (checkBoard) (120+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt130 : (List.range 10).all (fun j => (checkBoard) (130+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt140 : (List.range 10).all (fun j => (checkBoard) (140+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt150 : (List.range 10).all (fun j => (checkBoard) (150+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt160 : (List.range 10).all (fun j => (checkBoard) (160+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt170 : (List.range 10).all (fun j => (checkBoard) (170+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt180 : (List.range 10).all (fun j => (checkBoard) (180+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt190 : (List.range 10).all (fun j => (checkBoard) (190+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem linkedAt200 : (List.range 6).all (fun j => (checkBoard) (200+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem linked : (List.range 206).all (checkBoard) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  by_cases h0 : i < 10
  · have he : 0+(i-0) = i := by omega
    have hx : (checkBoard) (0+(i-0)) = true := List.all_eq_true.mp linkedAt0 (i-0) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h10 : i < 20
  · have he : 10+(i-10) = i := by omega
    have hx : (checkBoard) (10+(i-10)) = true := List.all_eq_true.mp linkedAt10 (i-10) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h20 : i < 30
  · have he : 20+(i-20) = i := by omega
    have hx : (checkBoard) (20+(i-20)) = true := List.all_eq_true.mp linkedAt20 (i-20) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h30 : i < 40
  · have he : 30+(i-30) = i := by omega
    have hx : (checkBoard) (30+(i-30)) = true := List.all_eq_true.mp linkedAt30 (i-30) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h40 : i < 50
  · have he : 40+(i-40) = i := by omega
    have hx : (checkBoard) (40+(i-40)) = true := List.all_eq_true.mp linkedAt40 (i-40) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h50 : i < 60
  · have he : 50+(i-50) = i := by omega
    have hx : (checkBoard) (50+(i-50)) = true := List.all_eq_true.mp linkedAt50 (i-50) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h60 : i < 70
  · have he : 60+(i-60) = i := by omega
    have hx : (checkBoard) (60+(i-60)) = true := List.all_eq_true.mp linkedAt60 (i-60) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h70 : i < 80
  · have he : 70+(i-70) = i := by omega
    have hx : (checkBoard) (70+(i-70)) = true := List.all_eq_true.mp linkedAt70 (i-70) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h80 : i < 90
  · have he : 80+(i-80) = i := by omega
    have hx : (checkBoard) (80+(i-80)) = true := List.all_eq_true.mp linkedAt80 (i-80) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h90 : i < 100
  · have he : 90+(i-90) = i := by omega
    have hx : (checkBoard) (90+(i-90)) = true := List.all_eq_true.mp linkedAt90 (i-90) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h100 : i < 110
  · have he : 100+(i-100) = i := by omega
    have hx : (checkBoard) (100+(i-100)) = true := List.all_eq_true.mp linkedAt100 (i-100) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h110 : i < 120
  · have he : 110+(i-110) = i := by omega
    have hx : (checkBoard) (110+(i-110)) = true := List.all_eq_true.mp linkedAt110 (i-110) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h120 : i < 130
  · have he : 120+(i-120) = i := by omega
    have hx : (checkBoard) (120+(i-120)) = true := List.all_eq_true.mp linkedAt120 (i-120) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h130 : i < 140
  · have he : 130+(i-130) = i := by omega
    have hx : (checkBoard) (130+(i-130)) = true := List.all_eq_true.mp linkedAt130 (i-130) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h140 : i < 150
  · have he : 140+(i-140) = i := by omega
    have hx : (checkBoard) (140+(i-140)) = true := List.all_eq_true.mp linkedAt140 (i-140) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h150 : i < 160
  · have he : 150+(i-150) = i := by omega
    have hx : (checkBoard) (150+(i-150)) = true := List.all_eq_true.mp linkedAt150 (i-150) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h160 : i < 170
  · have he : 160+(i-160) = i := by omega
    have hx : (checkBoard) (160+(i-160)) = true := List.all_eq_true.mp linkedAt160 (i-160) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h170 : i < 180
  · have he : 170+(i-170) = i := by omega
    have hx : (checkBoard) (170+(i-170)) = true := List.all_eq_true.mp linkedAt170 (i-170) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h180 : i < 190
  · have he : 180+(i-180) = i := by omega
    have hx : (checkBoard) (180+(i-180)) = true := List.all_eq_true.mp linkedAt180 (i-180) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h190 : i < 200
  · have he : 190+(i-190) = i := by omega
    have hx : (checkBoard) (190+(i-190)) = true := List.all_eq_true.mp linkedAt190 (i-190) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h200 : i < 206
  · have he : 200+(i-200) = i := by omega
    have hx : (checkBoard) (200+(i-200)) = true := List.all_eq_true.mp linkedAt200 (i-200) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  omega


def inUse : List ℕ := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 53, 54, 55, 57, 58, 62, 63, 65]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem poolOK : (List.range count).all (fun e => inUse.contains (nums.get e)) = true := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem coveredRowsAt0 : (List.range 6).all (fun j => (fun i => scopeCheck (inUse.getD i 0)) (0+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem coveredRowsAt6 : (List.range 6).all (fun j => (fun i => scopeCheck (inUse.getD i 0)) (6+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem coveredRowsAt12 : (List.range 6).all (fun j => (fun i => scopeCheck (inUse.getD i 0)) (12+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem coveredRowsAt18 : (List.range 6).all (fun j => (fun i => scopeCheck (inUse.getD i 0)) (18+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem coveredRowsAt24 : (List.range 6).all (fun j => (fun i => scopeCheck (inUse.getD i 0)) (24+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem coveredRowsAt30 : (List.range 6).all (fun j => (fun i => scopeCheck (inUse.getD i 0)) (30+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem coveredRowsAt36 : (List.range 6).all (fun j => (fun i => scopeCheck (inUse.getD i 0)) (36+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem coveredRowsAt42 : (List.range 6).all (fun j => (fun i => scopeCheck (inUse.getD i 0)) (42+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem coveredRowsAt48 : (List.range 3).all (fun j => (fun i => scopeCheck (inUse.getD i 0)) (48+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem coveredRows : (List.range 51).all (fun i => scopeCheck (inUse.getD i 0)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  by_cases h0 : i < 6
  · have he : 0+(i-0) = i := by omega
    have hx : (fun i => scopeCheck (inUse.getD i 0)) (0+(i-0)) = true := List.all_eq_true.mp coveredRowsAt0 (i-0) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h6 : i < 12
  · have he : 6+(i-6) = i := by omega
    have hx : (fun i => scopeCheck (inUse.getD i 0)) (6+(i-6)) = true := List.all_eq_true.mp coveredRowsAt6 (i-6) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h12 : i < 18
  · have he : 12+(i-12) = i := by omega
    have hx : (fun i => scopeCheck (inUse.getD i 0)) (12+(i-12)) = true := List.all_eq_true.mp coveredRowsAt12 (i-12) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h18 : i < 24
  · have he : 18+(i-18) = i := by omega
    have hx : (fun i => scopeCheck (inUse.getD i 0)) (18+(i-18)) = true := List.all_eq_true.mp coveredRowsAt18 (i-18) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h24 : i < 30
  · have he : 24+(i-24) = i := by omega
    have hx : (fun i => scopeCheck (inUse.getD i 0)) (24+(i-24)) = true := List.all_eq_true.mp coveredRowsAt24 (i-24) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h30 : i < 36
  · have he : 30+(i-30) = i := by omega
    have hx : (fun i => scopeCheck (inUse.getD i 0)) (30+(i-30)) = true := List.all_eq_true.mp coveredRowsAt30 (i-30) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h36 : i < 42
  · have he : 36+(i-36) = i := by omega
    have hx : (fun i => scopeCheck (inUse.getD i 0)) (36+(i-36)) = true := List.all_eq_true.mp coveredRowsAt36 (i-36) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h42 : i < 48
  · have he : 42+(i-42) = i := by omega
    have hx : (fun i => scopeCheck (inUse.getD i 0)) (42+(i-42)) = true := List.all_eq_true.mp coveredRowsAt42 (i-42) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h48 : i < 51
  · have he : 48+(i-48) = i := by omega
    have hx : (fun i => scopeCheck (inUse.getD i 0)) (48+(i-48)) = true := List.all_eq_true.mp coveredRowsAt48 (i-48) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  omega


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma scopeReady (e : ℕ) (he : e < count) : scopeCheck (nums.get e) = true := by
  have hm : nums.get e ∈ inUse := List.contains_iff_mem.mp (List.all_eq_true.mp poolOK e (List.mem_range.mpr he))
  have hd : ∀ r ∈ inUse, ∃ i ∈ List.range 51, inUse.getD i 0 = r := by decide +kernel
  obtain ⟨i,hi,eq⟩ := hd _ hm
  rw [← eq]
  exact List.all_eq_true.mp coveredRows i hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma unshift (u : ℕ) : move 0 u = u := by
  have h : changed.get 0 = 0 := by decide +kernel
  simp [move,h]


-- Keep the row index symbolic while transferring costs. In particular,
-- proving agreement on a deck does not need to unfold the search bank.
def usedRanks (r i : ℕ) : Prop :=
  (∀ y ∈ fixed i, (access.get r).testBit (baseline.get y) = true) ∧
  ∀ x ∈ scope r, ∀ y ∈ part i x, ∀ a ∈ xlist x,
    (access.get r).testBit (readChoice a y) = true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma usedAt {σ : ℕ → ℕ} (cov : Cover σ xlist) (law : Law σ)
    {r i : ℕ} (hr : r < 73) (hu : usedRanks r i) (y : ℕ) (hy : y ∈ deck r i) :
    (access.get r).testBit (σ y) = true := by
  rcases List.mem_append.mp hy with h|h
  · have hfix : σ y = baseline.get y := law.fixed y (List.mem_filter.mp h).1
    rw [hfix]
    exact hu.1 y h
  obtain ⟨x,hx,hy'⟩ := List.mem_flatMap.mp h
  have xb := (arranged r (Finset.mem_range.mpr hr)).2.1 x hx
  obtain ⟨a,ha,ca⟩ := cov x xb
  obtain ⟨ba,idx,_⟩ := (Crossing.gro Crossing.testX xb).2 a ha
  have he : σ y = readChoice a y :=
    law.image a ba ca y (idx.symm ▸ (List.mem_filter.mp hy').1)
  rw [he]
  exact hu.2 x hx y hy' a ha

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma unchanged {r z v : ℕ} (miss : access.get r &&& changed.get z = 0)
    (known : (access.get r).testBit v = true) : move 0 v = move z v := by
  have h := congrArg (fun m : ℕ => m.testBit v) miss
  simp only [Nat.testBit_and,known,Bool.true_and,Nat.zero_testBit] at h
  rw [unshift]
  simp [move,h]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma sameCost {f g : ℕ → ℕ} {i : ℕ}
    (same : RQTenNeed.valTag f (RQTenNeed.cells i) = RQTenNeed.valTag g (RQTenNeed.cells i)) :
    RQTenNeed.price f i = RQTenNeed.price g i := by
  unfold RQTenNeed.price
  rw [same]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma costAgreement {σ : ℕ → ℕ} (cov : Cover σ xlist) (law : Law σ)
    {r i z : ℕ} (hr : r < 73) (hi : i ∈ [number.get r,nested.get r,third.get r])
    (hu : usedRanks r i) (miss : access.get r &&& changed.get z = 0) :
    RQTenNeed.price (move 0 ∘ σ) i = RQTenNeed.price (move z ∘ σ) i := by
  have agree : RQTenNeed.valTag (move 0 ∘ σ) (deck r i) =
      RQTenNeed.valTag (move z ∘ σ) (deck r i) :=
    tag_congr (fun y hy => unchanged miss (usedAt cov law hr hu y hy))
  exact sameCost ((deck_cost (move 0 ∘ σ) r hr i hi).symm.trans
    (agree.trans (deck_cost (move z ∘ σ) r hr i hi)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma requestedIn (A : Finset ℕ) {r i z : ℕ} (sp : r = 63 → z = 37)
    (which : i ∈ A ∨ (i = 144 ∧ r = 63)) :
    i ∈ (if z = 37 then insert 144 A else A) := by
  rcases which with h|⟨h,q⟩
  · by_cases hz : z = 37
    · rw [if_pos hz]
      exact Finset.mem_insert_of_mem h
    rw [if_neg hz]
    exact h
  · rw [if_pos (sp q),h]
    exact Finset.mem_insert_self _ _

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma requested {r i z : ℕ} (sp : r = 63 → z = 37)
    (which : i ∈ small ∨ (i = 144 ∧ r = 63)) : i ∈ targetRows z :=
  requestedIn small sp which

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma localCost {σ : ℕ → ℕ} (cov : Cover σ xlist) (law : Law σ)
    {z m r : ℕ}
    (cost : ∀ i ∈ targetRows z, i < 175 → RQTenNeed.price (move z ∘ σ) i ≤ 73)
    (hr : r < 73) (special : r = 63 → z = 37)
    (adapt : m = z ∨ (m = 0 ∧ access.get r &&& changed.get z = 0))
    (hw : scopeCheck r = true) (i : ℕ) (hi : i ∈ [number.get r,nested.get r,third.get r]) :
    RQTenNeed.price (move m ∘ σ) i ≤ 73 := by
  unfold scopeCheck at hw
  have hh := of_decide_eq_true hw
  obtain ⟨which,bound,hu⟩ := hh i hi
  have cheap := cost i (requested special which) bound
  rcases adapt with same|⟨zero,miss⟩
  · rw [same]
    exact cheap
  rw [zero,costAgreement cov law hr hi hu miss]
  exact cheap

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma examAt (e : ℕ) (he : e < count) : exam e = true :=
  allPrices e (Nat.zero_le e) he

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma localWitness {σ : ℕ → ℕ} (leg : Legal σ) (cov : Cover σ xlist) (law : Law σ)
    (z : ℕ) (cost : ∀ i ∈ targetRows z, i < 175 → RQTenNeed.price (move z ∘ σ) i ≤ 73)
    (e : ℕ) (he : e < count) (hr : nums.get e < 73)
    (sp : nums.get e = 63 → z = 37)
    (ha : modes.get e = z ∨
      (modes.get e = 0 ∧ access.get (nums.get e) &&& changed.get z = 0)) :
    nums.get e < 73 ∧ Woven σ e :=
  ⟨hr, Crossing.woven_of (e := e) leg cov law hr (examAt e he)
    (localCost cov law cost hr sp ha (scopeReady e he))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma goodLink (z : ℕ) (hz : z < 206) (hz' : z ≠ 1) (k : ℕ) (hk : k < 51) :
    link z k = true := by
  have hh := List.all_eq_true.mp linked z (List.mem_range.mpr hz)
  simp only [checkBoard,Bool.or_eq_true,beq_iff_eq] at hh
  exact List.all_eq_true.mp (hh.resolve_left hz') k (List.mem_range.mpr hk)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma slotWitness {σ : ℕ → ℕ} (leg : Legal σ) (cov : Cover σ xlist) (law : Law σ)
    (z : ℕ) (hz : z < 206) (hz' : z ≠ 1)
    (cost : ∀ i ∈ targetRows z, i < 175 → RQTenNeed.price (move z ∘ σ) i ≤ 73)
    (k : ℕ) (hk : k < 51) :
    nums.get (slot (boards.get z) k) < 73 ∧ Woven σ (slot (boards.get z) k) := by
  have h := goodLink z hz hz' k hk
  simp only [link,decide_eq_true_eq] at h
  exact localWitness leg cov law z cost (slot (boards.get z) k)
    h.1 h.2.1 h.2.2.1 h.2.2.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma fitsBoard {σ : ℕ → ℕ} (leg : Legal σ) (cov : Cover σ xlist) (law : Law σ)
    (z : ℕ) (hz : z < 206) (hz' : z ≠ 1)
    (cost : ∀ i ∈ targetRows z, i < 175 → RQTenNeed.price (move z ∘ σ) i ≤ 73) :
    Consistent (board z) (Crossing.allowed σ) :=
  Crossing.consistent leg cov (boards.get z) (slotWitness leg cov law z hz hz' cost)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem impossible (z : ℕ) (hz : z < 206) (hz' : z ≠ 1)
    (bad : Cleared (board z) 0) : ¬ Trial (candidate z) (targetRows z) := by
  rintro ⟨g,ht,hs⟩
  obtain ⟨σ,legal,cov,law,cost⟩ := necessary z hz hz' ht hs
  exact RQTenRefine.root bad (fitsBoard legal cov law z hz hz' cost)

end Crossing
end
