import Conjectures.TriangleLogSaving.Rt03.GraphBase
import Mathlib.Combinatorics.Enumerative.DoubleCounting

open Finset
open RQTenData (pick pick_mono Can denied10)
open scoped Classical
namespace RTThree

/-- The first 54 masks cover every target. Repeating the first 50 masks
    after all 57 gives a double cover with 107 slots. -/
def accepts : List ℕ :=
  [90469, 104601, 19229, 101433, 58637, 57461, 98801, 25119, 98845, 35417, 34215, 51353,
  34845, 8301, 41005, 69661, 2417, 115785, 3157, 10381, 13837, 92683, 106288, 75459, 83225,
  25513, 380, 73900, 19809, 5233, 52548, 35208, 92416, 68932, 10294, 63496, 84266, 63808,
  71752, 100448, 82264, 27217, 114977, 11592, 43043, 69729, 22688, 92676, 8262, 8579, 67613,
  67877, 28997, 20773, 84532, 29761, 6181]

private def slot (j : ℕ) := accepts.getD (j % 57) 0

/-- Two bytes per target record distinct covering slots, one below 54. -/
private def slotsOK : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: ks, w =>
    let i := w % 256
    let j := w / 256 % 256
    decide (i < 54 ∧ j < 107 ∧ i ≠ j ∧ k &&& slot i = k ∧ k &&& slot j = k) &&
      slotsOK ks (w / 65536)

private theorem slot_pair {ks : List ℕ} {w : ℕ} (h : slotsOK ks w = true) :
    ∀ k ∈ ks, ∃ i j : ℕ, i < 54 ∧ j < 107 ∧ i ≠ j ∧
      k &&& slot i = k ∧ k &&& slot j = k := by
  induction ks generalizing w with
  | nil => simp
  | cons a ks ih =>
    simp only [slotsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨_, _, h.1⟩
    exact ih h.2 k hk

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem pair_table :
    slotsOK denied10 0x632a4a11030103011106060303010301410820152420281111005118390059204e154e153900541b17001b004e1539005f26662d480f480f5a215d243a0160275f26363303013632030133325a211711501741086128210006005d24511833001706060106003f064a113900541b330003010f080f082523230b571e0b045c233d043e05470e0e040e0405043c031609581f4f16581f571e0b0160274209420916030301450c0301652c571e3f063f063d04430a0a04430a11090a05030108050804430a682f672e3734551c672e440b36023b023d04070252193e050500050007020502040240074d14642b6229642b652c5b224c1315134c13371714043900340019006a3119130500460d69300e0d400740070705070440075e254f163a013534561d561d38350f01480f140f4f163c034b123b0249101c103b023b0210023b0233020b011c1042094b121009362210035b22383302010c020c024e154d1451183d040a041d125017430a4b121404430a07020a065219430a0600531a340004020b014c13531a06051a0d460d0500531a42091205460d3c033e050e0d430a07024007 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem slot_mem : ∀ j ∈ range 107, slot j ∈ accepts := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem realize (yes : ∀ m ∈ accepts, Can false (pick m)) :
    ∃ G : ℕ → ℕ → ℕ, ∀ i ∈ range 107, ∀ k : ℕ, k &&& slot i = k → Hit (G i) (pick k) := by
  apply (Classical.skolem (p := fun (i : ℕ) (g : ℕ → ℕ) =>
    i ∈ range 107 → ∀ k : ℕ, k &&& slot i = k → Hit g (pick k))).mp
  intro i
  by_cases hi : i ∈ range 107
  · obtain ⟨g,ht,m,hv,hb⟩ := yes _ (slot_mem i hi)
    refine ⟨g, fun _ k hk => ⟨ht,m,hv,?_⟩⟩
    intro x hx
    exact hb x (union_subset_union (Subset.refl _) (pick_mono hk) hx)
  exact ⟨fun _ => 0, fun hh => (hi hh).elim⟩

/-- The same 57 positive certificates prove both upper bounds. -/
theorem positive {W : Finset (Finset ℕ)}
    (hw : ∀ J ∈ W, ∃ k ∈ denied10, J = pick k)
    (yes : ∀ m ∈ accepts, Can false (pick m)) :
    Cover W 54 ∧ ¬ Pack W 54 := by
  obtain ⟨G,hG⟩ := realize yes
  have pairs : ∀ J ∈ W, ∃ i j : ℕ,
      i < 54 ∧ j < 107 ∧ i ≠ j ∧ Hit (G i) J ∧ Hit (G j) J := by
    intro J hJ
    obtain ⟨k,hk,rfl⟩ := hw J hJ
    obtain ⟨i,j,hi,hj,hij,ai,aj⟩ := slot_pair pair_table k hk
    exact ⟨i,j,hi,hj,hij,hG i (mem_range.mpr (by omega)) k ai,hG j (mem_range.mpr hj) k aj⟩
  constructor
  · refine ⟨G,?_⟩
    intro J hJ
    obtain ⟨i,_,hi,_,_,h,_⟩ := pairs J hJ
    exact ⟨i,mem_range.mpr hi,h⟩
  rintro ⟨A,ha,hcard,hpack⟩
  have bound : A.card * 2 ≤ (range 107).card * 1 := by
    apply card_mul_le_card_mul (fun J j => Hit (G j) J)
    · intro J hJ
      obtain ⟨i,j,hi,hj,hij,ai,aj⟩ := pairs J (mem_powerset.mp ha hJ)
      exact one_lt_card.mpr ⟨i,(mem_bipartiteAbove _).mpr ⟨mem_range.mpr (by omega),ai⟩,
        j,(mem_bipartiteAbove _).mpr ⟨mem_range.mpr hj,aj⟩,hij⟩
    exact fun j _ => hpack (G j)
  rw [hcard, card_range] at bound
  exact (by decide : ¬ 54 * 2 ≤ 107 * 1) bound

end RTThree
