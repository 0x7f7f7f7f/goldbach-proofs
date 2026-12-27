import Conjectures.TriangleLogSaving.Ph02.Certificate
import Conjectures.TriangleLogSaving.Ow05.Table

namespace PH2
open F Finset PBGuard
open scoped Classical

def cells (bad : ℕ) := (range 184).filter fun e => bad.testBit e

private theorem layout {H : Finset (Finset ℕ)} {t : ℕ}
    (hFirst : ∀ i : Fin 169, ouRM t i.val = code (idx i.val))
    (hLast : (range 15).image (fun i => ouRow t (i+169)) = H) :
    table t = B ∪ H := by
  have start (i : ℕ) (hi : i < 169) : ouRow t i = r (idx i) := by
    have h : ouRM t i = code (idx i) := hFirst ⟨i,hi⟩
    unfold ouRow r
    rw [h]
    rfl
  rw [B, ← Twin.deck, image_image, ← hLast]
  ext C
  simp only [table,mem_image,mem_range,mem_union,Function.comp_apply]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases h : i < 169
    · exact .inl ⟨i,h,(start i h).symm⟩
    · exact .inr ⟨i-169,by omega,by rw [Nat.sub_add_cancel (by omega)]⟩
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · exact ⟨i,by omega,start i hi⟩
    · exact ⟨i+169,by omega,rfl⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem layoutX : table tX = B ∪ X := by
  apply layout <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem layoutY : table tY = B ∪ Y := by
  apply layout <;> decide +kernel

theorem allDanger {H : Finset (Finset ℕ)} {t bad flag : ℕ}
    (hl : table t = B ∪ H) (res : Result t bad flag)
    (lower : ∀ e < 184, bad.testBit e = true → ¬ inj pos ((table t).erase (ouRow t e))) :
    danger H = (cells bad).image (ouRow t) := by
  unfold danger
  rw [← hl]
  ext C
  constructor
  · intro h
    obtain ⟨mem,hn⟩ := mem_filter.mp h
    obtain ⟨e,he,rfl⟩ := mem_image.mp mem
    refine mem_image_of_mem _ (mem_filter.mpr ⟨he,?_⟩)
    cases ht : bad.testBit e with
    | false => exact (hn (res.clean e (mem_range.mp he) ht)).elim
    | true => rfl
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hb⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_image_of_mem _ hi,lower e (mem_range.mp hi) hb⟩

private theorem idx_of_mem {s i : ℕ} (h : i ∈ cells s) : i < 184 :=
  mem_range.mp (mem_filter.mp h).1

private theorem countRows {t bad flag : ℕ} (res : Result t bad flag) (m : ℕ) :
    ((cells m).image (ouRow t)).card = (cells m).card := by
  apply card_image_of_injOn
  intro i hi j hj
  exact res.distinct i j (idx_of_mem hi) (idx_of_mem hj)

private theorem diffRows {t bad flag : ℕ} (res : Result t bad flag) (m n : ℕ) :
    (cells m).image (ouRow t) \ (cells n).image (ouRow t) =
      (cells m \ cells n).image (ouRow t) := by
  ext C
  constructor
  · intro h
    obtain ⟨hm,hn⟩ := mem_sdiff.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,fun hn' => hn (mem_image_of_mem _ hn')⟩)
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ hm,?_⟩
    intro hh
    obtain ⟨j,hj,eq⟩ := mem_image.mp hh
    exact hn (res.distinct j i (idx_of_mem hj) (idx_of_mem hm) eq ▸ hj)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem figures
    (res : Result tX badX 0)
    (dx : danger X = (cells badX).image (ouRow tX))
    (dy : danger Y = (cells badY).image (ouRow tY)) :
    (danger X).card = 108 ∧ (danger Y).card = 108 ∧
    (danger X \ danger Y) = {r 2} ∧ (danger Y \ danger X) = {r 12} := by
  have key : ∀ i ∈ cells badY, ouRM tY i = ouRM tX i := by decide +kernel
  have align : (cells badY).image (ouRow tY) = (cells badY).image (ouRow tX) := by
    apply image_congr
    intro i hi
    unfold ouRow
    rw [key i hi]
  rw [dx,dy,align,countRows res,countRows res,diffRows res,diffRows res]
  have ex : cells badX \ cells badY = {2} := by decide +kernel
  have ey : cells badY \ cells badX = {12} := by decide +kernel
  rw [ex,ey,image_singleton,image_singleton]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem possible_iff {t : ℕ} {H : Finset (Finset ℕ)} (hl : table t = B ∪ H)
    {q : Finset ℕ × Finset (Finset ℕ)} : q ∈ pairs H ↔ possible t q := by
  unfold pairs possible
  rw [hl,mem_filter,mem_product]
  exact and_assoc

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem noneX (res : Result tX badX 0) : pairs X = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q h
  exact Nat.zero_ne_one (res.only q ((possible_iff (q := q) layoutX).mp h)).1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem oneY (res : Result tY badY 1)
    (h : collision ((table tY).erase (ouRow tY 71)) {ouRow tY 115,ouRow tY 146}) :
    pairs Y = {(r 74,{r 119,r 151})} := by
  have row (i : ℕ) (hi : i < 184) : ouRow tY i ∈ table tY :=
    mem_image_of_mem _ (mem_range.mpr hi)
  have key : singlePair tY = (r 74,{r 119,r 151}) := by decide +kernel
  rw [← key]
  ext q
  rw [possible_iff layoutY,mem_singleton]
  constructor
  · exact fun hh => (res.only q hh).2
  · rintro rfl
    refine ⟨row 71 (by decide),mem_powersetCard.mpr ⟨?_,?_⟩,?_,h⟩
    · exact insert_subset (row 115 (by decide)) (singleton_subset_iff.mpr (row 146 (by decide)))
    · decide +kernel
    · decide +kernel

end PH2
