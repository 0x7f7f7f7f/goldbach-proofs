import Mathlib
import Conjectures.TriangleLogSaving.Ph03.Balance
import Conjectures.TriangleLogSaving.Ph03.Space
import Conjectures.TriangleLogSaving.Ph03.Checked

namespace F.SixProbe
open Finset


theorem guides {S : Finset ℕ} (rd : Cup.ready S)
    (k : ℕ) (hk : k < 9) :
    1 ≤ (S.filter fun i => slot i ∈ wanted k).card := by
  obtain ⟨i,hi,hm⟩ := rd.2 (guide k) (dim_data.2.2.1 k (List.mem_range.mpr hk))
  have h := checked i (rd.1 _ hi)
  simp only [check,Bool.and_eq_true] at h
  have g := List.all_eq_true.mp h.1.2 k (List.mem_range.mpr hk)
  refine card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
  simpa only [hm,Bool.not_true,Bool.false_or,decide_eq_true_eq] using g

theorem quiet {i k : ℕ} (hi : i < 4777) (hk : k < 10) (hn : slot i ∉ selected k) :
    ∀ j ∈ frame k, coeff (extra i) j = 0 := by
  intro j hj
  have nn : slot i ≠ 18 := by
    intro h
    exact hn (h.symm ▸ (dim_data.1 k (List.mem_range.mpr hk)).2)
  have he := checked i hi
  simp only [check,Bool.and_eq_true,if_neg nn,decide_eq_true_eq] at he
  have ha := good_axis (frame_lt hj)
  have hm := List.all_eq_true.mp he.2 j ha
  simp only [clean,Bool.or_eq_true,beq_iff_eq] at hm
  have h : byteAt (scan (extra i)) j = mid := hm.resolve_right fun m =>
    hn (dim_data.2.2.2 (slot i) (List.mem_range.mpr he.1.1) j ha k (List.mem_range.mpr hk) hj m)
  rw [coeff,h,sub_self]

/- Each triple gives a five dimensional space on which deleting one more
    row must leave an injective family. Hence six rows are needed. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem six {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ} (ha : Encodes H a)
    (hs : safe pos (B ∪ H)) (rd : Cup.ready (H.image a))
    (k : ℕ) (hk : k < 10) :
    6 ≤ ((H.image a).filter fun i => slot i ∈ selected k).card := by
  let S := H.image a
  let A := S.filter fun i => slot i ∈ selected k
  have req (e : ℕ) (he : e ∈ S) : 5 ≤ (A.erase e).card := by
    rw [← (dim_data.1 k (List.mem_range.mpr hk)).1]
    apply by_rank
    obtain ⟨M,hM,rfl⟩ := mem_image.mp he
    intro w hw
    have hwk : within (frame k) := fun _ hj => frame_lt hj
    apply unique hwk
    apply safe_bound hs hk (mem_union_right B hM)
    · intro i hi hn _
      rw [show r i = paint (code i) from rfl,action hwk]
      exact zero_at w (fun j hj => frame_avoid hj hi hn)
    intro C hc hn
    have ix := ha.2 C hc
    rw [flip_at ix,action hwk]
    by_cases hi : slot (a C) ∈ selected k
    · exact hw _ (mem_erase.mpr ⟨fun e => hn (ha.1 hc hM e),
        mem_filter.mpr ⟨mem_image_of_mem _ hc,hi⟩⟩)
    exact zero_at w (quiet ix.1 hk hi)
  obtain ⟨b,hb,_⟩ := rd.2 0 (by decide)
  have base := (req b hb).trans (card_le_card (erase_subset b A))
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < A.card by omega)
  have low := req e (mem_filter.mp he).1
  rw [card_erase_of_mem he] at low
  change 6 ≤ A.card
  omega

end F.SixProbe
