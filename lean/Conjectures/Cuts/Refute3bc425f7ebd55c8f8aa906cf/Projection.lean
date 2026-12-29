import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Slabs
import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Descent

-- SPDX-License-Identifier: Apache-2.0
/- Projection of the centers, with multiplicities, from a horizontal strip.
Translate and then return each center to its former strip. -/
namespace TilingPlane
open Set Function
open scoped Classical
noncomputable section
variable {T : Set V}

lemma Period.zero (T : Set V) : Period T 0 := by
  intro z
  rw [add_zero]

lemma Period.zmul {a : V} (h : Period T a) (n : ℤ) : Period T (n • a) := by
  have e : Function.Periodic (center T) a := h.center_eq
  exact Period.of_center_eq (e.zsmul n)

def rowHeight (h y : ℝ) := ⌊y / h⌋

lemma height_eq {h : ℝ} (hh : 0 < h) (y : ℝ) (j : ℤ) :
    rowHeight h y = j ↔ y ∈ Ico (j • h) (j • h + h) := by
  rw [rowHeight,Int.floor_eq_iff,mem_Ico,le_div_iff₀ hh, div_lt_iff₀ hh,zsmul_eq_mul, add_mul,one_mul]

lemma same_height {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    ∃! n : ℤ, rowHeight h (x - n • h) = rowHeight h y := by
  simp only [height_eq hh]
  exact existsUnique_sub_zsmul_mem_Ico hh x _

def moved (h : ℝ) (v : V) (p q : T) : Prop :=
  rowHeight h (q.val 1) = rowHeight h (p.val 1) ∧
    ∃ n : ℤ, q.val = p.val - v - n • pt 0 h

lemma moved_back {h : ℝ} {v : V} {p q : T} (e : moved h v p q) :
    moved h (-v) q p := by
  obtain ⟨eh,n,en⟩ := e
  exact ⟨eh.symm, -n, by rw [en, neg_smul]; abel⟩

lemma unique_moved {h : ℝ} (hh : 0 < h) (hr : Period T (pt 0 h))
    {v : V} (hp : Period T v) (p : T) : ∃! q : T, moved h v p q := by
  obtain ⟨n,hn,hu⟩ := same_height hh ((p.val - v) 1) (p.val 1)
  let r : T := ⟨p.val - v, hp.sub_mem p⟩
  let q : T := ⟨r.val - n • pt 0 h, (hr.zmul n).sub_mem r⟩
  refine ⟨q,⟨?_, n,rfl⟩,?_⟩
  · exact hn
  rintro t ⟨he,m,hm⟩
  rw [hm] at he
  have hmn : m = n := hu m he
  subst m
  exact Subtype.ext hm

def shadow (ht : localSet T) (h : ℝ) : Row T where
  site t := t.val 0
  wt t := mark (t.val 1 ∈ Ico 0 h)
  small C := by
    apply (local_two ht 0 1 (by decide) C h).subset
    rintro p ⟨hp,hq⟩
    have e : p.val 1 ∈ Ico 0 h := by
      by_contra hn
      exact hp (mark_no hn)
    exact ⟨hq,by rw [abs_of_nonneg e.1]; exact e.2.le⟩

lemma shadow_load (ht : localSet T) (a b x h : ℝ) :
    (bandRow ht (u := 0) (v := 1) (by decide) x a b).count h =
      (shadow ht h).load a b x := by
  apply finsum_congr
  intro p
  exact mul_comm _ _

lemma shadow_repeats (ht : localSet T) {h : ℝ} (hh : 0 < h) (hr : Period T (pt 0 h))
    {v : V} (hp : Period T v) : (shadow ht h).repeats (v 0) := by
  choose f hf using fun p => (unique_moved hh hr hp p).exists
  have hb : Bijective f := by
    constructor
    · intro a b he
      exact (unique_moved hh hr hp.neg (f b)).unique
        (moved_back (he ▸ hf a : moved h v a (f b))) (moved_back (hf b))
    intro b
    obtain ⟨a,ha⟩ := (unique_moved hh hr hp.neg b).exists
    exact ⟨a,(unique_moved hh hr hp a).unique (hf a) (by simpa only [neg_neg] using moved_back ha)⟩
  refine ⟨Equiv.ofBijective f hb, ?_, ?_⟩
  · intro i
    change (f i).val 0 = i.val 0 - v 0
    obtain ⟨n,hn⟩ := (hf i).2
    simp [hn]
  intro i
  change mark ((f i).val 1 ∈ Ico 0 h) = mark (i.val 1 ∈ Ico 0 h)
  have k (y : ℝ) : y ∈ Ico 0 h ↔ rowHeight h y = 0 := by simp [height_eq hh]
  rw [k,k,(hf i).1]

namespace Row
variable {A : Type} (F : Row A)

lemma atPoint_period {s : ℝ} (h : F.repeats s) : Function.Periodic F.atPoint s := by
  obtain ⟨e,he,hw⟩ := h
  intro x
  unfold atPoint
  conv_rhs => rw [← finsum_comp_equiv e]
  simp only [he,hw,sub_eq_iff_eq_add]

lemma atPoint_small (C : ℝ) :
    {x | F.atPoint x ≠ 0 ∧ |x| ≤ C}.Finite := by
  apply ((F.small C).image F.site).subset
  rintro x ⟨hn, hx⟩
  by_contra he
  apply hn
  rw [F.point_part _ _ hx]
  apply Finset.sum_eq_zero
  intro i hi
  rw [mark_no (show F.site i ≠ x from fun k => he ⟨i,(F.mem_slice C i).mp hi,k⟩),mul_zero]

lemma atPoint_sparse {s : ℝ} (hs : 0 < s) (h : F.repeats s) :
    sparseMod (AddSubgroup.zmultiples s) F.atPoint := by
  apply ((F.atPoint_small s).image (QuotientAddGroup.mk' (AddSubgroup.zmultiples s))).subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨m,hm⟩ := (existsUnique_sub_zsmul_mem_Ico hs x 0).exists
  rw [zero_add] at hm
  have e := (F.atPoint_period h).sub_zsmul_eq (x := x) m
  refine ⟨x-m • s, ⟨e.trans_ne hx, ?_⟩, ?_⟩
  · rw [abs_of_nonneg hm.1]; exact hm.2.le
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-m, by rw [neg_smul]; abel⟩

end Row
end
end TilingPlane
