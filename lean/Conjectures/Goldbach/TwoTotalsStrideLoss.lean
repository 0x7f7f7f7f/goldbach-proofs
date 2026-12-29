import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic

open Finset
open scoped Classical
noncomputable section
namespace SR

def irr {ι κ : Type} (s : Finset ι) (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ) (P : ℤ) : Prop :=
    0 < P ∧ (∀ i ∈ s, 0 < a i) ∧ (∀ j ∈ u, 0 < b j) ∧
      (∑ i ∈ s, a i) = P ∧ (∑ j ∈ u, b j) = P ∧
      ∀ X ⊆ s, ∀ Y ⊆ u, (∑ i ∈ X, a i) = (∑ j ∈ Y, b j) →
        X = ∅ ∧ Y = ∅ ∨ X = s ∧ Y = u

end SR
end

open Finset
open scoped Classical
noncomputable section
namespace SR
variable {ι κ : Type} {s : Finset ι} {a : ι → ℤ} {u : Finset κ} {b : κ → ℤ} {P : ℤ}

theorem irr.symm (h : irr s a u b P) : irr u b s a P := by
  obtain ⟨hP, ha, hb, ea, eb, h0⟩ := h
  refine ⟨hP, hb, ha, eb, ea, ?_⟩
  intro Y hY X hX e
  exact (h0 X hX Y hY e.symm).imp And.symm And.symm

theorem irr.nonempty (h : irr s a u b P) : s.Nonempty := by
  have hs := h.2.2.2.1
  by_contra! he
  rw [he, sum_empty] at hs
  exact h.1.ne hs

theorem irr.total_le (h : irr s a u b P) {i : ι} (hi : i ∈ s) : a i ≤ P :=
  (single_le_sum (fun l hl => (h.2.1 l hl).le) hi).trans_eq h.2.2.2.1

theorem irr.maxima (h : irr s a u b P) :
    ∃ i ∈ s, ∀ l ∈ s, a l ≤ a i :=
  s.exists_max_image a h.nonempty

theorem erase_size {i : ι} (hi : i ∈ s) : ((s.erase i).card : ℤ) = s.card - 1 := by
  have hcard := card_pos.mpr (show s.Nonempty from ⟨i, hi⟩)
  rw [card_erase_of_mem hi]
  omega

theorem irr.forbid (h : irr s a u b P) {i : ι} {j : κ} (hi : i ∈ s) (hj : j ∈ u)
    {b' : κ → ℤ} (hbe : ∀ l ∈ u.erase j, b l = b' l) :
    ∀ X ⊆ s.erase i, ∀ Y ⊆ u.erase j, (∑ l ∈ X, a l) + a i ≠ ∑ l ∈ Y, b' l := by
  intro X hX Y hY e
  have hx : i ∉ X := fun h => notMem_erase i s (hX h)
  have hy : j ∉ Y := fun h => notMem_erase j u (hY h)
  have ex : insert i X ⊆ s := insert_subset hi (hX.trans (erase_subset _ _))
  have ey : Y ⊆ u := hY.trans (erase_subset _ _)
  have eq : ∑ l ∈ insert i X, a l = ∑ l ∈ Y, b l := by
    rw [sum_insert hx, add_comm, e]
    exact sum_congr rfl fun l hl => (hbe l (hY hl)).symm
  rcases h.2.2.2.2.2 _ ex _ ey eq with ⟨hg,_⟩|⟨_,hg⟩
  · exact (insert_nonempty i X).ne_empty hg
  · exact hy (hg.symm ▸ hj)

theorem irr.drop (h : irr s a u b P) {i : ι} {j : κ} (hi : i ∈ s) (hj : j ∈ u)
    (hlt : a i < b j) :
    ∃ b' : κ → ℤ, irr (s.erase i) a u b' (P-a i) ∧
      b j = b' j + a i ∧ ∀ l ∈ u.erase j, b l = b' l := by
  let b' := fun l => b l - if l = j then a i else 0
  have eq (Y : Finset κ) :
      (∑ l ∈ Y, b' l) = (∑ l ∈ Y, b l) - if j ∈ Y then a i else 0 := by
    simp [b', sum_sub_distrib]
  refine ⟨b', ?_, by simp [b'], fun l hl => by simp [b', (mem_erase.mp hl).1]⟩
  have hsum := h.2.2.2.1
  refine ⟨sub_pos.mpr (hlt.trans_le (h.symm.total_le hj)), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun l hl => h.2.1 l (mem_of_mem_erase hl)
  · intro l hl
    by_cases hlj : l = j
    · subst l
      simpa [b'] using sub_pos.mpr hlt
    · simpa [b', hlj] using h.2.2.1 l hl
  · have e := sum_erase_add s a hi
    omega
  · rw [eq, ite_eq_left hj, h.2.2.2.2.1]
  · intro X hX Y hY e
    have hx : i ∉ X := fun h => notMem_erase i s (hX h)
    have hx' := hX.trans (erase_subset _ _)
    rw [eq] at e
    by_cases hy : j ∈ Y
    · rw [ite_eq_left hy] at e
      have he : ∑ l ∈ insert i X, a l = ∑ l ∈ Y, b l := by
        rw [sum_insert hx, e]; omega
      rcases h.2.2.2.2.2 _ (insert_subset hi hx') _ hY he with ⟨hg,_⟩|⟨hg,hyu⟩
      · exact ((insert_nonempty i X).ne_empty hg).elim
      · exact Or.inr ⟨by rw [← hg, erase_insert hx], hyu⟩
    · rw [ite_eq_right hy, sub_zero] at e
      rcases h.2.2.2.2.2 _ hx' _ hY e with hh|⟨_,hg⟩
      · exact Or.inl hh
      · exact (hy (hg.symm ▸ hj)).elim

end SR
end

open Finset
open scoped Classical
namespace SR
variable {ι κ : Type} {s : Finset ι} {a : ι → ℤ} {u : Finset κ} {b : κ → ℤ} {P : ℤ}

theorem irr.singleton (h : irr s a u b P) {i : ι} {j : κ}
    (hi : i ∈ s) (hj : j ∈ u) (heq : a i = b j) : s = {i} ∧ u = {j} := by
  have hh := h.2.2.2.2.2 {i} (singleton_subset_iff.mpr hi)
    {j} (singleton_subset_iff.mpr hj) (by simpa using heq)
  rcases hh with ⟨h0,_⟩ | ⟨hs,hu⟩
  · simp at h0
  · exact ⟨hs.symm,hu.symm⟩

theorem irr.top (h : irr s a u b P) {i : ι} (hi : i ∈ s)
    (hmax : ∀ l ∈ s, a l ≤ a i) : P ≤ (s.card : ℤ) * a i := by
  have hh : (∑ l ∈ s, a l) ≤ ∑ _l ∈ s, a i := by
    apply sum_le_sum
    intro l hl
    by_cases hli : l = i
    · subst l
      exact hmax i hi
    · exact hmax l hl
  rwa [h.2.2.2.1, sum_const, nsmul_eq_mul] at hh

private theorem cap_step (h : irr s a u b P) {i : ι} {j : κ}
    (hi : i ∈ s) (hj : j ∈ u) (hle : ∀ l ∈ s, a l ≤ a i)
    (hlt : a i < b j)
    (ih : ∀ b' : κ → ℤ, irr (s.erase i) a u b' (P-a i) →
      ((s.erase i).card : ℤ) * u.card ≤ P-a i) :
    (s.card : ℤ) * u.card ≤ P ∧
      (P = (s.card : ℤ) * u.card → ∀ l ∈ s, a l = (u.card : ℤ)) := by
  obtain ⟨b',h',_,_⟩ := h.drop hi hj hlt
  have hcap := ih b' h'
  have hpos : 0 < ((s.erase i).card : ℤ) := by
    exact_mod_cast card_pos.mpr h'.nonempty
  have hu : (∑ l ∈ s.erase i, a l) ≤ ∑ _l ∈ s.erase i, a i :=
    sum_le_sum fun l hl => hle l (mem_of_mem_erase hl)
  rw [h'.2.2.2.1, sum_const, nsmul_eq_mul] at hu
  have hle' : (u.card : ℤ) ≤ a i :=
    le_of_mul_le_mul_left (hcap.trans hu) hpos
  rw [erase_size hi] at hcap
  refine ⟨by linarith, ?_⟩
  intro he
  have hmax : ∀ l ∈ s, a l ≤ (u.card : ℤ) := fun l hl =>
    (hle l hl).trans (by linarith)
  apply (sum_eq_sum_iff_of_le hmax).mp
  rw [h.2.2.2.1, he, sum_const, nsmul_eq_mul]

private theorem capN (t : ℕ) :
    ∀ {ι κ : Type} {s : Finset ι} {a : ι → ℤ} {u : Finset κ} {b : κ → ℤ}
      {P : ℤ}, P.toNat ≤ t → irr s a u b P →
      (s.card : ℤ) * u.card ≤ P ∧
      (P = (s.card : ℤ) * u.card →
       (∀ i ∈ s, a i = (u.card : ℤ)) ∨ (∀ j ∈ u, b j = (s.card : ℤ))) := by
  induction t with
  | zero =>
    intro ι κ s a u b P ht h
    have hp := h.1
    omega
  | succ t ih =>
    intro ι κ s a u b P ht h
    obtain ⟨i,hi,hai⟩ := h.maxima
    obtain ⟨j,hj,hbj⟩ := h.symm.maxima
    rcases lt_trichotomy (a i) (b j) with hlt | he | hgt
    · have hp := h.2.1 i hi
      have ht' : (P - a i).toNat ≤ t := by omega
      have hs := cap_step h hi hj hai hlt (fun _ h' => (ih ht' h').1)
      exact ⟨hs.1, fun hP => Or.inl (hs.2 hP)⟩
    · obtain ⟨hs,hu⟩ := h.singleton hi hj he
      constructor
      · have hp := h.1
        simpa [hs, hu] using (show (1 : ℤ) ≤ P by omega)
      · intro hP
        have hsum := h.2.2.2.1
        rw [hP] at hsum
        left
        simpa [hs, hu] using hsum
    · have hp := h.2.2.1 j hj
      have ht' : (P - b j).toNat ≤ t := by omega
      have hu := cap_step h.symm hj hi hbj hgt (fun _ h' => (ih ht' h').1)
      rw [mul_comm (u.card : ℤ) (s.card : ℤ)] at hu
      exact ⟨hu.1, fun hP => Or.inr (hu.2 hP)⟩

theorem capacity (h : irr s a u b P) :
    (s.card : ℤ) * u.card ≤ P ∧
    (P = (s.card : ℤ) * u.card →
     (∀ i ∈ s, a i = (u.card : ℤ)) ∨ (∀ j ∈ u, b j = (s.card : ℤ))) :=
  capN P.toNat le_rfl h

end SR

open Finset
open scoped Classical
noncomputable section
namespace SR

variable {ι κ : Type} {s : Finset ι} {a : ι → ℤ}
  {u : Finset κ} {b b' : κ → ℤ} {P : ℤ}

private lemma zr_const_sum {f : ι → ℤ} {v : Finset ι} {z : ℤ}
    (h : ∀ t ∈ v, f t = z) : ∑ t ∈ v, f t = (v.card : ℤ)*z := by
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]

private def zr_sums (n : ℕ) (b : κ → ℤ) (v : Finset κ) : Finset (ZMod n) :=
  v.powerset.image (fun Y => ∑ j ∈ Y, (b j : ZMod n))

private lemma zr_card (n : ℕ) (b : κ → ℤ) (v : Finset κ)
    (hz : ∀ Y ⊆ v, (∑ k ∈ Y, (b k : ZMod n)) = 0 → Y = ∅) :
    v.card + 1 ≤ (zr_sums n b v).card := by
  induction v using Finset.induction_on with
  | empty => simp [zr_sums]
  | @insert j v hj ih =>
    have hv : v ⊆ insert j v := subset_insert _ _
    have hrec := ih (fun Y hY => hz Y (hY.trans hv))
    let z := ∑ k ∈ insert j v, (b k : ZMod n)
    have hnot : z ∉ zr_sums n b v := by
      intro h
      obtain ⟨Y,hY,hEq⟩ := mem_image.mp h
      have hYv := mem_powerset.mp hY
      have h0 : (∑ k ∈ (insert j v) \ Y, (b k : ZMod n)) = 0 := by
        rw [sum_sdiff_eq_sub (hYv.trans hv), hEq]
        exact sub_self _
      have he := hz _ sdiff_subset h0
      have hm : j ∈ (insert j v) \ Y :=
        mem_sdiff.mpr ⟨mem_insert_self _ _, fun hy => hj (hYv hy)⟩
      rw [he] at hm
      exact notMem_empty _ hm
    have hs : insert z (zr_sums n b v) ⊆ zr_sums n b (insert j v) := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_image.mpr ⟨insert j v, mem_powerset.mpr (Subset.rfl), rfl⟩
      obtain ⟨Y,hY,hEq⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨Y, mem_powerset.mpr ((mem_powerset.mp hY).trans hv), hEq⟩
    have hc := card_le_card hs
    rw [card_insert_of_notMem hnot] at hc
    rw [card_insert_of_notMem hj]
    exact (Nat.add_le_add_right hrec 1).trans hc

private lemma zr_div_subset (h : irr s a u b P)
    (ha : ∀ i ∈ s, a i = (u.card : ℤ))
    {Y : Finset κ} (hY : Y ⊆ u)
    (hd : (∑ j ∈ Y, (b j : ZMod u.card)) = 0) : Y = ∅ ∨ Y = u := by
  obtain ⟨hP,_,hb,hA,hB,hmin⟩ := h
  have hp : (s.card : ℤ)*u.card = P := (zr_const_sum ha).symm.trans hA
  have hu : 0 < (u.card : ℤ) := by
    by_contra! hh
    have : (u.card : ℤ) = 0 := by omega
    rw [this, mul_zero] at hp
    omega
  have hv : 0 ≤ ∑ j ∈ Y, b j := sum_nonneg fun j hj => (hb j (hY hj)).le
  have hw : (∑ j ∈ Y, b j) ≤ P := by
    rw [← hB]
    exact sum_le_sum_of_subset_of_nonneg hY (fun j hj _ => (hb j hj).le)
  rw [← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  obtain ⟨k,hk⟩ := hd
  have hk0 : 0 ≤ k := by
    by_contra! hh
    have := mul_neg_of_pos_of_neg hu hh
    omega
  have hks : k ≤ (s.card : ℤ) := by
    apply le_of_mul_le_mul_left _ hu
    rw [← hk, mul_comm (u.card : ℤ), hp]
    exact hw
  obtain ⟨X,hX,hc⟩ := exists_subset_card_eq (show k.toNat ≤ s.card by omega)
  have hxy : (∑ i ∈ X, a i) = ∑ j ∈ Y, b j := by
    rw [zr_const_sum (z := (u.card : ℤ)) (fun i hi => ha i (hX hi)), hc,
      Int.toNat_of_nonneg hk0, mul_comm, ← hk]
  exact (hmin X hX Y hY hxy).imp And.right And.right

theorem constant_mod (h : irr s a u b P) (ha : ∀ i ∈ s, a i = (u.card : ℤ)) :
    (∀ j ∈ u, IsCoprime (u.card : ℤ) (b j)) ∧
    ∀ j ∈ u, ∀ k ∈ u, (u.card : ℤ) ∣ b j - b k := by
  have hp := h.1
  have hs := h.2.2.2.1
  rw [zr_const_sum ha] at hs
  have hn : u.card ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, mul_zero] at hs
    omega
  let _ : NeZero u.card := ⟨hn⟩
  have cardR : ∀ v : Finset κ, v ⊆ u → v ≠ u →
      v.card+1 ≤ (zr_sums u.card b v).card := by
    intro v hv hne
    apply zr_card
    intro Y hY hd
    rcases zr_div_subset h ha (hY.trans hv) hd with h0|h0
    · exact h0
    · subst Y
      exact False.elim (hne (Subset.antisymm hv hY))
  have same : ∀ j ∈ u, ∀ k ∈ u, (b j : ZMod u.card) = (b k : ZMod u.card) := by
    intro j hj k hk
    by_cases hkj : k = j
    · rw [hkj]
    let v := (u.erase j).erase k
    have hv : v ⊆ u := (erase_subset _ _).trans (erase_subset _ _)
    have hjv : j ∉ v := fun hh => notMem_erase j u (mem_of_mem_erase hh)
    have hkv : k ∉ v := notMem_erase _ _
    have hc := cardR v hv (fun he => hjv (he.symm ▸ hj))
    have miss : ∀ t ∈ u, ∀ z ∈ u, z ≠ t → t ∉ v → z ∉ v →
        -(b t : ZMod u.card) ∉ zr_sums u.card b v := by
      intro t ht z hz hzt htv hzv hh
      obtain ⟨Y,hY,hEq⟩ := mem_image.mp hh
      have hYv := mem_powerset.mp hY
      have h0 : (∑ l ∈ insert t Y, (b l : ZMod u.card)) = 0 := by
        rw [sum_insert (fun hh => htv (hYv hh)), hEq, add_neg_cancel]
      rcases zr_div_subset h ha (insert_subset ht (hYv.trans hv)) h0 with he | he
      · exact (insert_ne_empty t Y) he
      · have hzY : z ∈ insert t Y := he.symm ▸ hz
        exact hzv (hYv ((mem_insert.mp hzY).resolve_left hzt))
    have hjm := miss j hj k hk hkj hjv hkv
    have hkm := miss k hk j hj (Ne.symm hkj) hkv hjv
    by_contra hne
    have hne' : -(b k : ZMod u.card) ∉ insert (-(b j : ZMod u.card)) (zr_sums u.card b v) :=
      fun hh => (mem_insert.mp hh).elim (fun he => hne (neg_injective he).symm) hkm
    have hh := card_le_card (subset_univ
      (insert (-(b k : ZMod u.card)) (insert (-(b j : ZMod u.card)) (zr_sums u.card b v))))
    rw [card_insert_of_notMem hne', card_insert_of_notMem hjm, card_univ, ZMod.card] at hh
    have hvcard : v.card = u.card - 1 - 1 := by
      rw [show v = (u.erase j).erase k from rfl, card_erase_of_mem (mem_erase.mpr ⟨hkj,hk⟩),
        card_erase_of_mem hj]
    omega
  refine ⟨?_, fun j hj k hk =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub (b k) (b j) u.card).mp (same k hk j hj)⟩
  intro j hj
  have hc := cardR (u.erase j) (erase_subset _ _) (fun he => notMem_erase j u (he.symm ▸ hj))
  rw [card_erase_of_mem hj] at hc
  have hall : zr_sums u.card b (u.erase j) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, ZMod.card]
    omega
  have h1 : (1 : ZMod u.card) ∈ zr_sums u.card b (u.erase j) := hall.symm ▸ mem_univ _
  obtain ⟨Y,hY,hEq⟩ := mem_image.mp h1
  have hy : (((Y.card : ℤ) * b j : ℤ) : ZMod u.card) = ((1 : ℤ) : ZMod u.card) := by
    rw [sum_congr (g := fun _ => (b j : ZMod u.card)) rfl (fun k hk =>
      same k (mem_of_mem_erase (mem_powerset.mp hY hk)) j hj), sum_const, nsmul_eq_mul] at hEq
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one] using hEq
  obtain ⟨c,hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hy
  exact ⟨c, (Y.card : ℤ), by linear_combination -hc⟩

end SR
end

open Finset
open scoped Classical
noncomputable section
namespace SR

variable {ι : Type} {s : Finset ι} {f g : ι → ℤ}
  {p r A B a b c w : ℤ}

theorem signed_split (hn : ∀ i ∈ s, f i ≠ 0) :
    Disjoint (s.filter fun i => 0 < f i) (s.filter fun i => f i < 0) ∧
    (s.filter fun i => 0 < f i) ∪ (s.filter fun i => f i < 0) = s := by
  constructor
  · exact disjoint_left.mpr (fun i hi hj =>
      (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le)
  · ext i
    simp only [mem_union,mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hi
      have := hn i hi
      rcases lt_or_gt_of_ne this with h|h
      · exact Or.inr ⟨hi,h⟩
      · exact Or.inl ⟨hi,h⟩

theorem signed_irr (hs : s.Nonempty) (hzero : (∑ i ∈ s, f i) = 0)
    (hmin : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, f i) = 0 → t = s)
    (hn : ∀ i ∈ s, f i ≠ 0) :
    irr (s.filter fun i => 0 < f i) f (s.filter fun i => f i < 0) (fun i => -f i)
      (∑ i ∈ s.filter (fun i => 0 < f i), f i) := by
  let L := s.filter fun i => 0 < f i
  let H := s.filter fun i => f i < 0
  obtain ⟨hd,hu⟩ := signed_split hn
  have hl : L ⊆ s := filter_subset _ _
  have hh : H ⊆ s := filter_subset _ _
  have hpos : ∀ i ∈ L, 0 < f i := fun i hi => (mem_filter.mp hi).2
  have hneg : ∀ i ∈ H, f i < 0 := fun i hi => (mem_filter.mp hi).2
  have hne : L.Nonempty := by
    by_contra! hem
    have hlt : ∀ i ∈ s, f i < 0 := by
      intro i hi
      have hp : ¬ 0 < f i := fun hp => notMem_empty i
        (hem ▸ (mem_filter.mpr ⟨hi,hp⟩ : i ∈ L))
      have := hn i hi
      omega
    have hsum : (∑ i ∈ s, f i) < 0 := sum_neg hlt hs
    omega
  have hsum : (∑ i ∈ L, f i) + (∑ i ∈ H, f i) = 0 :=
    calc
      _ = ∑ i ∈ L ∪ H, f i := (sum_union hd).symm
      _ = 0 := by rw [show L ∪ H = s from hu,hzero]
  refine ⟨sum_pos hpos hne,hpos,fun i hi => neg_pos.mpr (hneg i hi),rfl,?_,?_⟩
  · rw [sum_neg_distrib]
    change -(∑ i ∈ H, f i) = ∑ i ∈ L, f i
    omega
  · intro X hX Y hY he
    change X ⊆ L at hX
    change Y ⊆ H at hY
    have hdis : Disjoint X Y := hd.mono hX hY
    have hsub : X ∪ Y ⊆ s := union_subset (hX.trans hl) (hY.trans hh)
    rw [sum_neg_distrib] at he
    have ht : (∑ i ∈ X ∪ Y, f i) = 0 := by rw [sum_union hdis]; omega
    rcases (X ∪ Y).eq_empty_or_nonempty with h0|hne'
    · exact Or.inl (union_eq_empty.mp h0)
    have hfull := hmin _ hsub hne' ht
    refine Or.inr ⟨Subset.antisymm hX ?_,Subset.antisymm hY ?_⟩
    · intro i hi
      have hu' : i ∈ X ∪ Y := hfull.symm ▸ hl hi
      exact (mem_union.mp hu').resolve_right fun hy =>
        (hpos i hi).not_ge (hneg _ (hY hy)).le
    · intro i hi
      have hu' : i ∈ X ∪ Y := hfull.symm ▸ hh hi
      exact (mem_union.mp hu').resolve_left fun hx =>
        (hneg i hi).not_ge (hpos _ (hX hx)).le

end SR
end

open Finset
open scoped Classical

namespace SR

def fill2 {d : ℕ} [NeZero d] (h k z : ℤ) : Prop :=
    ∀ (ι : Type) (s : Finset ι) (p : ι → ℤ × ℤ × ZMod d) (g : ι → ℤ),
      (∀ i ∈ s, let v := p i;
                ((max v.1 0 + (max v.2.1 0 + 0) + max (g i) 0 ≤ h ∧
                  max (-v.1) 0 + (max (-v.2.1) 0 + 0) + max (-(g i)) 0 ≤ h) ∧ |v.1| ≤ k ∧ k ∣ v.1)) → (∑ i ∈ s, p i) = 0 →
      ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i)+z →
      ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z

end SR

open Finset
open scoped Classical
noncomputable section
namespace SR
variable {ι : Type} {d : ℕ} [NeZero d] {s : Finset ι}
  {p : ι → (ℤ × ℤ) × ZMod d} {g : ι → ℤ} {w z : ℤ}

private theorem stf_min {M : Type} [AddCommMonoid M] (f : ι → M)
    (hs : s.Nonempty) (h0 : (∑ i ∈ s, f i) = 0) :
    ∃ T ⊆ s, T.Nonempty ∧ (∑ i ∈ T, f i) = 0 ∧
      ∀ U ⊆ T, (∑ i ∈ U, f i) = 0 → U = ∅ ∨ U = T := by
  let F := s.powerset.filter (fun T => T.Nonempty ∧ (∑ i ∈ T, f i) = 0)
  have hF : s ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),hs,h0⟩
  obtain ⟨T,hT,hmin⟩ := F.exists_min_image Finset.card ⟨s,hF⟩
  obtain ⟨hTs,hne,hT0⟩ := mem_filter.mp hT
  have ht := mem_powerset.mp hTs
  refine ⟨T,ht,hne,hT0,?_⟩
  intro U hU he
  by_cases hu : U = ∅
  · exact Or.inl hu
  have hf : U ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (hU.trans ht),nonempty_iff_ne_empty.mpr hu,he⟩
  exact Or.inr (eq_of_subset_of_card_le hU (hmin U hf))

private theorem stf_delete {T : Finset ι} (ht : T ⊆ s) (hne : T.Nonempty) :
    (s \ T).card < s.card := by
  obtain ⟨i,hi⟩ := hne
  exact card_lt_card ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (ht hi))).2 hi⟩

private theorem stf_components (s : Finset ι) (p : ι → (ℤ × ℤ) × ZMod d) :
    (∑ i ∈ s, p i) = ((∑ i ∈ s, (p i).1),(∑ i ∈ s, (p i).2)) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; rfl
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi, ih] <;> rfl

private theorem stf_proj {T : Finset ι} (h : (∑ i ∈ T, p i) = 0) :
    (∑ i ∈ T, (p i).1) = 0 := by
  rw [stf_components] at h
  exact congrArg Prod.fst h

private def stf_res (p : ι → (ℤ × ℤ) × ZMod d) (T : Finset ι) : Finset (ZMod d) :=
  (T.powerset.filter (fun U => (∑ i ∈ U, (p i).1) = 0)).image
    (fun U => ∑ i ∈ U, (p i).2)

private def stf_parts (s : Finset ι) (p : ι → (ℤ × ℤ) × ZMod d) (g : ι → ℤ) (w : ℤ) : Prop :=
  ∀ T ⊆ s, T.Nonempty → (∑ i ∈ T, (p i).1) = 0 →
    ∃ X ⊆ T, X.Nonempty ∧ (∑ i ∈ X, (p i).1) = 0 ∧ (∑ i ∈ X, g i) ≤ w

private theorem stf_growth {T X : Finset ι} (hx : X ⊆ T) (hn : X.Nonempty)
    (h0 : (∑ i ∈ T, (p i).1) = 0)
    (hf : ∀ U ⊆ T, (∑ i ∈ U, p i) = 0 → U = ∅) :
    (stf_res p (T \ X)).card + 1 ≤ (stf_res p T).card := by
  let r := ∑ i ∈ T, (p i).2
  have hv : T \ X ⊆ T := sdiff_subset
  have hr : r ∉ stf_res p (T \ X) := by
    intro hh
    obtain ⟨U,hU,he⟩ := mem_image.mp hh
    obtain ⟨hu,hu0⟩ := mem_filter.mp hU
    have ht := (mem_powerset.mp hu).trans hv
    have hz : (∑ i ∈ T \ U, p i) = 0 := by
      rw [sum_sdiff_eq_sub ht,stf_components T,stf_components U,h0,hu0,he]
      exact sub_self _
    have hem := hf _ sdiff_subset hz
    obtain ⟨i,hi⟩ := hn
    have hi' : i ∈ T \ U :=
      mem_sdiff.mpr ⟨hx hi,fun h => (mem_sdiff.mp (mem_powerset.mp hu h)).2 hi⟩
    rw [hem] at hi'
    exact notMem_empty _ hi'
  have hs : insert r (stf_res p (T \ X)) ⊆ stf_res p T := by
    intro v hv'
    rcases mem_insert.mp hv' with rfl | hv'
    · exact mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),h0⟩,rfl⟩
    obtain ⟨U,hU,he⟩ := mem_image.mp hv'
    obtain ⟨hu,hu0⟩ := mem_filter.mp hU
    exact mem_image.mpr ⟨U,mem_filter.mpr
      ⟨mem_powerset.mpr ((mem_powerset.mp hu).trans hv),hu0⟩,he⟩
  have hc := card_le_card hs
  rwa [card_insert_of_notMem hr] at hc

private theorem stf_free (hw : 0 ≤ w) (parts : stf_parts s p g w)
    (N : ℕ) (T : Finset ι) (ht : T ⊆ s) (hc : T.card ≤ N)
    (h0 : (∑ i ∈ T, (p i).1) = 0)
    (hf : ∀ U ⊆ T, (∑ i ∈ U, p i) = 0 → U = ∅) :
    (∑ i ∈ T, g i) + w ≤ ((stf_res p T).card : ℤ)*w := by
  have hbase : w ≤ ((stf_res p ∅).card : ℤ)*w := by
    have hz : (0 : ZMod d) ∈ stf_res p ∅ := by
      exact mem_image.mpr ⟨∅, mem_filter.mpr
        ⟨mem_powerset.mpr Subset.rfl, sum_empty⟩, sum_empty⟩
    have hp := card_pos.mpr (show (stf_res p ∅).Nonempty from ⟨0,hz⟩)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1:ℤ) ≤ (stf_res p ∅).card by omega) hw
  induction N generalizing T with
  | zero =>
    have he : T = ∅ := card_eq_zero.mp (by omega)
    simpa only [he,sum_empty,zero_add] using hbase
  | succ N ih =>
    by_cases he : T = ∅
    · simpa only [he,sum_empty,zero_add] using hbase
    obtain ⟨X,hx,hn,hx0,hxg⟩ := parts T ht (nonempty_iff_ne_empty.mpr he) h0
    have hv : T \ X ⊆ T := sdiff_subset
    have hlt := stf_delete hx hn
    have hz : (∑ i ∈ T \ X, (p i).1) = 0 := by
      rw [sum_sdiff_eq_sub hx,h0,hx0,sub_self]
    have hrec := ih (T \ X) (hv.trans ht) (by omega) hz (fun U hU => hf U (hU.trans hv))
    have hcard := stf_growth hx hn h0 hf
    have hmul := mul_le_mul_of_nonneg_right
      (show ((stf_res p (T \ X)).card:ℤ)+1 ≤ (stf_res p T).card by omega) hw
    rw [sum_sdiff_eq_sub hx] at hrec
    linarith

private theorem stf_product_atom (hw : 0 ≤ w) (parts : stf_parts s p g w)
    {T : Finset ι} (ht : T ⊆ s) (hn : T.Nonempty) (h0 : (∑ i ∈ T, p i) = 0)
    (hmin : ∀ U ⊆ T, (∑ i ∈ U, p i) = 0 → U = ∅ ∨ U = T) :
    (∑ i ∈ T, g i) ≤ (d:ℤ)*w := by
  have ht0 := stf_proj h0
  obtain ⟨X,hx,hne,hx0,hxg⟩ := parts T ht hn ht0
  have hv : T \ X ⊆ T := sdiff_subset
  have hlt := stf_delete hx hne
  have hz : (∑ i ∈ T \ X, (p i).1) = 0 := by
    rw [sum_sdiff_eq_sub hx,ht0,hx0,sub_self]
  have hf : ∀ U ⊆ T \ X, (∑ i ∈ U, p i) = 0 → U = ∅ := by
    intro U hU hu
    refine (hmin U (hU.trans hv) hu).resolve_right ?_
    intro he
    have hh := card_le_card hU
    rw [he] at hh
    exact hlt.not_ge hh
  have hrec := stf_free hw parts _ (T \ X) (hv.trans ht) le_rfl hz hf
  have hc := card_le_card (subset_univ (stf_res p (T \ X)))
  rw [card_univ,ZMod.card] at hc
  have hmul := mul_le_mul_of_nonneg_right
    (show ((stf_res p (T \ X)).card:ℤ) ≤ d by omega) hw
  rw [sum_sdiff_eq_sub hx] at hrec
  omega

private theorem stf_fill (hz : 0 ≤ z) (hw : 0 ≤ w) (hd : (d:ℤ)*w ≤ z+1)
    (parts : stf_parts s p g w)
    (N : ℕ) (T : Finset ι) (ht : T ⊆ s) (hc : T.card ≤ N)
    (h0 : (∑ i ∈ T, p i) = 0) (x : ℤ) (hx : 0 ≤ x) (hxg : x ≤ (∑ i ∈ T, g i)+z) :
    ∃ t ⊆ T, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z := by
  induction N generalizing T x with
  | zero =>
    have he : T = ∅ := card_eq_zero.mp (by omega)
    exact ⟨T,Subset.rfl,h0,by rw [he,sum_empty]; exact hx,hxg⟩
  | succ N ih =>
    by_cases hsmall : x ≤ z
    · exact ⟨∅,empty_subset _,by simp,by rwa [sum_empty],by rwa [sum_empty,zero_add]⟩
    have hn : T.Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro he
      rw [he,sum_empty] at hxg
      omega
    obtain ⟨X,hX,hne,hX0,hmin⟩ := stf_min p hn h0
    have hle := (stf_product_atom hw parts (hX.trans ht) hne hX0 hmin).trans hd
    have hlt := stf_delete hX hne
    have hv : T \ X ⊆ T := sdiff_subset
    obtain ⟨U,hU,hu0,hu1,hu2⟩ := ih (T \ X) (hv.trans ht) (by omega)
      (by rw [sum_sdiff_eq_sub hX,h0,hX0,sub_self]) (x-∑ i ∈ X, g i)
      (by omega) (by rw [sum_sdiff_eq_sub hX]; omega)
    have hdis : Disjoint X U := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hU hj)).2 hi
    refine ⟨X ∪ U,union_subset hX (hU.trans hv),?_,?_,?_⟩
    · rw [sum_union hdis,hX0,hu0,zero_add]
    · rw [sum_union hdis]; omega
    · rw [sum_union hdis]; omega

private def stf_assoc (v : ℤ × ℤ × ZMod d) : (ℤ × ℤ) × ZMod d := ((v.1,v.2.1),v.2.2)

private theorem stf_sum (p : ι → ℤ × ℤ × ZMod d) (s : Finset ι) :
    (∑ i ∈ s, stf_assoc (p i)) = stf_assoc (∑ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; rfl
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, ih]
    rfl

theorem stride_fill (d : ℕ) [NeZero d] (h k z W : ℤ)
    (hz : 0 ≤ z) (hw : 0 ≤ W) (hd : (d:ℤ)*W ≤ z+1)
    (atom : ∀ (ι : Type) (s : Finset ι) (p : ι → ℤ × ℤ) (g : ι → ℤ),
      (∀ i ∈ s, let v := p i;
        (max v.1 0 + (max v.2 0 + 0) + max (g i) 0 ≤ h ∧
        max (-v.1) 0 + (max (-v.2) 0 + 0) + max (-(g i)) 0 ≤ h) ∧ |v.1| ≤ k ∧ k ∣ v.1) →
      (∑ i ∈ s, p i) = 0 → s.Nonempty →
      (∀ t ⊆ s, (∑ i ∈ t, p i) = 0 → t = ∅ ∨ t = s) →
      (∑ i ∈ s, g i) ≤ W) :
    fill2 (d := d) h k z := by
  intro ι s p g hcap hzero x hx hxg
  let v := fun i => stf_assoc (p i)
  have parts : stf_parts s v g W := by
    intro T ht hn ht0
    obtain ⟨X,hx',hne,h0,hmin⟩ := stf_min (fun i => (v i).1) hn ht0
    exact ⟨X,hx',hne,h0,atom ι X (fun i => (v i).1) g
      (fun i hi => hcap i (ht (hx' hi))) h0 hne hmin⟩
  have hzv : (∑ i ∈ s, v i) = 0 := by
    dsimp only [v]
    rw [stf_sum,hzero]
    rfl
  obtain ⟨T,hT,hT0,h1,h2⟩ := stf_fill hz hw hd parts s.card s Subset.rfl le_rfl hzv x hx hxg
  refine ⟨T,hT,?_,h1,h2⟩
  dsimp only [v] at hT0
  rw [stf_sum] at hT0
  exact congrArg (fun v : (ℤ × ℤ) × ZMod d => (v.1.1,v.1.2,v.2)) hT0

end SR
end

open Finset
open scoped Classical

namespace SR

private def stTri (a b c : ℤ) : ℕ ⊕ ℕ ⊕ ℕ → ℤ :=
  Sum.elim (fun _ => a) (Sum.elim (fun _ => b) (fun _ => c))

private theorem stSplit {ι κ : Type} (s : Finset (ι ⊕ κ)) (f : ι ⊕ κ → ℤ) :
    (∑ i ∈ s, f i) =
    (∑ i ∈ s.toLeft, f (Sum.inl i)) + (∑ j ∈ s.toRight, f (Sum.inr j)) := by
  rw [← toLeft_disjSum_toRight (u := s), sum_disjSum, toLeft_disjSum, toRight_disjSum]

private theorem stTriSum (a b c : ℤ) (s : Finset (ℕ ⊕ ℕ ⊕ ℕ)) :
    (∑ i ∈ s, stTri a b c i) =
    (s.toLeft.card : ℤ)*a + (s.toRight.toLeft.card*b + s.toRight.toRight.card*c) := by
  rw [stSplit, stSplit s.toRight]
  change (∑ _i ∈ s.toLeft, a) + ((∑ _i ∈ s.toRight.toLeft, b) +
    (∑ _i ∈ s.toRight.toRight, c)) = _
  simp only [sum_const, nsmul_eq_mul]

private theorem stVectors {ι : Type} (d : ℕ) (s : Finset ι) (x y u : ι → ℤ) :
    (∑ i ∈ s, (x i, y i, (u i : ZMod d))) =
    ((∑ i ∈ s, x i), (∑ i ∈ s, y i), ((∑ i ∈ s, u i : ℤ) : ZMod d)) := by
  induction s using Finset.induction_on with
  | empty => simp <;> rfl
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi, sum_insert hi, ih, Int.cast_add] <;> rfl

private theorem stDiv (d : ℕ) {k a δ L M u v R S h A B C : ℤ}
    (hk : 0 < k) (hcop : u*L + v*M = 1)
    (hx : A*k + (B*(-k) + C*(-(δ*k))) = 0)
    (hy : A*a + (B*(M-a) + C*(-(L+δ*a))) = 0)
    (ht : (d : ℤ) ∣ A*0 + (B*u + C*v)) :
    (d : ℤ)*((L+δ*M)*R + (L*S + M*h)) ∣ A*R + (B*S + C*h) := by
  have hA : A = B + δ*C := by
    apply mul_right_cancel₀ hk.ne'
    linear_combination hx
  have he : B*M-C*L = 0 := by linear_combination hy - a*hA
  obtain ⟨j,hj⟩ := ht
  have hB : B = L*(d*j) := by linear_combination L*hj - B*hcop + v*he
  have hC : C = M*(d*j) := by linear_combination M*hj - C*hcop - u*he
  refine ⟨j,?_⟩
  rw [hA, hB, hC]
  ring

private def stBox (h x y g : ℤ) : Prop :=
  max x 0 + (max y 0 + 0) + max g 0 ≤ h ∧
  max (-x) 0 + (max (-y) 0 + 0) + max (-g) 0 ≤ h

private theorem stBound {d : ℕ} [NeZero d] {h k z : ℤ}
    (hk : 0 < k) (hz : 0 ≤ z) (hf : fill2 (d := d) h k z)
    (a δ L M R S : ℤ) (hδ : δ = 0 ∨ δ = 1)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hc : IsCoprime L M)
    (h1 : stBox h k a R) (h2 : stBox h (-k) (M-a) S)
    (h3 : stBox h (-(δ*k)) (-(L+δ*a)) h) :
    (d : ℤ)*((L+δ*M)*R + (L*S + M*h)) ≤ z+1 := by
  obtain ⟨u,v,huv⟩ := hc
  let s := (range ((d : ℤ)*(L+δ*M)).toNat).disjSum
    ((range ((d : ℤ)*L).toNat).disjSum (range ((d : ℤ)*M).toNat))
  let p := fun i => (stTri k (-k) (-(δ*k)) i, stTri a (M-a) (-(L+δ*a)) i,
    (stTri 0 u v i : ZMod d))
  have hd : 0 ≤ (d : ℤ) := by omega
  have ha : (s.toLeft.card : ℤ) = d*(L+δ*M) := by
    have hnn := add_nonneg hL (mul_nonneg (show 0 ≤ δ by omega) hM)
    simp [s, Int.toNat_of_nonneg (mul_nonneg hd hnn)]
  have hb : (s.toRight.toLeft.card : ℤ) = d*L := by
    simp [s, Int.toNat_of_nonneg (mul_nonneg hd hL)]
  have hcc : (s.toRight.toRight.card : ℤ) = d*M := by
    simp [s, Int.toNat_of_nonneg (mul_nonneg hd hM)]
  have hs : (∑ i ∈ s, p i) = 0 := by
    dsimp only [p]
    rw [stVectors, stTriSum, stTriSum, stTriSum, ha, hb, hcc]
    apply Prod.ext
    · change (d : ℤ)*(L+δ*M)*k + (d*L*(-k) + d*M*(-(δ*k))) = 0
      ring
    · apply Prod.ext
      · change (d : ℤ)*(L+δ*M)*a + (d*L*(M-a) + d*M*(-(L+δ*a))) = 0
        ring
      · change (((d : ℤ)*(L+δ*M)*0 + (d*L*u + d*M*v) : ℤ) : ZMod d) = 0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr ⟨L*u+M*v, by ring⟩
  have hfill := hf _ s p (stTri R S h) (by
    rintro (i|i|i) _
    · exact ⟨h1, (abs_of_pos hk).le, dvd_refl k⟩
    · refine ⟨h2, ?_, ?_⟩
      · change |-k| ≤ k
        rw [abs_neg, abs_of_pos hk]
      · change k ∣ -k
        exact dvd_neg.mpr (dvd_refl _)
    · refine ⟨h3, ?_, ?_⟩
      · change |-(δ*k)| ≤ k
        rcases hδ with rfl|rfl <;> simp [abs_of_pos hk, hk.le]
      · change k ∣ -(δ*k)
        exact dvd_neg.mpr (dvd_mul_left k δ)) hs
  have hm : (∑ i ∈ s, stTri R S h i) = (d : ℤ)*((L+δ*M)*R + (L*S + M*h)) := by
    rw [stTriSum, ha, hb, hcc]
    ring
  by_contra hgt
  obtain ⟨t,_,ht,hl,hu⟩ := hfill (z+1) (by omega) (by omega)
  have htpos : 0 < ∑ i ∈ t, stTri R S h i := by omega
  have hdiv : (d : ℤ)*((L+δ*M)*R + (L*S + M*h)) ∣ ∑ i ∈ t, stTri R S h i := by
    dsimp only [p] at ht
    rw [stVectors, stTriSum, stTriSum, stTriSum] at ht
    rw [stTriSum]
    apply stDiv d (a := a) hk huv
    · exact congrArg Prod.fst ht
    · exact congrArg (fun v : ℤ × ℤ × ZMod d => v.2.1) ht
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
      exact congrArg (fun v : ℤ × ℤ × ZMod d => v.2.2) ht
  have hle := Int.le_of_dvd htpos hdiv
  omega

theorem strideNec (d : ℕ) [NeZero d] (h k z : ℤ)
    (hk : 0 < k) (hh : k ≤ h) (hz : 0 ≤ z) (hf : fill2 (d := d) h k z) :
    let q := h-k
    let w := h*h+h*q+q*q
    (IsCoprime h k → (d : ℤ)*w ≤ z+1) ∧
    (k = h → (d : ℤ)*(h*h) ≤ z+1) ∧
    (k < h → ¬ IsCoprime h k →
      (IsCoprime h (q-1) ∨ IsCoprime (h+1) (q-1)) → (d : ℤ)*(w-q) ≤ z+1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u,v,huv⟩
    have hc : IsCoprime (h-k) h := ⟨-v, u+v, by linear_combination huv⟩
    have H := stBound hk hz hf 0 1 (h-k) h (h-k) 0 (Or.inr rfl) (by omega) (by omega)
      hc (by unfold stBox; omega) (by unfold stBox; omega) (by unfold stBox; omega)
    linear_combination H
  · intro he
    have hc : IsCoprime h (h-1) := ⟨1, -1, by ring⟩
    have H := stBound hk hz hf 0 0 h (h-1) 0 1 (Or.inl rfl) (by omega) (by omega)
      hc (by unfold stBox; omega) (by unfold stBox; omega) (by unfold stBox; omega)
    linear_combination H
  · rintro hlt _ (hc|hc)
    · have H := stBound hk hz hf 0 1 (h-k-1) h (h-k) 0 (Or.inr rfl) (by omega) (by omega)
        hc.symm (by unfold stBox; omega) (by unfold stBox; omega) (by unfold stBox; omega)
      linear_combination H
    · have H := stBound hk hz hf 1 1 (h-k-1) (h+1) (h-k-1) 0 (Or.inr rfl)
        (by omega) (by omega) hc.symm
        (by unfold stBox; omega) (by unfold stBox; omega) (by unfold stBox; omega)
      linear_combination H

end SR

open Finset
open scoped Classical
noncomputable section
namespace SR
variable {ι : Type}

private theorem st_match (v : ι → ℤ) (N : ℕ) (U V : Finset ι)
    (hc : U.card = V.card) (hn : U.card ≤ N) :
    ∃ F : ι → ι, (∀ i ∈ U, F i ∈ V) ∧ Set.InjOn F (U : Set ι) ∧
      ∀ i ∈ U, ∀ j ∈ U, v i < v j → v (F j) ≤ v (F i) := by
  induction N generalizing U V with
  | zero =>
    have he : U = ∅ := card_eq_zero.mp (by omega)
    exact ⟨id,by simp [he],by intro i _ j _ hh; exact hh,by simp [he]⟩
  | succ N ih =>
    by_cases he : U = ∅
    · exact ⟨id,by simp [he],by intro i _ j _ hh; exact hh,by simp [he]⟩
    have hu := nonempty_iff_ne_empty.mpr he
    have hv : V.Nonempty := card_pos.mp (hc ▸ card_pos.mpr hu)
    obtain ⟨i,hi,hmin⟩ := U.exists_min_image v hu
    obtain ⟨j,hj,hmax⟩ := V.exists_max_image v hv
    obtain ⟨F,hF,hinj,hord⟩ := ih (U.erase i) (V.erase j)
      (by rw [card_erase_of_mem hi,card_erase_of_mem hj,hc])
      (by rw [card_erase_of_mem hi]; omega)
    let G := fun l => if l = i then j else F l
    have hgi : G i = j := by simp [G]
    have aux (l : ι) (hl : l ∈ U) (hne : l ≠ i) :
        G l = F l ∧ G l ≠ j ∧ G l ∈ V := by
      have hh := mem_erase.mp (hF l (mem_erase.mpr ⟨hne,hl⟩))
      simp only [G,ite_eq_right hne]
      exact ⟨True.intro,hh⟩
    have hG (l : ι) (hl : l ∈ U) : G l ∈ V := by
      by_cases hh : l = i
      · rwa [hh,hgi]
      · exact (aux l hl hh).2.2
    refine ⟨G,hG,?_,?_⟩
    · intro l hl t ht hit
      by_cases hli : l = i
      · subst l
        by_cases hti : t = i
        · exact hti.symm
        · exact False.elim ((aux t ht hti).2.1 (hit.symm.trans hgi))
      by_cases hti : t = i
      · subst t
        exact False.elim ((aux l hl hli).2.1 (hit.trans hgi))
      rw [(aux l hl hli).1, (aux t ht hti).1] at hit
      exact hinj (mem_erase.mpr ⟨hli,hl⟩) (mem_erase.mpr ⟨hti,ht⟩) hit
    · intro l hl t ht hlt
      by_cases hli : l = i
      · rw [hli,hgi]
        exact hmax _ (hG t ht)
      have hti : t ≠ i := fun hh => hlt.not_ge (hh.symm ▸ hmin l hl)
      rw [(aux l hl hli).1,(aux t ht hti).1]
      exact hord _ (mem_erase.mpr ⟨hli,hl⟩) _ (mem_erase.mpr ⟨hti,ht⟩) hlt

private theorem st_trit {x k : ℤ} (hb : |x| ≤ k) (hd : k ∣ x) :
    x = k ∨ x = -k ∨ x = 0 := by
  obtain ⟨h1,h2⟩ := abs_le.mp hb
  rcases lt_trichotomy x 0 with hn | he | hp
  · have hle := Int.le_of_dvd (neg_pos.mpr hn) (dvd_neg.mpr hd)
    omega
  · exact Or.inr (Or.inr he)
  · exact Or.inl (h2.antisymm (Int.le_of_dvd hp hd))

private theorem st_equal {s : Finset ι} {f : ι → ℤ} {k : ℤ}
    (hk : 0 < k) (hf : (∑ i ∈ s, f i) = 0)
    (ht : ∀ i ∈ s, f i = k ∨ f i = -k ∨ f i = 0) :
    (s.filter fun i => f i = k).card = (s.filter fun i => f i = -k).card := by
  have he : (∑ i ∈ s, f i) =
      ∑ i ∈ s, ((if f i = k then k else 0) - (if f i = -k then k else 0)) := by
    apply sum_congr rfl
    intro i hi
    have hh := ht i hi
    split_ifs <;> omega
  rw [hf, sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at he
  have hh := mul_right_cancel₀ hk.ne' (sub_eq_zero.mp he.symm)
  omega

theorem stride_pair {ι : Type} {s : Finset ι} {f v g : ι → ℤ} {h k : ℤ}
    (hk : 0 < k) (hkh : k ≤ h) (hs : s.Nonempty)
    (hf : (∑ i ∈ s, f i) = 0) (hv : (∑ i ∈ s, v i) = 0)
    (hmin : ∀ T ⊆ s, (∑ i ∈ T, f i) = 0 → (∑ i ∈ T, v i) = 0 → T = ∅ ∨ T = s)
    (hcap : ∀ i ∈ s, ((max (f i) 0 + (max (v i) 0 + 0) + max (g i) 0 ≤ h ∧
      max (-(f i)) 0 + (max (-(v i)) 0 + 0) + max (-(g i)) 0 ≤ h) ∧
      |f i| ≤ k ∧ k ∣ f i)) :
    ∃ (C : Finset ι) (z G x y : ι → ℤ) (pair : ι → Prop),
      C.Nonempty ∧ (∑ i ∈ C, z i) = 0 ∧ (∑ i ∈ C, G i) = (∑ i ∈ s, g i) ∧
      (∀ T ⊆ C, (∑ i ∈ T, z i) = 0 → T = ∅ ∨ T = C) ∧
      (∀ i ∈ C, pair i → -h ≤ x i ∧ x i ≤ h-k ∧ -(h-k) ≤ y i ∧ y i ≤ h ∧
        z i = x i + y i ∧ G i ≤ h+(h-k)-max (x i) 0-max (y i) 0) ∧
      (∀ i ∈ C, ¬ pair i → -h ≤ z i ∧ z i ≤ h ∧ G i ≤ h-max (z i) 0) ∧
      (∀ i ∈ C, ∀ j ∈ C, pair i → pair j → x i < x j → y j ≤ y i) := by
  let U := s.filter fun i => f i = k
  let V := s.filter fun i => f i = -k
  let C := s \ V
  have ht (i : ι) (hi : i ∈ s) : f i = k ∨ f i = -k ∨ f i = 0 :=
    st_trit (hcap i hi).2.1 (hcap i hi).2.2
  have hc : U.card = V.card := st_equal hk hf ht
  obtain ⟨F,hF,hinj,hanti⟩ := st_match v U.card U V hc le_rfl
  have hCs : C ⊆ s := sdiff_subset
  have hVs : V ⊆ s := filter_subset _ _
  have huC : U ⊆ C := by
    intro i hi
    obtain ⟨his,he⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨his,?_⟩
    intro h
    have hn : f i = -k := (mem_filter.mp h).2
    omega
  have hCV : Disjoint C V := disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2
  have hFi : U.image F = V := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact hF i hi
    · rw [card_image_of_injOn hinj,hc]
  let partners := fun T : Finset ι => (T.filter (fun i => f i = k)).image F
  let expand := fun T : Finset ι => T ∪ partners T
  let project := fun (a : ι → ℤ) i => a i + if f i = k then a (F i) else 0
  have hpart (T : Finset ι) (hT : T ⊆ C) : partners T ⊆ V := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hit,he⟩ := mem_filter.mp hi
    exact hF i (mem_filter.mpr ⟨hCs (hT hit),he⟩)
  have hfull : expand C = s := by
    have he : C.filter (fun i => f i = k) = U := by
      apply Subset.antisymm
      · intro i hi
        exact mem_filter.mpr ⟨hCs (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
      · intro i hi
        exact mem_filter.mpr ⟨huC hi,(mem_filter.mp hi).2⟩
    dsimp only [expand,partners]
    rw [he,hFi]
    exact sdiff_union_of_subset hVs
  have hsum (T : Finset ι) (hT : T ⊆ C) (a : ι → ℤ) :
      (∑ i ∈ T, project a i) = ∑ i ∈ expand T, a i := by
    have hdis : Disjoint T (partners T) := hCV.mono hT (hpart _ hT)
    have hu : T.filter (fun i => f i = k) ⊆ U := by
      intro i hi
      exact mem_filter.mpr ⟨hCs (hT (mem_filter.mp hi).1),(mem_filter.mp hi).2⟩
    have hin : Set.InjOn F (↑(T.filter (fun i => f i = k)) : Set ι) :=
      fun _ ha _ hb he => hinj (hu ha) (hu hb) he
    rw [show expand T = T ∪ partners T by rfl,sum_union hdis]
    dsimp only [project,partners]
    rw [sum_add_distrib,sum_image hin,sum_filter]
  have hfirst (i : ι) (hi : i ∈ C) : project f i = 0 := by
    have his := hCs hi
    by_cases he : f i = k
    · have hj := hF i (mem_filter.mpr ⟨his,he⟩)
      have hh : f (F i) = -k := (mem_filter.mp hj).2
      simp [project,he,hh]
    · have hne : f i ≠ -k := fun hh => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨his,hh⟩)
      have hz := ((ht i his).resolve_left he).resolve_left hne
      rw [show project f i = f i + if f i = k then f (F i) else 0 by rfl,ite_eq_right he,hz,add_zero]
  refine ⟨C,project v,project g,v,(fun i => v (F i)),(fun i => f i = k),?_,?_,?_,?_,?_,?_,?_⟩
  · apply nonempty_iff_ne_empty.mpr
    intro he
    apply hs.ne_empty
    rw [← hfull,he]
    simp [expand,partners]
  · rw [hsum C (Subset.rfl) v,hfull,hv]
  · rw [hsum C (Subset.rfl) g,hfull]
  · intro T hT hzero
    have hsT : expand T ⊆ s := union_subset (hT.trans hCs) ((hpart _ hT).trans hVs)
    have hfT : (∑ i ∈ expand T, f i) = 0 := by
      rw [← hsum T hT f]
      exact sum_eq_zero fun i hi => hfirst i (hT hi)
    rw [hsum T hT v] at hzero
    rcases hmin _ hsT hfT hzero with hem | hall
    · have hn : T ⊆ expand T := subset_union_left
      exact Or.inl (Subset.antisymm (by rw [← hem]; exact hn) (empty_subset _))
    · right
      apply Subset.antisymm hT
      intro i hi
      have hh : i ∈ expand T := hall.symm ▸ hCs hi
      exact (mem_union.mp hh).resolve_right
        (fun h => disjoint_left.mp hCV hi (hpart T hT h))
  · intro i hi he
    have h1 := (hcap i (hCs hi)).1
    have hj := hF i (mem_filter.mpr ⟨hCs hi,he⟩)
    have h2 := (hcap (F i) (hVs hj)).1
    have hh : f (F i) = -k := (mem_filter.mp hj).2
    rw [he] at h1
    rw [hh] at h2
    obtain ⟨hp,hn⟩ := h1
    obtain ⟨hp',hn'⟩ := h2
    rw [neg_neg] at hn'
    rw [max_eq_left hk.le] at hp hn'
    rw [max_eq_right (neg_nonpos.mpr hk.le)] at hn hp'
    have hzi : project v i = v i + v (F i) := by simp [project,he]
    have hgi : project g i = g i + g (F i) := by simp [project,he]
    change -h ≤ v i ∧ v i ≤ h-k ∧ -(h-k) ≤ v (F i) ∧ v (F i) ≤ h ∧
      project v i = v i + v (F i) ∧ project g i ≤ h+(h-k)-max (v i) 0-max (v (F i)) 0
    rw [hzi,hgi]
    exact ⟨by omega,by omega,by omega,by omega,rfl,by omega⟩
  · intro i hi he
    have h1 := (hcap i (hCs hi)).1
    have hne : f i ≠ -k := fun hh => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hCs hi,hh⟩)
    have hz := ((ht i (hCs hi)).resolve_left he).resolve_left hne
    simp only [project,ite_eq_right he]
    omega
  · intro i hi j hj he he' hlt
    exact hanti _ (mem_filter.mpr ⟨hCs hi,he⟩) _ (mem_filter.mpr ⟨hCs hj,he'⟩) hlt

end SR
end

open Finset
open scoped Classical
noncomputable section
namespace SR

-- Equality at a corner would force two constant sequences with coprime values.
theorem edge_fee {ι κ : Type} {s : Finset ι} {a f : ι → ℤ}
    {u : Finset κ} {b g : κ → ℤ} {h q P : ℤ} {pair : κ → Prop}
    (H : irr s a u b P) (hq : 0 < q) (hh : q < h)
    (hnc : ¬IsCoprime h q)
    (ha : ∀ i ∈ s, a i ≤ h ∧ f i ≤ h+q-a i)
    (hb : ∀ j ∈ u, b j ≤ h ∧ g j ≤ h+q ∧ (pair j → b j ≤ q) ∧
      (¬pair j → g j ≤ h)) :
    (∑ i ∈ s, f i)+(∑ j ∈ u, g j) ≤ h*h+h*q+q*q-q := by
  let m : ℤ := s.card
  let n : ℤ := u.card
  let B : ℤ := (u.filter pair).card
  have hm0 : 0 < m := by dsimp only [m]; exact_mod_cast card_pos.mpr H.nonempty
  have hn0 : 0 < n := by dsimp only [n]; exact_mod_cast card_pos.mpr H.symm.nonempty
  have hmn : m*n ≤ P := (capacity H).1
  have hpa : P ≤ m*h := by
    rw [← H.2.2.2.1]
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (fun i hi => (ha i hi).1) : (∑ i ∈ s, a i) ≤ ∑ _i ∈ s, h)
  have hpb : P ≤ n*h := by
    rw [← H.2.2.2.2.1]
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (fun j hj => (hb j hj).1) : (∑ j ∈ u, b j) ≤ ∑ _j ∈ u, h)
  have hn : n ≤ h := le_of_mul_le_mul_left (hmn.trans hpa) hm0
  have hm : m ≤ h := by
    apply le_of_mul_le_mul_left _ hn0
    rw [mul_comm n m]
    exact hmn.trans hpb
  have hBn : B ≤ n := by dsimp only [B,n]; exact_mod_cast card_le_card (filter_subset pair u)
  have hBsum (t : ℤ) : (∑ j ∈ u, if pair j then t else 0) = B*t := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hloss : P+B*(h-q) ≤ n*h := by
    have H' : (∑ j ∈ u, (b j + if pair j then h-q else 0)) ≤ ∑ _j ∈ u, h := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hle,_,hp,_⟩ := hb j hj
      split
      · rename_i e
        have := hp e
        omega
      · omega
    rw [sum_add_distrib,H.2.2.2.2.1,hBsum,sum_const,nsmul_eq_mul] at H'
    exact H'
  have hB : B ≤ h+q-m-1 := by
    by_contra! he
    have hlo : h+q-m ≤ B := by omega
    have hmq : m ≤ q := by
      apply le_of_mul_le_mul_left _ hq
      linarith only [hmn,hloss,mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hh.le),
        mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hm)]
    have em : m = q := by omega
    have en : n = h := by omega
    have hP : P = m*h := by rw [en] at hmn; omega
    have huc : u.filter pair = u :=
      eq_of_subset_of_card_le (filter_subset pair u) (by omega)
    have hA : ∀ i ∈ s, a i = (u.card:ℤ) := by
      change ∀ i ∈ s, a i = n
      rw [en]
      apply (sum_eq_sum_iff_of_le (fun i hi => (ha i hi).1)).mp
      rw [H.2.2.2.1,hP,sum_const,nsmul_eq_mul]
    have hble : ∀ j ∈ u, b j ≤ q := by
      intro j hj
      have hpj : j ∈ u.filter pair := by rwa [huc]
      exact (hb j hj).2.2.1 (mem_filter.mp hpj).2
    have hB' : ∀ j ∈ u, b j = q := by
      apply (sum_eq_sum_iff_of_le hble).mp
      rw [H.2.2.2.2.1,hP,sum_const,nsmul_eq_mul]
      change m*h = n*q
      rw [em,en,mul_comm]
    obtain ⟨j,hj⟩ := H.symm.nonempty
    have hc : IsCoprime n (b j) := (constant_mod H hA).1 j hj
    rw [en,hB' j hj] at hc
    exact hnc hc
  have hF : (∑ i ∈ s, f i) ≤ m*(h+q)-P := by
    have H' : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (h+q-a i) :=
      sum_le_sum (fun i hi => (ha i hi).2)
    rw [sum_sub_distrib,H.2.2.2.1,sum_const,nsmul_eq_mul] at H'
    exact H'
  have hG : (∑ j ∈ u, g j) ≤ n*h+B*q := by
    have H' : (∑ j ∈ u, g j) ≤ ∑ j ∈ u, (h + if pair j then q else 0) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨_,hle,_,hp⟩ := hb j hj
      split
      · exact hle
      · rename_i e
        have := hp e
        omega
    rw [sum_add_distrib,hBsum,sum_const,nsmul_eq_mul] at H'
    exact H'
  linarith only [hF,hG,hmn,mul_le_mul_of_nonneg_right hB hq.le,
    mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hn)]

end SR
end

open Finset
open scoped Classical
noncomputable section
namespace SR

private theorem bound_cell {a b q x y f g z : ℤ} (hq : 0 ≤ q) (ha : q ≤ a) (hb : q ≤ b)
    (hx : 0 < x) (hy : 0 < y) (hax : x ≤ a+z) (hby : y ≤ b-z)
    (hf : f ≤ a+b-x) (hf' : f ≤ a+b-x+z)
    (hg : g ≤ a+b) (hg' : g ≤ a+b-z) :
    y*f+x*g ≤ a*a+a*b+b*b-q ∨
      (x = a ∧ y = b ∧ y*f+x*g ≤ a*a+a*b+b*b) := by
  by_cases hz : z < 0
  · left
    have h1 := mul_le_mul_of_nonneg_left hf' hy.le
    have h2 := mul_le_mul_of_nonneg_left hg hx.le
    have h3 := mul_le_mul_of_nonneg_right hby (show 0 ≤ a+b-x+z by omega)
    have h4 := mul_le_mul_of_nonneg_left hax (show 0 ≤ a+z by omega)
    have h5 := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (show 0 ≤ a by omega)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hf hy.le
    have h2 := mul_le_mul_of_nonneg_left hg' hx.le
    have h3 := mul_le_mul_of_nonneg_right hby (show 0 ≤ a+b-x by omega)
    have h4 := mul_le_mul_of_nonneg_left hax (show 0 ≤ a by omega)
    by_cases hz' : 1 ≤ z
    · left
      have h5 := mul_le_mul_of_nonneg_left hz' (show 0 ≤ b by omega)
      linarith
    have he : z = 0 := by omega
    subst z
    by_cases hx' : x < a
    · left
      have h5 := mul_le_mul_of_nonneg_left (show x ≤ a-1 by omega) (show 0 ≤ a by omega)
      linarith
    have he' : x = a := by omega
    subst x
    by_cases hy' : y < b
    · left
      have h5 := mul_le_mul_of_nonneg_right (show y ≤ b-1 by omega) (show 0 ≤ b by omega)
      linarith
    exact Or.inr ⟨rfl,by omega,by linarith⟩

def st_caps (h q : ℤ) (tag : Prop) (x y z f : ℤ) : Prop :=
  (tag → -h ≤ x ∧ x ≤ q ∧ -q ≤ y ∧ y ≤ h ∧ z = x+y ∧ f ≤ h+q-max x 0-max y 0) ∧
  (¬ tag → -h ≤ z ∧ z ≤ h ∧ f ≤ h-max z 0)

theorem st_caps.upper {h q x y z f : ℤ} {tag : Prop} (hq : 0 ≤ q)
    (A : st_caps h q tag x y z f) :
    -h-q ≤ z ∧ z ≤ h+q ∧ f ≤ h+q ∧ z+f ≤ h+q := by
  by_cases ht : tag
  · obtain ⟨_,_,_,_,_,_⟩ := A.1 ht
    omega
  · obtain ⟨_,_,_⟩ := A.2 ht
    omega

theorem st_caps.diff {h q u v x y t r f g : ℤ} {i j : Prop}
    (A : st_caps h q i u v x f) (B : st_caps h q j t r y g)
    (hi : i) (hj : j) (ham : u < t → r ≤ v) (hbm : t < u → v ≤ r) :
    x-y ≤ h+q := by
  obtain ⟨_,_,_,_,_,_⟩ := A.1 hi
  obtain ⟨_,_,_,_,_,_⟩ := B.1 hj
  omega

theorem fee_point {h q u v x y t r f g : ℤ} {i j : Prop}
    (hq : 0 ≤ q) (hh : q < h)
    (A : st_caps h q i u v x f) (B : st_caps h q j t r (-y) g)
    (hx : 0 < x) (hy : 0 < y)
    (_hab : i → j → u < t → r ≤ v) (hba : j → i → t < u → v ≤ r) :
    y*f+x*g ≤ h*h+h*q+q*q-q ∨
      (i ∧ j ∧ (x = h ∧ y = q ∨ x = q ∧ y = h) ∧ y*f+x*g ≤ h*h+h*q+q*q) := by
  have ax := A.upper hq
  have by' := B.upper hq
  have hq2 : q ≤ q*q := by
    by_cases hz : q = 0
    · simp [hz]
    nlinarith [mul_nonneg hq (show 0 ≤ q-1 by omega)]
  by_cases hi : i
  · by_cases hj : j
    · obtain ⟨_,_,_,_,_,_⟩ := A.1 hi
      obtain ⟨_,_,_,_,_,_⟩ := B.1 hj
      rcases le_or_gt u t with hut|htu
      · rcases bound_cell (a:=h) (b:=q) (z:=u) (f:=f) (g:=g) hq hh.le le_rfl hx hy
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with hc|⟨he,hd,hc⟩
        · exact Or.inl hc
        · exact Or.inr ⟨hi,hj,Or.inl ⟨he,hd⟩,hc⟩
      · have hvr := hba hj hi htu
        rcases bound_cell (a:=q) (b:=h) (z:=v) (f:=f) (g:=g) hq le_rfl hh.le hx hy
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with hc|⟨he,hd,hc⟩
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨hi,hj,Or.inr ⟨he,hd⟩,by linarith⟩
    · left
      obtain ⟨_,_,_⟩ := B.2 hj
      have h1 := mul_le_mul_of_nonneg_left (show f ≤ h+q-x by omega) hy.le
      have h2 := mul_le_mul_of_nonneg_left (show g ≤ h by omega) hx.le
      have h3 := mul_le_mul_of_nonneg_right (show y ≤ h by omega) (show 0 ≤ h+q-x by omega)
      linarith
  · left
    obtain ⟨_,_,_⟩ := A.2 hi
    have h1 := mul_le_mul_of_nonneg_left (show f ≤ h-x by omega) hy.le
    have h2 := mul_le_mul_of_nonneg_left (show g ≤ h+q by omega) hx.le
    have h3 := mul_le_mul_of_nonneg_right (show y ≤ h+q by omega) (show 0 ≤ h-x by omega)
    linarith

-- Summing the two-point bounds over the grid counts each weight P times.
theorem average_fee {ι κ : Type} {s : Finset ι} {a f : ι → ℤ}
    {u : Finset κ} {b g : κ → ℤ} {P W : ℤ}
    (H : irr s a u b P) (hw : 0 ≤ W)
    (hp : ∀ i ∈ s, ∀ j ∈ u, b j * f i + a i * g j ≤ W) :
    (∑ i ∈ s, f i)+(∑ j ∈ u, g j) ≤ W := by
  have hc := mul_le_mul_of_nonneg_right (capacity H).1 hw
  have hd : (∑ i ∈ s, ∑ j ∈ u, (b j * f i + a i * g j)) ≤ ∑ _i ∈ s, ∑ _j ∈ u, W :=
    sum_le_sum fun i hi => sum_le_sum fun j hj => hp i hi j hj
  simp only [sum_add_distrib,← sum_mul,← mul_sum,H.2.2.2.1,H.2.2.2.2.1,sum_const,nsmul_eq_mul] at hd
  apply le_of_mul_le_mul_left _ H.1
  linarith

end SR
end

open Finset
open scoped Classical
noncomputable section
namespace SR

variable {ι : Type} {C s u : Finset ι} {z G x y a b f g : ι → ℤ} {tag : ι → Prop}
    {P h q W : ℤ}

private def charge (h q : ℤ) (t : Prop) (z g : ℤ) : Prop :=
  g ≤ h+q ∧ z+g ≤ h+q ∧ (¬t → -h ≤ z ∧ z ≤ h ∧ g ≤ h ∧ z+g ≤ h)

private theorem charge_flip {t : Prop} {l r : ℤ} (hc : charge h q t l r) :
    charge h q t (-l) (r+l) := by
  obtain ⟨ha,hb,hd⟩ := hc
  refine ⟨by omega,by omega,?_⟩
  intro hn
  have := hd hn
  omega

private theorem edge_case (H : irr s a u b P) (hq : 0 < q) (hh : q < h)
    (hnc : ¬IsCoprime h q)
    (ha : ∀ i ∈ s, charge h q (tag i) (a i) (f i))
    (hb : ∀ j ∈ u, charge h q (tag j) (-(b j)) (g j))
    (hdiff : ∀ i ∈ s, ∀ j ∈ u, tag i → tag j → a i + b j ≤ h+q)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ u) (hpi : tag i) (hpj : tag j)
    (hei : a i = h) (hej : b j = q) :
    (∑ l ∈ s, f l) + (∑ l ∈ u, g l) ≤ h*h+h*q+q*q-q := by
  apply edge_fee (pair := tag) H hq hh hnc
  · intro l hl
    obtain ⟨_,hc,hn⟩ := ha l hl
    refine ⟨?_,by omega⟩
    by_cases hp : tag l
    · have := hdiff l hl j hj hp hpj
      omega
    · have := hn hp
      omega
  · intro l hl
    obtain ⟨hc,_,hn⟩ := hb l hl
    have hbound : tag l → b l ≤ q := by
      intro hp
      have := hdiff i hi l hl hpi hp
      omega
    refine ⟨?_,hc,hbound,fun hn' => (hn hn').2.2.1⟩
    by_cases hp : tag l
    · have := hbound hp
      omega
    · have := hn hp
      omega

private theorem fee_total (H : irr s a u b P) (hq : 0 ≤ q) (hh : q < h)
    (hw : h*h+h*q+q*q ≤ W ∨
      (0 < q ∧ ¬IsCoprime h q ∧ h*h+h*q+q*q-q ≤ W))
    (ha : ∀ i ∈ s, st_caps h q (tag i) (x i) (y i) (a i) (f i))
    (hb : ∀ j ∈ u, st_caps h q (tag j) (x j) (y j) (-(b j)) (g j))
    (hs : ∀ i ∈ s, ∀ j ∈ u, tag i → tag j → x i < x j → y j ≤ y i)
    (hu : ∀ j ∈ u, ∀ i ∈ s, tag j → tag i → x j < x i → y i ≤ y j) :
    (∑ i ∈ s, f i) + (∑ j ∈ u, g j) ≤ W := by
  have hw' : h*h+h*q+q*q-q ≤ W := by omega
  have hw0 : 0 ≤ W := by nlinarith [mul_nonneg hq (show 0 ≤ h-1 by omega)]
  by_cases hsmall : ∀ i ∈ s, ∀ j ∈ u, b j * f i + a i * g j ≤ W
  · exact average_fee H hw0 hsmall
  push Not at hsmall
  obtain ⟨i,hi,j,hj,hbad⟩ := hsmall
  rcases fee_point hq hh (ha i hi) (hb j hj) (H.2.1 i hi) (H.2.2.1 j hj)
      (hs i hi j hj) (hu j hj i hi) with hn|⟨hpi,hpj,he,hc⟩
  · omega
  obtain ⟨hq0,hnc,_⟩ := hw.resolve_left (by omega)
  have get_charge {t : Prop} {u v l r : ℤ} (h0 : st_caps h q t u v l r) :
      charge h q t l r := by
    have h1 := h0.upper hq
    refine ⟨by omega,by omega,?_⟩
    intro hnt
    obtain ⟨_,_,_⟩ := h0.2 hnt
    omega
  have h1 := fun i hi => get_charge (ha i hi)
  have h2 := fun j hj => get_charge (hb j hj)
  have hdiff : ∀ l ∈ s, ∀ t ∈ u, tag l → tag t → a l + b t ≤ h+q := by
    intro l hl t ht hp hp'
    have := st_caps.diff (ha l hl) (hb t ht) hp hp' (hs l hl t ht hp hp') (hu t ht l hl hp' hp)
    omega
  rcases he with ⟨hei,hej⟩ | ⟨hei,hej⟩
  · exact (edge_case H hq0 hh hnc h1 h2 hdiff hi hj hpi hpj hei hej).trans hw'
  · have he2 : (∑ l ∈ u, (g l - b l)) + (∑ l ∈ s, (f l + a l)) ≤ h*h+h*q+q*q-q := by
      refine edge_case (tag := tag) H.symm hq0 hh hnc ?_ ?_ ?_ hj hi hpj hpi hej hei
      · intro l hl
        simpa only [neg_neg,sub_eq_add_neg] using charge_flip (h2 l hl)
      · intro l hl
        exact charge_flip (h1 l hl)
      · intro l hl t ht hp hp'
        rw [add_comm]
        exact hdiff t ht l hl hp' hp
    rw [sum_sub_distrib,sum_add_distrib,H.2.2.2.1,H.2.2.2.2.1] at he2
    omega

theorem stride_atom {ι : Type} {h k W : ℤ} (hk : 0 < k) (hh : k ≤ h)
    (hw : h*h+h*(h-k)+(h-k)*(h-k) ≤ W ∨
      (0 < h-k ∧ ¬IsCoprime h (h-k) ∧ h*h+h*(h-k)+(h-k)*(h-k)-(h-k) ≤ W))
    (s : Finset ι) (p : ι → ℤ × ℤ) (g : ι → ℤ)
    (hcap : ∀ i ∈ s, let v := p i;
        (max v.1 0 + (max v.2 0 + 0) + max (g i) 0 ≤ h ∧
        max (-v.1) 0 + (max (-v.2) 0 + 0) + max (-(g i)) 0 ≤ h) ∧ |v.1| ≤ k ∧ k ∣ v.1)
    (h0 : (∑ i ∈ s, p i) = 0) (hs : s.Nonempty)
    (hmin : ∀ t ⊆ s, (∑ i ∈ t, p i) = 0 → t = ∅ ∨ t = s) :
    (∑ i ∈ s, g i) ≤ W := by
  have hsums (T : Finset ι) :
      (∑ i ∈ T, p i) = ((∑ i ∈ T, (p i).1), ∑ i ∈ T, (p i).2) := by
    induction T using Finset.induction_on with
    | empty => simp; rfl
    | @insert i T hi ih => rw [sum_insert hi,sum_insert hi,sum_insert hi,ih]; rfl
  rw [hsums] at h0
  have hf : (∑ i ∈ s, (p i).1) = 0 := congrArg Prod.fst h0
  have hv : (∑ i ∈ s, (p i).2) = 0 := congrArg Prod.snd h0
  have hmin' : ∀ T ⊆ s, (∑ i ∈ T, (p i).1) = 0 → (∑ i ∈ T, (p i).2) = 0 → T = ∅ ∨ T = s := by
    intro T hT h1 h2
    apply hmin T hT
    rw [hsums,h1,h2]
    rfl
  obtain ⟨C,z,G,x,y,tag,hne,hsz,hsg,hC,hP,hN,hant⟩ :=
    stride_pair (f := fun i => (p i).1) (v := fun i => (p i).2) (g := g) hk hh hs hf hv hmin' hcap
  have hc (i) (hi : i ∈ C) : st_caps h (h-k) (tag i) (x i) (y i) (z i) (G i) :=
    ⟨hP i hi,hN i hi⟩
  rw [← hsg]
  by_cases hn : ∀ i ∈ C, z i ≠ 0
  · have H := signed_irr hne hsz
      (fun t ht htne he => (hC t ht he).resolve_left htne.ne_empty) hn
    obtain ⟨hd,hu⟩ := signed_split hn
    have he : (∑ i ∈ C, G i) = (∑ i ∈ C.filter (fun i => 0 < z i), G i) +
        ∑ i ∈ C.filter (fun i => z i < 0), G i := by rw [← sum_union hd,hu]
    rw [he]
    refine fee_total (x := x) (y := y) (tag := tag) H (by omega) (by omega) hw ?_ ?_ ?_ ?_
    · exact fun i hi => hc i (mem_filter.mp hi).1
    · intro j hj
      rw [neg_neg]
      exact hc j (mem_filter.mp hj).1
    · exact fun i hi j hj => hant i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    · exact fun j hj i hi => hant j (mem_filter.mp hj).1 i (mem_filter.mp hi).1
  · push Not at hn
    obtain ⟨i,hi,he⟩ := hn
    have hfull := (hC {i} (singleton_subset_iff.mpr hi) (by rw [sum_singleton, he])).resolve_left
      (singleton_ne_empty i)
    have hq : 0 ≤ h-k := by omega
    have h1 := (hc i hi).upper hq
    rw [← hfull,sum_singleton]
    have h2 : h+(h-k) ≤ h*h+h*(h-k)+(h-k)*(h-k)-(h-k) := by
      by_cases hz : h = 1
      · have : k = 1 := by omega
        subst h; subst k
        decide
      nlinarith [mul_nonneg (show 0 ≤ h-2 by omega) hq,sq_nonneg (h-k)]
    omega

end SR
end

open Finset
open scoped Classical

namespace SR

theorem stride_main (d : ℕ) [NeZero d] (h k z : ℤ)
    (hk : 0 < k) (hh : k ≤ h) (hz : 0 ≤ z) :
    let q := h-k
    let w := h*h+h*q+q*q
    let fill := fill2 (d := d) h k z
    (IsCoprime h k → (fill ↔ d*w ≤ z+1)) ∧
    (k = h → (fill ↔ d*(h*h) ≤ z+1)) ∧
    (k < h → ¬ IsCoprime h k → (d*(w-q) ≤ z+1 → fill) ∧
      ((IsCoprime h (q-1) ∨ IsCoprime (h+1) (q-1)) → (fill ↔ d*(w-q) ≤ z+1))) := by
  dsimp only
  have hq : 0 ≤ h-k := by omega
  have hmin : 0 ≤ h*h+h*(h-k)+(h-k)*(h-k)-(h-k) := by
    have hmul := mul_nonneg (show 0 ≤ h-1 by omega) hq
    nlinarith [sq_nonneg h, sq_nonneg (h-k)]
  have suff (W : ℤ) (hw : h*h+h*(h-k)+(h-k)*(h-k) ≤ W ∨
      (0 < h-k ∧ ¬ IsCoprime h (h-k) ∧ h*h+h*(h-k)+(h-k)*(h-k)-(h-k) ≤ W))
      (hd : (d : ℤ)*W ≤ z+1) : fill2 (d := d) h k z := by
    apply stride_fill d h k z W hz (by omega) hd
    intro ι
    exact stride_atom (ι := ι) hk hh hw
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    exact ⟨fun hf => (strideNec d h k z hk hh hz hf).1 hc,
      suff _ (Or.inl le_rfl)⟩
  · intro he
    exact ⟨fun hf => (strideNec d h k z hk hh hz hf).2.1 he,
      suff (h*h) (Or.inl (by rw [he]; simp))⟩
  · intro hlt hnc
    have hnc' : ¬ IsCoprime h (h-k) := by
      rintro ⟨u,v,huv⟩
      exact hnc ⟨u+v, -v, by linear_combination huv⟩
    have hs := suff (h*h+h*(h-k)+(h-k)*(h-k)-(h-k)) (Or.inr ⟨by omega,hnc',le_rfl⟩)
    exact ⟨hs, fun hc => ⟨fun hf => (strideNec d h k z hk hh hz hf).2.2 hlt hnc hc, hs⟩⟩

end SR

theorem Conjectures.Goldbach.TwoTotalsStrideLoss : (by
  classical
  exact ∀ (d : ℕ) [NeZero d] (h k z : ℤ), 0 < k → k ≤ h → 0 ≤ z →
    let q := h-k
    let w := h*h+h*q+q*q
    let fill := ∀ (ι : Type) (s : Finset ι) (p : ι → ℤ × ℤ × ZMod d) (g : ι → ℤ),
      (∀ i ∈ s, let v := p i;
                ((max v.1 0 + (max v.2.1 0 + 0) + max (g i) 0 ≤ h ∧
                  max (-v.1) 0 + (max (-v.2.1) 0 + 0) + max (-(g i)) 0 ≤ h) ∧ |v.1| ≤ k ∧ k ∣ v.1)) → (∑ i ∈ s, p i) = 0 →
      ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i)+z →
      ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z
    (IsCoprime h k → (fill ↔ d*w ≤ z+1)) ∧
    (k = h → (fill ↔ d*(h*h) ≤ z+1)) ∧
    (k < h → ¬ IsCoprime h k → (d*(w-q) ≤ z+1 → fill) ∧
      ((IsCoprime h (q-1) ∨ IsCoprime (h+1) (q-1)) → (fill ↔ d*(w-q) ≤ z+1)))) := by
  exact SR.stride_main
