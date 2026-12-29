import Mathlib

namespace LPRes

def Irr {ι κ : Type} (s : Finset ι) (u : Finset κ) (a : ι → ℤ) (b : κ → ℤ) (P : ℤ) : Prop :=
  0 < P ∧ (∀ i ∈ s, 0 < a i) ∧ (∀ j ∈ u, 0 < b j) ∧
    (∑ i ∈ s, a i) = P ∧ (∑ j ∈ u, b j) = P ∧
    ∀ X ⊆ s, ∀ Y ⊆ u, (∑ i ∈ X, a i) = (∑ j ∈ Y, b j) →
      X = ∅ ∧ Y = ∅ ∨ X = s ∧ Y = u

variable {ι κ : Type} {s : Finset ι} {u : Finset κ}
  {a : ι → ℤ} {b : κ → ℤ} {P : ℤ} {i : ι} {j : κ}

theorem Irr.symm (h : Irr s u a b P) : Irr u s b a P := by
  obtain ⟨hp, ha, hb, hs, hu, hxy⟩ := h
  refine ⟨hp, hb, ha, hu, hs, ?_⟩
  intro Y hy X hx he
  exact (hxy X hx Y hy he.symm).imp And.symm And.symm

theorem Irr.reduce [DecidableEq ι] [DecidableEq κ] (h : Irr s u a b P)
    (hi : i ∈ s) (hj : j ∈ u) (hlt : a i < b j) :
    Irr (s.erase i) u a (fun k => if k = j then b k - a i else b k) (P - a i) := by
  obtain ⟨_, ha, hb, hs, hu, hxy⟩ := h
  have sums (Y : Finset κ) :
      (∑ k ∈ Y, if k = j then b k - a i else b k) =
        (∑ k ∈ Y, b k) - (if j ∈ Y then a i else 0) := by
    calc
      _ = ∑ k ∈ Y, (b k - (if k = j then a i else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        split <;> simp
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  refine ⟨?_, fun k hk => ha k (Finset.mem_erase.mp hk).2, ?_, ?_, ?_, ?_⟩
  · have hbj : b j ≤ ∑ k ∈ u, b k := Finset.single_le_sum (fun k hk => (hb k hk).le) hj
    exact sub_pos.mpr (hlt.trans_le (hbj.trans_eq hu))
  · intro k hk
    by_cases he : k = j
    · subst k
      simpa using sub_pos.mpr hlt
    · simpa [he] using hb k hk
  · rw [Finset.sum_erase_eq_sub hi, hs]
  · rw [sums, ite_eq_left hj, hu]
  · intro X hX Y hY he
    obtain ⟨hx, hix⟩ := Finset.subset_erase.mp hX
    rw [sums] at he
    by_cases hjY : j ∈ Y
    · rw [ite_eq_left hjY] at he
      have he' : (∑ k ∈ insert i X, a k) = ∑ k ∈ Y, b k := by
        rw [Finset.sum_insert hix, he, add_sub_cancel]
      rcases hxy _ (Finset.insert_subset hi hx) _ hY he' with hem | ⟨hfull, hfull'⟩
      · exact (Finset.notMem_empty j (hem.2 ▸ hjY)).elim
      · exact Or.inr ⟨by rw [← hfull, Finset.erase_insert hix], hfull'⟩
    · rw [ite_eq_right hjY, sub_zero] at he
      exact Or.inl ((hxy X hx Y hY he).resolve_right fun hf => hjY (hf.2.symm ▸ hj))

theorem Irr.nonempty (h : Irr s u a b P) : s.Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro he
  have hs := h.2.2.2.1
  rw [he, Finset.sum_empty] at hs
  exact h.1.ne hs

theorem Irr.card_le (h : Irr s u a b P) : (s.card : ℤ) ≤ P := by
  have hle : (∑ _i ∈ s, (1 : ℤ)) ≤ ∑ i ∈ s, a i :=
    Finset.sum_le_sum (fun i hi => by have := h.2.1 i hi; omega)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, h.2.2.2.1] using hle

theorem Irr.mass_of_erase [DecidableEq ι] (h : Irr s u a b P) (hi : i ∈ s)
    (hmax : ∀ k ∈ s, a k ≤ a i)
    (hrec : ((s.erase i).card : ℤ) * (u.card : ℤ) ≤ P - a i) :
    (s.card : ℤ) * (u.card : ℤ) ≤ P ∧
      (P = (s.card : ℤ) * (u.card : ℤ) → ∀ k ∈ s, a k = (u.card : ℤ)) := by
  have hm : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩
  rw [Finset.card_erase_of_mem hi, Int.natCast_sub hm, Int.natCast_one] at hrec
  constructor
  · by_cases hm1 : s.card = 1
    · simpa only [hm1, Int.natCast_one, one_mul] using h.symm.card_le
    have hp : P ≤ (s.card : ℤ) * a i := by
      have hsum := Finset.sum_le_card_nsmul s a (a i) hmax
      rwa [h.2.2.2.1, nsmul_eq_mul] at hsum
    have hsize : (u.card : ℤ) ≤ a i := by
      by_contra! hlt
      have hstrict := mul_lt_mul_of_pos_left hlt (show 0 < (s.card : ℤ) - 1 by omega)
      nlinarith only [hstrict, hrec, hp]
    nlinarith only [hsize, hrec]
  · intro he
    have hbound (k : ι) (hk : k ∈ s) : a k ≤ (u.card : ℤ) :=
      (hmax k hk).trans (by nlinarith only [he, hrec])
    apply (Finset.sum_eq_sum_iff_of_le hbound).mp
    rw [h.2.2.2.1, he, Finset.sum_const, nsmul_eq_mul]

theorem Irr.mass (h : Irr s u a b P) :
    (s.card : ℤ) * (u.card : ℤ) ≤ P ∧
      (P = (s.card : ℤ) * (u.card : ℤ) →
        (∀ i ∈ s, a i = (u.card : ℤ)) ∨ (∀ j ∈ u, b j = (s.card : ℤ))) := by
  classical
  induction hP : P.toNat using Nat.strong_induction_on generalizing s u a b P with
  | ind m ih =>
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image a h.nonempty
    obtain ⟨j, hj, hmax'⟩ := u.exists_max_image b h.symm.nonempty
    rcases lt_trichotomy (a i) (b j) with hlt | he | hgt
    · have hd : (P - a i).toNat < m := by
        rw [← hP, Int.toNat_lt_toNat h.1]
        exact sub_lt_self _ (h.2.1 _ hi)
      have hr := (ih _ hd (h.reduce hi hj hlt) rfl).1
      obtain ⟨hp, heq⟩ := h.mass_of_erase hi hmax hr
      exact ⟨hp, fun e => Or.inl (heq e)⟩
    · have hh := h.2.2.2.2.2 {i} (Finset.singleton_subset_iff.mpr hi)
        {j} (Finset.singleton_subset_iff.mpr hj) (by simpa using he)
      have hs : s = {i} := (hh.resolve_left (by simp)).1.symm
      have hsum := h.2.2.2.1
      rw [hs, Finset.sum_singleton] at hsum
      obtain ⟨hp, heq⟩ := h.mass_of_erase hi hmax (by simp [hs, hsum])
      exact ⟨hp, fun e => Or.inl (heq e)⟩
    · have hd : (P - b j).toNat < m := by
        rw [← hP, Int.toNat_lt_toNat h.1]
        exact sub_lt_self _ (h.2.2.1 _ hj)
      have hr := (ih _ hd (h.symm.reduce hj hi hgt).symm rfl).1
      rw [mul_comm] at hr
      obtain ⟨hp, heq⟩ := h.symm.mass_of_erase hj hmax' hr
      rw [mul_comm (s.card : ℤ)]
      exact ⟨hp, fun e => Or.inr (heq e)⟩

theorem Irr.of_omitting {ι κ : Type} {s : Finset ι} {a : ι → ℤ}
    {u : Finset κ} {b : κ → ℤ} {P : ℤ} (k : κ)
    (hp : 0 < P) (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ j ∈ u, 0 < b j)
    (hs : (∑ i ∈ s, a i) = P) (hu : (∑ j ∈ u, b j) = P)
    (hmiss : ∀ X ⊆ s, ∀ Y ⊆ u, k ∉ Y → X.Nonempty → Y.Nonempty →
      (∑ i ∈ X, a i) ≠ (∑ j ∈ Y, b j)) : Irr s u a b P := by
  classical
  have aux (X : Finset ι) (hx : X ⊆ s) (Y : Finset κ) (hy : Y ⊆ u)
      (hk : k ∉ Y) (he : (∑ i ∈ X, a i) = ∑ j ∈ Y, b j) : X = ∅ ∧ Y = ∅ := by
    have hz : ¬ 0 < ∑ i ∈ X, a i := by
      intro h
      apply hmiss X hx Y hy hk _ _ he
      · exact Finset.nonempty_iff_ne_empty.mpr fun h₀ => by simp [h₀] at h
      · rw [he] at h
        exact Finset.nonempty_iff_ne_empty.mpr fun h₀ => by simp [h₀] at h
    constructor
    · by_contra hn
      exact hz (Finset.sum_pos (fun i hi => ha i (hx hi)) (Finset.nonempty_iff_ne_empty.mpr hn))
    · by_contra hn
      rw [he] at hz
      exact hz (Finset.sum_pos (fun j hj => hb j (hy hj)) (Finset.nonempty_iff_ne_empty.mpr hn))
  refine ⟨hp, ha, hb, hs, hu, ?_⟩
  intro X hx Y hy he
  by_cases hky : k ∈ Y
  · have he' : (∑ i ∈ s \ X, a i) = ∑ j ∈ u \ Y, b j := by
      have hx' := Finset.sum_sdiff (f := a) hx
      have hy' := Finset.sum_sdiff (f := b) hy
      rw [he, hs] at hx'
      rw [hu] at hy'
      exact add_right_cancel (hx'.trans hy'.symm)
    obtain ⟨h₁, h₂⟩ := aux (s \ X) Finset.sdiff_subset (u \ Y) Finset.sdiff_subset
      (fun hm => (Finset.mem_sdiff.mp hm).2 hky) he'
    exact Or.inr ⟨Finset.Subset.antisymm hx (Finset.sdiff_eq_empty_iff_subset.mp h₁),
      Finset.Subset.antisymm hy (Finset.sdiff_eq_empty_iff_subset.mp h₂)⟩
  · exact Or.inl (aux X hx Y hy hky he)

open Finset
theorem Irr.avoid (h : Irr s u a b P) {v : ℤ} (hv : 0 < v) (hw : v < P)
    (hx : ∃ X ⊆ s, (∑ i ∈ X, a i) = v)
    (hy : ∃ Y ⊆ u, (∑ j ∈ Y, b j) = v) : False := by
  obtain ⟨X,hX,h1⟩ := hx
  obtain ⟨Y,hY,h2⟩ := hy
  rcases h.2.2.2.2.2 X hX Y hY (h1.trans h2.symm) with hh|hh
  · rw [hh.1, sum_empty] at h1
    omega
  · rw [hh.1,h.2.2.2.1] at h1
    omega

theorem pickZ (s : Finset ι) (k : ℤ) (hk : 0 ≤ k) (hl : k ≤ (s.card:ℤ)) :
    ∃ t ⊆ s, (t.card:ℤ) = k := by
  obtain ⟨t,ht,hc⟩ := exists_subset_card_eq (s := s) (n := k.toNat) (by omega)
  exact ⟨t,ht,by omega⟩

theorem uniformSum {v : ℤ} (hh : ∀ i ∈ s, a i = v) :
    (∑ i ∈ s, a i) = (s.card : ℤ)*v := by
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]

end LPRes

namespace LPRes
open Finset
open scoped Classical

/-- Adding the next running sum supplies a residue missing from every proper subsum. -/
theorem residueLimit {ι : Type} {s : Finset ι} {a : ι → ℤ} {y : ℤ}
    (hy : 0 < y) (hm : y ≤ (s.card:ℤ) + 1)
    (hzero : ∀ t ⊆ s, t.Nonempty → (t.card:ℤ) < y → ¬ y ∣ ∑ i ∈ t, a i)
    (T : Finset ι) (ht : T ⊆ s) (Z : Finset ℤ)
    (hz : ∀ z ∈ Z, ∃ X ⊂ T, z = (∑ i ∈ X, a i) % y) : Z.card ≤ T.card := by
  have room (W : Finset ℤ) (hw : ∀ z ∈ W, ∃ X : Finset ι, z = (∑ i ∈ X, a i) % y) :
      (W.card : ℤ) ≤ y := by
    have hsub : W ⊆ Ico 0 y := by
      intro z h
      obtain ⟨X, rfl⟩ := hw z h
      exact mem_Ico.mpr ⟨Int.emod_nonneg _ hy.ne', Int.emod_lt_of_pos _ hy⟩
    have hc := card_le_card hsub
    rw [Int.card_Ico, sub_zero] at hc
    omega
  induction hlen : s.card - T.card using Nat.strong_induction_on generalizing T Z with
  | ind n ih =>
    by_cases hbig : y ≤ (T.card : ℤ)
    · have hroom := room Z (fun z h => by
        obtain ⟨X, _, he⟩ := hz z h
        exact ⟨X, he⟩)
      omega
    let w := (∑ i ∈ T, a i) % y
    have hw : w ∉ Z := by
      intro he
      obtain ⟨X, hX, hx⟩ := hz w he
      have hdiff : y ∣ (∑ i ∈ T, a i) - ∑ i ∈ X, a i :=
        Int.modEq_iff_dvd.mp hx.symm
      have hsize := card_le_card (show T \ X ⊆ T from sdiff_subset)
      apply hzero (T \ X) (sdiff_subset.trans ht) (sdiff_nonempty.mpr hX.2) (by omega)
      have hsum := sum_sdiff (f := a) hX.1
      rw [← hsum, add_sub_cancel_right] at hdiff
      exact hdiff
    have hall (z : ℤ) (h : z ∈ insert w Z) : ∃ X ⊆ T, z = (∑ i ∈ X, a i) % y := by
      rcases mem_insert.mp h with rfl | h
      · exact ⟨T, Subset.refl _, rfl⟩
      obtain ⟨X, hX, he⟩ := hz z h
      exact ⟨X, hX.1, he⟩
    by_cases hfull : s.card ≤ T.card
    · have hroom := room (insert w Z) (fun z h => by
        obtain ⟨X, _, he⟩ := hall z h
        exact ⟨X, he⟩)
      rw [card_insert_of_notMem hw] at hroom
      omega
    obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card (lt_of_not_ge hfull)
    have hlt : s.card - (insert i T).card < n := by
      rw [card_insert_of_notMem hi']
      omega
    have hc := ih _ hlt (insert i T) (insert_subset hi ht) (insert w Z) (by
      intro z h
      obtain ⟨X, hX, he⟩ := hall z h
      exact ⟨X, ⟨hX.trans (subset_insert _ _), fun h => hi' (hX (h (mem_insert_self _ _)))⟩,
        he⟩) rfl
    rw [card_insert_of_notMem hw, card_insert_of_notMem hi'] at hc
    omega

theorem sameResidue {ι : Type} {s : Finset ι} {a : ι → ℤ} {y : ℤ}
    (hy : 1 < y) (hm : y ≤ (s.card:ℤ) + 1)
    (hzero : ∀ t ⊆ s, t.Nonempty → (t.card:ℤ) < y → ¬ y ∣ ∑ i ∈ t, a i)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) : y ∣ a i - a j := by
  have hn (k : ι) (hk : k ∈ s) : a k % y ≠ 0 := by
    have hh := hzero {k} (singleton_subset_iff.mpr hk) (singleton_nonempty k)
      (by simpa using hy)
    rw [sum_singleton] at hh
    exact fun h => hh (Int.dvd_of_emod_eq_zero h)
  apply Int.modEq_iff_dvd.mp
  change a j % y = a i % y
  by_contra hne
  have hji : j ≠ i := fun h => by subst j; exact hne rfl
  have hc := residueLimit (by omega) hm hzero {j, i}
    (insert_subset hj (singleton_subset_iff.mpr hi)) {a j % y, a i % y, 0} (by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · refine ⟨{j}, ?_, by rw [sum_singleton]⟩
        exact ⟨singleton_subset_iff.mpr (mem_insert_self _ _),
          fun e => hji.symm (mem_singleton.mp (e (by simp)))⟩
      · exact ⟨{i}, ssubset_insert (by simpa using hji), by rw [sum_singleton]⟩
      · exact ⟨∅, ⟨empty_subset _, fun e => notMem_empty _ (e (mem_insert_self _ _))⟩, by simp⟩)
  have hni : a j % y ∉ ({a i % y, 0} : Finset ℤ) := by simp [hne, hn j hj]
  rw [card_insert_of_notMem hni, card_insert_of_notMem (by simpa using hn i hi),
    card_singleton, card_insert_of_notMem (by simpa using hji), card_singleton] at hc
  omega

theorem residues {ι : Type} {s : Finset ι} {a : ι → ℤ} {y : ℤ}
    (hy : 0 < y) (hm : y ≤ (s.card:ℤ) + 1)
    (hzero : ∀ t ⊆ s, t.Nonempty → (t.card:ℤ) < y → ¬ y ∣ ∑ i ∈ t, a i) :
    ∃ x : ℤ, IsCoprime y x ∧ ∀ i ∈ s, y ∣ a i - x := by
  by_cases hy1 : y = 1
  · subst y
    exact ⟨1, ⟨1, 0, by simp⟩, fun _ _ => one_dvd _⟩
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < s.card by omega)
  let x := a j
  have hx (i : ι) (hi : i ∈ s) : y ∣ a i - x :=
    sameResidue (by omega) hm hzero hi hj
  refine ⟨x, ?_, hx⟩
  let g : ℤ := y.gcd x
  obtain ⟨k, hk⟩ : g ∣ y := Int.gcd_dvd_left _ _
  obtain ⟨l, hl⟩ : g ∣ x := Int.gcd_dvd_right _ _
  have hg : 0 ≤ g := by unfold g; omega
  have hpos : 0 < k := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hg h
    omega
  have hg1 : g = 1 := by
    by_contra hbad
    have hg2 : 2 ≤ g := by
      by_contra! h
      rw [show g = 0 by omega, zero_mul] at hk
      omega
    have hlt : k < y := by nlinarith only [hk, hpos, hg2]
    obtain ⟨t, ht, hc⟩ := pickZ s k hpos.le (by omega)
    apply hzero t ht (card_pos.mp (by omega)) (by omega)
    have hd := Finset.dvd_sum (s := t) (f := fun i => a i - x) (fun i hi => hx i (ht hi))
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc] at hd
    have hxk : y ∣ k*x := ⟨l, by rw [hl, hk]; ring⟩
    simpa only [sub_add_cancel] using dvd_add hd hxk
  refine ⟨y.gcdA x, y.gcdB x, ?_⟩
  rw [mul_comm _ y, mul_comm _ x, ← Int.gcd_eq_gcd_ab]
  exact hg1

theorem matchDivisible {κ : Type} {u : Finset κ} {b : κ → ℤ} {P E m : ℤ}
    (hp : P = m * u.card + E) (he : 0 < E) (hm : 0 < m)
    (hn : 3*E ≤ (u.card:ℤ)) (hb : ∀ j ∈ u, 0 < b j)
    (hs : (∑ j ∈ u, b j) = P) (hd : ∀ j ∈ u, m ∣ b j)
    (v : ℤ) (hv : 0 ≤ v) (hle : v ≤ P) (hdv : m ∣ v) :
    ∃ Y ⊆ u, (∑ j ∈ Y, b j) = v := by
  let V := u.filter (fun j => b j = m)
  have hcount : E ≤ 2*(V.card : ℤ) - u.card := by
    have hsum : (∑ j ∈ u, if ¬ b j = m then (1 : ℤ) else 0) ≤
        ∑ j ∈ u, (b j - m) := by
      apply sum_le_sum
      intro j hj
      have hmin := Int.le_of_dvd (hb j hj) (hd j hj)
      split <;> omega
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, sum_sub_distrib,
      hs, sum_const, nsmul_eq_mul, mul_comm _ m] at hsum
    have hcard := card_filter_add_card_filter_not (s := u) (fun j => b j = m)
    unfold V
    omega
  have hmass : P ≤ 2 * (m * (V.card : ℤ)) := by
    have hmul := mul_le_mul_of_nonneg_left hcount hm.le
    have hbase := mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) he.le
    nlinarith only [hmul, hbase, hp]
  have small (w : ℤ) (hw : 0 ≤ w) (hw' : 2*w ≤ P) (hdw : m ∣ w) :
      ∃ Y ⊆ u, (∑ j ∈ Y, b j) = w := by
    obtain ⟨q, hq⟩ := hdw
    have hq0 : 0 ≤ q := by
      by_contra! hneg
      have := mul_neg_of_pos_of_neg hm hneg
      omega
    have hq1 : q ≤ (V.card : ℤ) := by
      apply le_of_mul_le_mul_left _ hm
      omega
    obtain ⟨Y, hY, hc⟩ := pickZ V q hq0 hq1
    have hs' : (∑ j ∈ Y, b j) = (Y.card : ℤ) * m :=
      uniformSum (fun j hj => (mem_filter.mp (hY hj)).2)
    exact ⟨Y, hY.trans (filter_subset _ _), by rw [hs', hc, hq, mul_comm]⟩
  by_cases h : 2 * v ≤ P
  · exact small v hv h hdv
  have hdp : m ∣ P := hs ▸ Finset.dvd_sum hd
  obtain ⟨Y, hY, hy⟩ := small (P-v) (by omega) (by omega) (dvd_sub hdp hdv)
  have ht := sum_sdiff (f := b) hY
  rw [hs, hy] at ht
  exact ⟨u \ Y, sdiff_subset, by omega⟩

theorem divisible {ι κ : Type} {s : Finset ι} {u : Finset κ}
    {a : ι → ℤ} {b : κ → ℤ} {P E : ℤ}
    (hp : P = (s.card:ℤ)*u.card + E) (he : 0 < E) :
    3*E ≤ (u.card:ℤ) → (∀ i ∈ s, 0 < a i) → (∀ j ∈ u, 0 < b j) →
    (∑ i ∈ s, a i) = P → (∑ j ∈ u, b j) = P → (∀ k ∈ u, (s.card:ℤ) ∣ b k) →
    (Irr s u a b P ↔ ∃ x : ℤ, IsCoprime (s.card:ℤ) x ∧ ∀ i ∈ s, (s.card:ℤ) ∣ a i-x) := by
  intro hn ha hb hs hu hd
  have hP : 0 < P := by
    rw [hp]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by omega) (by omega)) he
  have hm : 0 < (s.card : ℤ) := by
    by_contra! hle
    have hz := card_eq_zero.mp (show s.card = 0 by omega)
    rw [hz, sum_empty] at hs
    omega
  constructor
  · intro h
    apply residues hm (by omega)
    intro X hX hne hsmall hdv
    have hpos := sum_pos (fun i hi => ha i (hX hi)) hne
    have hle : (∑ i ∈ X, a i) ≤ P := by
      rw [← hs]
      exact sum_le_sum_of_subset_of_nonneg hX (fun i hi _ => (ha i hi).le)
    obtain ⟨Y, hY, hy⟩ := matchDivisible hp he hm hn hb hu hd _ hpos.le hle hdv
    rcases h.2.2.2.2.2 _ hX _ hY hy.symm with h₀ | h₁
    · exact hne.ne_empty h₀.1
    · rw [h₁.1] at hsmall
      omega
  · rintro ⟨x, hcop, hx⟩
    refine ⟨hP, ha, hb, hs, hu, ?_⟩
    intro X hX Y hY hsum
    have hdx := Finset.dvd_sum (s := X) (f := fun i => a i - x) (fun i hi => hx i (hX hi))
    have hdy := Finset.dvd_sum (s := Y) (f := b) (fun j hj => hd j (hY hj))
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hsum] at hdx
    have hdcard : (s.card : ℤ) ∣ X.card := by
      apply hcop.dvd_of_dvd_mul_right
      simpa only [sub_sub_cancel] using dvd_sub hdy hdx
    by_cases hlt : X.card < s.card
    · have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hdcard
      have heX := card_eq_zero.mp (show X.card = 0 by omega)
      refine Or.inl ⟨heX, ?_⟩
      rw [heX, sum_empty] at hsum
      by_contra hne
      exact (sum_pos (fun j hj => hb j (hY hj)) (nonempty_iff_ne_empty.mpr hne)).ne hsum
    · have hfX := eq_of_subset_of_card_le hX (le_of_not_gt hlt)
      refine Or.inr ⟨hfX, hY.antisymm ?_⟩
      rw [hfX, hs] at hsum
      by_contra hnY
      have hpos := sum_pos (fun j hj => hb j (mem_sdiff.mp hj).1) (sdiff_nonempty.mpr hnY)
      have hleft := sum_sdiff (f := b) hY
      rw [hu, ← hsum] at hleft
      omega

end LPRes
namespace LPGrid
open Finset
open scoped Classical
def Pairs (I : Type) (a : I → ℤ) (s : Finset I) (xs : List (ℤ × ℤ)) :=
  ∀ R : Finset I → List (ℤ × ℤ) → Prop, (∀ S, R S []) →
    (∀ S zs i j, R S zs → i ∉ S → j ∉ insert i S → a i < a j →
      R (insert j (insert i S)) ((a i,a j) :: zs)) → R s xs

structure Path {I : Type} (s : Finset I) (a : I → ℤ) (xs : List (ℤ × ℤ))
    (l d : I → ℤ) : Prop where
  bound : ∀ i ∈ s, 0 ≤ l i ∧ l i + a i ≤ (∑ k ∈ s, a k) ∧ 0 ≤ d i ∧ d i < a i
  sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l i + a i ≤ l j ∨ l j + a j ≤ l i
  diff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y : ℤ,
    (x = 0 ∨ x = d i) → (y = 0 ∨ y = d j) → l i+x < l j+y →
    ∃ X ⊆ s, (∑ k ∈ X, a k) = (l j+y)-(l i+x)
  tally : ∀ f : ℤ × ℤ → ℕ, (∑ i ∈ s, if 0 < d i then f (a i-d i,a i) else 0) = (xs.map f).sum


def Built {I : Type} (s : Finset I) (a : I → ℤ) (xs : List (ℤ × ℤ)) : Prop :=
  ∃ l d : I → ℤ, Path s a xs l d ∧
    ∀ i ∈ s, ∀ x : ℤ, (x = 0 ∨ x = d i) →
      ∃ X ⊆ s, (∑ k ∈ X, a k) = (∑ k ∈ s, a k) - (l i + x)

theorem Built.join {I : Type} {s t : Finset I} {a : I → ℤ} {xs ys : List (ℤ × ℤ)}
    (hs : Built s a xs) (ht : Built t a ys) (hd : Disjoint s t) :
    Built (s ∪ t) a (ys ++ xs) := by
  obtain ⟨l, d, h, htail⟩ := hs
  obtain ⟨m, e, g, gtail⟩ := ht
  let T := ∑ k ∈ s, a k
  have hT : 0 ≤ T := sum_nonneg fun i hi => by
    have := h.bound i hi
    omega
  have hu : 0 ≤ ∑ k ∈ t, a k := sum_nonneg fun j hj => by
    have := g.bound j hj
    omega
  let L := fun i => if i ∈ s then l i else T + m i
  let D := fun i => if i ∈ s then d i else e i
  have ls (i : I) (hi : i ∈ s) : L i = l i := ite_eq_left hi
  have ds (i : I) (hi : i ∈ s) : D i = d i := ite_eq_left hi
  have lt (i : I) (hi : i ∈ t) : L i = T + m i :=
    ite_eq_right (fun h' => disjoint_left.mp hd h' hi)
  have dt (i : I) (hi : i ∈ t) : D i = e i :=
    ite_eq_right (fun h' => disjoint_left.mp hd h' hi)
  have sub : s ⊆ s ∪ t := subset_union_left
  have sub' : t ⊆ s ∪ t := subset_union_right
  refine ⟨L, D, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [sum_union hd]
    rcases mem_union.mp hi with hi | hi
    · rw [ls i hi, ds i hi]
      have := h.bound i hi
      omega
    · rw [lt i hi, dt i hi]
      have := g.bound i hi
      omega
  · intro i hi j hj hij
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · rw [ls i hi, ls j hj]
      exact h.sep i hi j hj hij
    · rw [ls i hi, lt j hj]
      have := h.bound i hi
      have := g.bound j hj
      omega
    · rw [lt i hi, ls j hj]
      have := g.bound i hi
      have := h.bound j hj
      omega
    · rw [lt i hi, lt j hj]
      have := g.sep i hi j hj hij
      omega
  · intro i hi j hj hij x y hx hy hlt
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · rw [ls i hi, ls j hj] at hlt ⊢
      rw [ds i hi] at hx
      rw [ds j hj] at hy
      obtain ⟨X, hX, hsum⟩ := h.diff i hi j hj hij x y hx hy hlt
      exact ⟨X, Subset.trans hX sub, hsum⟩
    · rw [ls i hi, lt j hj]
      rw [ds i hi] at hx
      rw [dt j hj] at hy
      obtain ⟨X, hX, hsum⟩ := htail i hi x hx
      obtain ⟨Y, hY, hsum'⟩ := gtail j hj y hy
      have hyt : t \ Y ⊆ t := sdiff_subset
      refine ⟨X ∪ (t \ Y), union_subset_union hX hyt, ?_⟩
      rw [sum_union (Disjoint.mono hX hyt hd)]
      have := sum_sdiff hY (f := a)
      omega
    · rw [lt i hi, ls j hj] at hlt
      rw [dt i hi] at hx
      rw [ds j hj] at hy
      have := g.bound i hi
      have := h.bound j hj
      omega
    · rw [lt i hi, lt j hj] at hlt ⊢
      rw [dt i hi] at hx
      rw [dt j hj] at hy
      obtain ⟨X, hX, hsum⟩ := g.diff i hi j hj hij x y hx hy (by omega)
      exact ⟨X, Subset.trans hX sub', by omega⟩
  · intro f
    rw [sum_union hd, List.map_append, List.sum_append, ← g.tally f, ← h.tally f, add_comm]
    congr 1
    · exact sum_congr rfl (fun i hi => by rw [dt i hi])
    · exact sum_congr rfl (fun i hi => by rw [ds i hi])
  · intro i hi x hx
    rw [sum_union hd]
    rcases mem_union.mp hi with hi | hi
    · rw [ls i hi]
      rw [ds i hi] at hx
      obtain ⟨X, hX, hsum⟩ := htail i hi x hx
      refine ⟨X ∪ t, union_subset_union hX (Subset.refl t), ?_⟩
      rw [sum_union (Disjoint.mono_left hX hd)]
      omega
    · rw [lt i hi]
      rw [dt i hi] at hx
      obtain ⟨X, hX, hsum⟩ := gtail i hi x hx
      exact ⟨X, Subset.trans hX sub', by omega⟩

theorem Built.single {I : Type} (a : I → ℤ) (i : I) (hi : 0 < a i) :
    Built {i} a [] := by
  refine ⟨fun _ => 0, fun _ => 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa using hi
  · simp
  · simp
  · simp
  · intro j hj x hx
    obtain rfl := mem_singleton.mp hj
    refine ⟨{j}, Subset.refl _, ?_⟩
    simp at hx
    simp [hx]

theorem Built.double {I : Type} (a : I → ℤ) (i j : I) (hi : 0 < a i) (hij : a i < a j) :
    Built {j,i} a [(a i,a j)] := by
  have hne : j ≠ i := fun e => hij.ne (congrArg a e.symm)
  let l := fun z => if z = j then a i else 0
  let d := fun z => if z = j then a j - a i else 0
  have li : l i = 0 := ite_eq_right hne.symm
  have lj : l j = a i := ite_eq_left rfl
  have di : d i = 0 := ite_eq_right hne.symm
  have dj : d j = a j - a i := ite_eq_left rfl
  have total : (∑ z ∈ ({j,i} : Finset I), a z) = a j + a i := by simp [hne]
  have si : ({i} : Finset I) ⊆ {j,i} := by simp
  have sj : ({j} : Finset I) ⊆ {j,i} := by simp
  refine ⟨l, d, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    rw [total]
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with h | h <;> subst z <;> omega
  · intro z hz w hw hzw
    simp only [mem_insert, mem_singleton] at hz hw
    rcases hz with h | h <;> subst z <;> rcases hw with h | h <;> subst w
    · exact (hzw rfl).elim
    · omega
    · omega
    · exact (hzw rfl).elim
  · intro z hz w hw hzw x y hx hy hlt
    simp only [mem_insert, mem_singleton] at hz hw
    rcases hz with h | h <;> subst z <;> rcases hw with h | h <;> subst w
    · exact (hzw rfl).elim
    · omega
    · rcases hy with hy | hy
      · exact ⟨{i}, si, by rw [sum_singleton]; omega⟩
      · exact ⟨{j}, sj, by rw [sum_singleton]; omega⟩
    · exact (hzw rfl).elim
  · intro f
    simp [hne, di, dj, hij]
  · intro z hz x hx
    rw [total]
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with h | h <;> subst z
    · rcases hx with hx | hx
      · exact ⟨{j}, sj, by rw [sum_singleton]; omega⟩
      · exact ⟨{i}, si, by rw [sum_singleton]; omega⟩
    · exact ⟨{j,i}, Subset.refl _, by rw [total]; omega⟩

theorem build {I : Type} (s : Finset I) (a : I → ℤ) (xs : List (ℤ × ℤ))
    (ha : ∀ i ∈ s, 0 < a i) (hx : Pairs I a s xs) : ∃ l d : I → ℤ, Path s a xs l d := by
  let R := fun S zs => (∀ z ∈ S, 0 < a z) → Built S a zs
  have base (S : Finset I) : R S [] := by
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => 0, fun _ => 0, ⟨by simp, by simp, by simp, by simp⟩, by simp⟩
    | @insert i S hi ih =>
      intro h
      have hS : Built S a [] := ih (fun z hz => h z (mem_insert_of_mem hz))
      have hI := Built.single a i (h i (mem_insert_self _ _))
      have hd : Disjoint S {i} := disjoint_singleton_right.mpr hi
      simpa using hS.join hI hd
  have step (S : Finset I) (zs : List (ℤ × ℤ)) (i j : I) (h : R S zs)
      (hi : i ∉ S) (hj : j ∉ insert i S) (hij : a i < a j) :
      R (insert j (insert i S)) ((a i,a j) :: zs) := by
    intro hpos
    have hS : Built S a zs := h (fun z hz => hpos z (mem_insert_of_mem (mem_insert_of_mem hz)))
    have hIJ := Built.double a i j (hpos i (mem_insert_of_mem (mem_insert_self _ _))) hij
    have hd : Disjoint S {j,i} := by
      rw [disjoint_insert_right, disjoint_singleton_right]
      exact ⟨fun h' => hj (mem_insert_of_mem h'), hi⟩
    simpa using hS.join hIJ hd
  obtain ⟨l, d, path, _⟩ := hx R base step ha
  exact ⟨l, d, path⟩


variable {I J : Type} {s : Finset I} {u : Finset J} {a l d : I → ℤ} {b m e : J → ℤ}
  {xs ys : List (ℤ × ℤ)} {P : ℤ}

def bonus (p : Prop) [Decidable p] (z : ℤ) : Finset ℤ := if p then {z} else ∅

theorem mem_bonus (p : Prop) [Decidable p] (v z : ℤ) : v ∈ bonus p z ↔ p ∧ v = z := by
  by_cases h : p <;> simp [bonus,h]

theorem nbonus (p : Prop) [Decidable p] (z : ℤ) : (bonus p z).card = if p then 1 else 0 := by
  by_cases h : p <;> simp [bonus,h]

def hit1 (d b : ℤ) : ℕ := if 0 < d ∧ d < b then 1 else 0

def bump (v w : ℤ × ℤ) : ℕ :=
  if 0 < v.2-v.1 ∧ 0 < w.2-w.1 ∧ v.2-v.1 < w.1 ∧ w.2-w.1 < v.1 then 1 else 0

def twin (v w : ℤ × ℤ) : ℕ :=
  if 0 < v.2-v.1 ∧ v.2-v.1 = w.2-w.1 then 1 else 0

def paired (d e : ℤ) : ℕ := if 0 < d ∧ 0 < e then 1 else 0

def marks (a b d e : ℤ) : Finset ℤ :=
  {0} ∪ bonus (0 < d ∧ d < b) d ∪ bonus (0 < e ∧ e < a ∧ d ≠ e) e ∪
    bonus (0 < d ∧ 0 < e ∧ d < b-e ∧ e < a-d) (d+e)

theorem marksShape {a b d e v : ℤ} (hd : 0 ≤ d) (ha : d < a) (he : 0 ≤ e) (hb : e < b)
    (hv : v ∈ marks a b d e) :
    (0 ≤ v ∧ v < a ∧ v < b) ∧
    ∃ x y, (x = 0 ∨ x = d) ∧ (y = 0 ∨ y = e) ∧ v = x+y := by
  simp only [marks,mem_union,mem_singleton,mem_bonus] at hv
  rcases hv with ((rfl|⟨h,rfl⟩)|⟨h,rfl⟩)|⟨h,rfl⟩
  · exact ⟨by omega,0,0,by simp⟩
  · exact ⟨by omega,v,0,by simp⟩
  · exact ⟨by omega,0,v,by simp⟩
  · exact ⟨by omega,d,e,by simp⟩

theorem marksCount {a b d e : ℤ} (ha : d < a) (hb : e < b) :
    1 + paired d e ≤ (marks a b d e).card ∧
    1 + hit1 d b + hit1 e a + bump (a-d,a) (b-e,b) =
      (marks a b d e).card + twin (a-d,a) (b-e,b) := by
  have more (S : Finset ℤ) (p : Prop) [Decidable p] (z : ℤ) (h : p → z ∉ S) :
      (S ∪ bonus p z).card = S.card + if p then 1 else 0 := by
    rw [card_union_of_disjoint, nbonus]
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨hp,rfl⟩ := (mem_bonus _ _ _).mp hj
    exact h hp hi
  unfold marks
  rw [more,more,more,card_singleton]
  · simp only [hit1,paired,bump,twin,sub_sub_cancel]
    constructor
    · by_cases h : 0 < d ∧ 0 < e
      · rw [ite_eq_left h]
        by_cases g : d < b
        · rw [ite_eq_left (show 0 < d ∧ d < b from ⟨h.1,g⟩)]; omega
        · rw [ite_eq_left (show 0 < e ∧ e < a ∧ d ≠ e by omega)]; omega
      · rw [ite_eq_right h]; omega
    · have hg : (if 0 < e ∧ e < a then 1 else 0 : ℕ) =
          (if 0 < e ∧ e < a ∧ d ≠ e then 1 else 0) + (if 0 < d ∧ d = e then 1 else 0) := by
        split_ifs <;> omega
      rw [hg]
      omega
  all_goals
    simp only [mem_union,mem_bonus,mem_singleton]
    intro hh
    omega



theorem wrap {r q : ℤ} (hr : 0 ≤ r) (hr' : r < P+P)
    (hq : 0 ≤ q) (hq' : q < P+P) (he : r % P = q % P) :
    r = q ∨ r+P = q ∨ q+P = r := by
  have val (t : ℤ) (h : 0 ≤ t) (h' : t < P+P) :
      t % P = t ∨ t % P = t-P := by
    by_cases hv : t < P
    · exact .inl (Int.emod_eq_of_lt h hv)
    right
    have hx : (t-P+P) % P = (t-P) % P := by rw [Int.add_emod]; simp
    rw [sub_add_cancel] at hx
    rw [hx, Int.emod_eq_of_lt (by omega) (by omega)]
  have := val r hr hr'
  have := val q hq hq'
  omega

theorem separate (h : LPRes.Irr s u a b P)
    (x y w z : ℤ) (hx : 0 ≤ x ∧ x < P) (hy : 0 ≤ y ∧ y < P)
    (hw : 0 ≤ w ∧ w < P) (hz : 0 ≤ z ∧ z < P)
    (hlt : x < w) (hn : y ≠ z)
    (ax : ∃ X ⊆ s, (∑ k ∈ X,a k) = w-x)
    (ay : y < z → ∃ Y ⊆ u, (∑ k ∈ Y,b k) = z-y)
    (az : z < y → ∃ Y ⊆ u, (∑ k ∈ Y,b k) = y-z)
    (eq : x + y = w + z ∨ x + y + P = w + z ∨ w + z + P = x + y) : False := by
  apply h.avoid (by omega) (by omega) ax
  rcases lt_or_gt_of_ne hn with he|he
  · obtain ⟨Y,hY,hy'⟩ := ay he
    have hsum := sum_sdiff (f := b) hY
    rw [h.2.2.2.2.1] at hsum
    exact ⟨u \ Y,sdiff_subset,by omega⟩
  · rw [show w-x = y-z by omega]
    exact az he

theorem Path.distinct (p : Path s a xs l d) {i i' : I} (hi : i ∈ s) (hi' : i' ∈ s)
    (hne : i ≠ i') {v v' : ℤ} (hv : 0 ≤ v ∧ v < a i)
    (hv' : 0 ≤ v' ∧ v' < a i') : l i+v ≠ l i'+v' := by
  have := p.sep _ hi _ hi' hne
  omega

theorem Path.inside (p : Path s a xs l d) {i : I} (hi : i ∈ s) {v : ℤ}
    (hv : v = 0 ∨ v = d i) : 0 ≤ v ∧ v < a i := by
  have := p.bound _ hi
  omega

theorem unique (h : LPRes.Irr s u a b P) (p : Path s a xs l d) (q : Path u b ys m e)
    {i i' : I} {j j' : J} {v v' : ℤ} (hi : i ∈ s) (hi' : i' ∈ s)
    (hj : j ∈ u) (hj' : j' ∈ u)
    (hv : v ∈ marks (a i) (b j) (d i) (e j))
    (hv' : v' ∈ marks (a i') (b j') (d i') (e j'))
    (eq : (l i + m j + v) % P = (l i' + m j' + v') % P) :
    i = i' ∧ j = j' ∧ v = v' := by
  have pa (r) (hr : r ∈ s) := p.bound r hr
  have qb (t) (ht : t ∈ u) := q.bound t ht
  obtain ⟨il,iu,id0,id1⟩ := pa i hi
  obtain ⟨il',iu',id0',id1'⟩ := pa i' hi'
  obtain ⟨jl,ju,je0,je1⟩ := qb j hj
  obtain ⟨jl',ju',je0',je1'⟩ := qb j' hj'
  rw [h.2.2.2.1] at iu iu'
  rw [h.2.2.2.2.1] at ju ju'
  obtain ⟨⟨v0,va,vb⟩,x,y,hx,hy,ve⟩ := marksShape id0 id1 je0 je1 hv
  obtain ⟨⟨v0',va',vb'⟩,w,z,hw,hz,ve'⟩ := marksShape id0' id1' je0' je1' hv'
  have eq' := wrap (by omega) (by omega) (by omega) (by omega) eq
  by_cases aeq : i = i'
  · subst i'
    have beq : j = j' := by
      by_contra hn
      have := q.distinct hj hj' hn ⟨v0,vb⟩ ⟨v0',vb'⟩
      omega
    subst j'
    exact ⟨rfl,rfl,by omega⟩
  by_cases beq : j = j'
  · subst j'
    have := p.distinct hi hi' aeq ⟨v0,va⟩ ⟨v0',va'⟩
    omega
  have h1 := p.inside hi hx
  have h2 := p.inside hi' hw
  have h3 := q.inside hj hy
  have h4 := q.inside hj' hz
  have ne := q.distinct hj hj' beq h3 h4
  have byz := q.diff j hj j' hj' beq y z hy hz
  have bzy := q.diff j' hj' j hj (Ne.symm beq) z y hz hy
  exfalso
  rcases lt_or_gt_of_ne (p.distinct hi hi' aeq h1 h2) with he|he
  · apply separate h (l i+x) (m j+y) (l i'+w) (m j'+z) _ _ _ _ he ne
      (p.diff _ hi _ hi' aeq _ _ hx hw he) byz bzy <;> clear byz bzy <;> omega
  · apply separate h (l i'+w) (m j'+z) (l i+x) (m j+y) _ _ _ _ he ne.symm
      (p.diff _ hi' _ hi (Ne.symm aeq) _ _ hw hx he) bzy byz <;> clear byz bzy <;> omega



theorem pack (h : LPRes.Irr s u a b P) (p : Path s a xs l d) (q : Path u b ys m e) :
    (∑ i ∈ s, ∑ j ∈ u, (marks (a i) (b j) (d i) (e j)).card) ≤ P.toNat := by
  let W := fun z : I × J => marks (a z.1) (b z.2) (d z.1) (e z.2)
  let t := (s ×ˢ u).sigma (fun z => W z)
  let φ := fun z : (_ : I × J) × ℤ => (l z.1.1 + m z.1.2 + z.2) % P
  have map : Set.MapsTo φ ↑t ↑(Ico 0 P) :=
    fun z _ => mem_Ico.mpr ⟨Int.emod_nonneg _ h.1.ne',Int.emod_lt_of_pos _ h.1⟩
  have inj : Set.InjOn φ ↑t := by
    rintro ⟨⟨i,j⟩,v⟩ hv ⟨⟨i',j'⟩,v'⟩ hv' eq
    obtain ⟨ha,hv⟩ := mem_sigma.mp hv
    obtain ⟨hb,hv'⟩ := mem_sigma.mp hv'
    obtain ⟨hi,hj⟩ := mem_product.mp ha
    obtain ⟨hi',hj'⟩ := mem_product.mp hb
    obtain ⟨h1,h2,h3⟩ := unique h p q (i:=i) (j:=j) (i':=i') (j':=j') (v:=v) (v':=v')
      hi hi' hj hj' hv hv' eq
    subst i' j' v'
    rfl
  have le := card_le_card_of_injOn φ map inj
  unfold t at le
  rw [card_sigma,sum_product,Int.card_Ico,sub_zero] at le
  exact le

def hits (u : Finset J) (b : J → ℤ) (xs : List (ℤ × ℤ)) :=
  ((xs.map (fun x => x.2 - x.1)).map (fun d => (u.filter fun i => d < b i).card)).sum

def charge (xs ys : List (ℤ × ℤ)) (w : (ℤ × ℤ) → (ℤ × ℤ) → ℕ) :=
  (xs.map fun x => (ys.map (w x)).sum).sum

theorem hitTotal (p : Path s a xs l d) (u : Finset J) (b : J → ℤ) :
    (∑ i ∈ s, ∑ j ∈ u, hit1 (d i) (b j)) = hits u b xs := by
  unfold hits
  rw [List.map_map,← p.tally]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : 0 < d i
  · simp only [Function.comp_apply,sub_sub_cancel,h,ite_true,card_filter,hit1,true_and]
  · simp [hit1,h]

theorem pairTotal (p : Path s a xs l d) (q : Path u b ys m e)
    (w : (ℤ × ℤ) → (ℤ × ℤ) → ℕ) :
    (∑ i ∈ s, ∑ j ∈ u, if 0 < d i then
       if 0 < e j then w (a i-d i,a i) (b j-e j,b j) else 0 else 0) = charge xs ys w := by
  unfold charge
  rw [← p.tally]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : 0 < d i
  · simp only [h,ite_true]
    exact q.tally _
  · simp [h]

theorem sizeTotal (p : Path s a xs l d) (q : Path u b ys m e) :
    (∑ i ∈ s, ∑ j ∈ u, paired (d i) (e j)) = xs.length * ys.length := by
  rw [show xs.length * ys.length = charge xs ys (fun _ _ => 1) from ?_,← pairTotal p q]
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [paired]
    split_ifs <;> omega
  simp [charge]



theorem account (h : LPRes.Irr s u a b P) (p : Path s a xs l d) (q : Path u b ys m e) :
    (s.card:ℤ)*u.card + (xs.length:ℤ)*ys.length ≤ P ∧
    (s.card:ℤ)*u.card + (hits u b xs:ℤ) + (hits s a ys:ℤ) + (charge xs ys bump:ℤ) ≤
       P + (charge xs ys twin:ℤ) := by
  let X := fun i => (a i-d i,a i)
  let Y := fun j => (b j-e j,b j)
  have ub := pack h p q
  have hp := h.1
  have mc (i) (hi : i ∈ s) (j) (hj : j ∈ u) :=
    marksCount (p.bound i hi).2.2.2 (q.bound j hj).2.2.2
  have lim : (∑ i ∈ s, ∑ j ∈ u, (1 + paired (d i) (e j))) ≤ P.toNat :=
    (sum_le_sum fun i hi => sum_le_sum fun j hj => (mc i hi j hj).1).trans ub
  simp only [sum_add_distrib, sum_const, smul_eq_mul,mul_one,sizeTotal p q] at lim
  have h1 : (∑ i ∈ s, ∑ j ∈ u, bump (X i) (Y j)) = charge xs ys bump := by
    rw [← pairTotal p q]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [X,Y,bump,sub_sub_cancel]
    split_ifs <;> omega
  have h2 : (∑ i ∈ s, ∑ j ∈ u, twin (X i) (Y j)) = charge xs ys twin := by
    rw [← pairTotal p q]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [X,Y,twin,sub_sub_cancel]
    split_ifs <;> omega
  have h3 : (∑ i ∈ s, ∑ j ∈ u, hit1 (e j) (a i)) = hits s a ys := by
    rw [sum_comm,hitTotal q]
  have eq : (∑ i ∈ s, ∑ j ∈ u, (1 + hit1 (d i) (b j) + hit1 (e j) (a i) + bump (X i) (Y j))) =
      ∑ i ∈ s, ∑ j ∈ u, ((marks (a i) (b j) (d i) (e j)).card + twin (X i) (Y j)) := by
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => (mc i hi j hj).2
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,hitTotal p,h3,h1,h2] at eq
  have h4 : s.card*u.card+hits u b xs+hits s a ys+charge xs ys bump ≤ P.toNat+charge xs ys twin := by
    omega
  have h5 : s.card*u.card+xs.length*ys.length ≤ P.toNat := lim
  have p' : (P.toNat:ℤ) = P := by omega
  constructor
  · rw [← p']
    exact_mod_cast h5
  · rw [← p']
    exact_mod_cast h4


end LPGrid

namespace LPRes
open Finset
open scoped Classical

theorem modePairExtend {ι : Type} {s : Finset ι} {a : ι → ℤ} {xs : List (ℤ × ℤ)}
    {i j : ι} (hx : LPGrid.Pairs ι a s xs) (hi : i ∉ s) (hj : j ∉ insert i s)
    (hij : a i ≠ a j) :
    ∃ ys, LPGrid.Pairs ι a (insert j (insert i s)) ys ∧ ys.length = xs.length+1 := by
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨(a i,a j)::xs, fun R base step => step s xs i j (hx R base step) hi hj h, rfl⟩
  · rw [insert_comm]
    have hjs : j ∉ s := fun h' => hj (mem_insert_of_mem h')
    have his : i ∉ insert j s := by
      rw [mem_insert]
      exact fun e => e.elim (fun h' => hij (congrArg a h')) hi
    exact ⟨(a j,a i)::xs, fun R base step => step s xs j i (hx R base step) hjs his h, rfl⟩

theorem greedyPairs {ι : Type} (a : ι → ℤ) (s : Finset ι) (x : ℤ) :
    ∃ xs, LPGrid.Pairs ι a s xs ∧ (∃ z : ℤ, (s.filter fun i => a i ≠ z).card ≤ 2*xs.length) ∧
      (2*(s.filter fun i => a i ≠ x).card ≤ s.card →
        (s.filter fun i => a i ≠ x).card ≤ xs.length) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hne : s.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hne]
      exact ⟨[], fun _ base _ => base _, ⟨x, by simp⟩, by simp⟩
    obtain ⟨i, hi, hip⟩ : ∃ i ∈ s, a i = x ∨ ∀ k ∈ s, a k ≠ x := by
      by_cases h : ∃ i ∈ s, a i = x
      · obtain ⟨i, hi, h⟩ := h
        exact ⟨i, hi, Or.inl h⟩
      · obtain ⟨i, hi⟩ := hne
        exact ⟨i, hi, Or.inr (fun k hk e => h ⟨k, hk, e⟩)⟩
    have pivot (h : 2*(s.filter fun i => a i ≠ x).card ≤ s.card) : a i = x := by
      rcases hip with h'|h'
      · exact h'
      · rw [filter_true_of_mem h'] at h
        have := card_pos.mpr hne
        omega
    by_cases hj' : ∃ j ∈ s, a i ≠ a j
    case neg =>
      have hal (k : ι) (hk : k ∈ s) : a k = a i := by
        exact Eq.symm (by_contra fun h => hj' ⟨k, hk, h⟩)
      have emp : (s.filter fun k => a k ≠ a i) = ∅ := by
        exact filter_eq_empty_iff.mpr (fun k hk h => h (hal k hk))
      refine ⟨[], fun _ base _ => base _, ⟨a i, by simp [emp]⟩, ?_⟩
      intro h
      rw [← pivot h, emp]
      simp
    obtain ⟨j, hj, hij⟩ := hj'
    have hneij : i ≠ j := fun h => hij (congrArg a h)
    let t := (s.erase j).erase i
    have hi' : i ∈ s.erase j := mem_erase.mpr ⟨hneij, hi⟩
    have hit : i ∉ t := notMem_erase _ _
    have hti : insert i t = s.erase j := insert_erase hi'
    have hjt : j ∉ insert i t := by rw [hti]; exact notMem_erase _ _
    have hs : insert j (insert i t) = s := by rw [hti, insert_erase hj]
    have hsub : t ⊂ s := lt_of_le_of_lt (erase_subset _ _) (erase_ssubset hj)
    obtain ⟨xs, hxs, ⟨z, hz⟩, hx⟩ := ih t hsub
    obtain ⟨ys, hys, hy⟩ := modePairExtend hxs hit hjt hij
    rw [hs] at hys
    refine ⟨ys, hys, ⟨z, ?_⟩, ?_⟩
    · have sub : (s.filter fun i => a i ≠ z) ⊆ insert j (insert i (t.filter fun i => a i ≠ z)) := by
        intro k hk
        rw [← hs, mem_filter, mem_insert, mem_insert] at hk
        simp only [mem_insert, mem_filter]
        exact hk.1.imp_right (fun h => h.imp_right (fun ht => ⟨ht, hk.2⟩))
      have sc := card_le_card sub
      have s1 := card_insert_le j (insert i (t.filter fun i => a i ≠ z))
      have s2 := card_insert_le i (t.filter fun i => a i ≠ z)
      omega
    · intro h
      have he := pivot h
      have hjx : a j ≠ x := fun e => hij (he.trans e.symm)
      have hnj : j ∉ t.filter (fun i => a i ≠ x) :=
        fun h' => hjt (mem_insert_of_mem (mem_filter.mp h').1)
      have hsx : (s.filter fun i => a i ≠ x).card = (t.filter fun i => a i ≠ x).card + 1 := by
        rw [← hs, filter_insert, filter_insert, ite_eq_left hjx, ite_eq_right (not_not.mpr he),
          card_insert_of_notMem hnj]
      have hc : s.card = t.card+1+1 := by
        rw [← hs, card_insert_of_notMem hjt, card_insert_of_notMem hit]
      have := hx (by omega)
      omega

theorem modeWitness {ι : Type} (s : Finset ι) (a : ι → ℤ) (x : ℤ) (ha : ∀ i ∈ s, 0 < a i)
    (hm : ∀ i ∈ s, (s.filter fun z => a z ≠ x).card ≤ (s.filter fun z => a z ≠ a i).card) :
    ∃ xs l d, LPGrid.Path s a xs l d ∧
      (s.filter fun i => a i ≠ x).card ≤ 2*xs.length ∧
      (2*(s.filter fun i => a i ≠ x).card ≤ s.card →
        (s.filter fun i => a i ≠ x).card ≤ xs.length) := by
  obtain ⟨xs, hxs, ⟨z, hz⟩, hh⟩ := greedyPairs a s x
  obtain ⟨l, d, hld⟩ := LPGrid.build s a xs ha hxs
  refine ⟨xs, l, d, hld, le_trans ?_ hz, hh⟩
  by_cases he : ∃ i ∈ s, a i = z
  · obtain ⟨i, hi, rfl⟩ := he
    exact hm i hi
  · have hu (i : ι) (hi : i ∈ s) : a i ≠ z := fun e => he ⟨i, hi, e⟩
    rw [filter_true_of_mem hu]
    exact card_filter_le _ _

theorem Irr.modeConstant {ι κ : Type} {s : Finset ι} {u : Finset κ}
    {a : ι → ℤ} {b : κ → ℤ} {P E y : ℤ} {xs : List (ℤ × ℤ)} {l d : ι → ℤ}
    (hi : Irr s u a b P) (hp : P = (s.card:ℤ)*u.card + E) (he : 0 < E)
    (hy : ∀ j ∈ u, b j = y) (p : LPGrid.Path s a xs l d) :
    (xs.length : ℤ) ≤ E + 1 := by
  have hn : 0 < (u.card : ℤ) := by exact_mod_cast card_pos.mpr hi.symm.nonempty
  have hy0 : 0 < y := by
    obtain ⟨j, hj⟩ := hi.symm.nonempty
    exact (hi.2.2.1 j hj).trans_eq (hy j hj)
  have hs := hi.2.2.2.1
  have hu := hi.2.2.2.2.1
  rw [uniformSum hy] at hu
  have hne : (u.card : ℤ) ≤ E :=
    Int.le_of_dvd he ⟨y - s.card, by nlinarith only [hp, hu]⟩
  obtain ⟨m, e, q⟩ := LPGrid.build u b [] hi.2.2.1 (fun _ base _ => base u)
  have hah := (LPGrid.account hi p q).2
  have hzero (w : (ℤ × ℤ) → (ℤ × ℤ) → ℕ) : LPGrid.charge xs [] w = 0 := by
    simp [LPGrid.charge]
  rw [hzero, hzero] at hah
  have hit : (LPGrid.hits u b xs : ℤ) ≤ E := by omega
  let A := s.filter (fun i => y ≤ d i)
  have bound : A.card ≤ u.card := by
    have hle : (A.card:ℤ) * y ≤ P := by
      rw [← hs]
      calc
        _ = ∑ _i ∈ A, y := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ A, a i := sum_le_sum fun i hi' =>
          (mem_filter.mp hi').2.trans (p.bound i (mem_filter.mp hi').1).2.2.2.le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i h _ => (hi.2.1 i h).le)
    have hc := le_of_mul_le_mul_right (hle.trans_eq hu.symm) hy0
    exact_mod_cast hc
  have hb : xs.length * u.card ≤ LPGrid.hits u b xs + A.card * u.card := by
    have hsiz : xs.length * u.card =
        ∑ i ∈ s, if 0 < d i then u.card else 0 := by
      rw [p.tally (fun _ => u.card)]
      simp
    rw [hsiz, ← LPGrid.hitTotal p]
    have ha : A.card = ∑ i ∈ s, if y ≤ d i then 1 else 0 := by
      rw [← card_filter]
    rw [ha, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hd : 0 < d i
    · rw [ite_eq_left hd]
      by_cases hg : y ≤ d i
      · rw [ite_eq_left hg, one_mul]
        omega
      · have hone (j : κ) (hj : j ∈ u) : LPGrid.hit1 (d i) (b j) = 1 := by
          simp [LPGrid.hit1, hy j hj, hd, lt_of_not_ge hg]
        rw [sum_congr rfl hone, sum_const, smul_eq_mul, mul_one]
        omega
    · rw [ite_eq_right hd]
      exact Nat.zero_le _
  have hbn : xs.length * u.card ≤ LPGrid.hits u b xs + u.card * u.card :=
    hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _)
  have hbi : (xs.length:ℤ)*u.card ≤ (LPGrid.hits u b xs:ℤ) + (u.card:ℤ)*u.card := by
    exact_mod_cast hbn
  apply le_of_mul_le_mul_right _ hn
  nlinarith only [hbi, hit, mul_nonneg (show 0 ≤ (u.card:ℤ)-1 by omega) (sub_nonneg.mpr hne)]

theorem Irr.modes {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P E : ℤ}
    (hi : Irr s u a b P) (hp : P = (s.card:ℤ)*u.card + E) (he : 0 < E) :
    ∀ x y : ℤ,
      let l := fun v : ℤ => (s.filter fun i => a i ≠ v).card
      let h := fun v : ℤ => (u.filter fun k => b k ≠ v).card
      ((∃ i ∈ s, a i = x) ∧ ∀ i ∈ s, l x ≤ l (a i)) →
      ((∃ k ∈ u, b k = y) ∧ ∀ k ∈ u, h y ≤ h (b k)) →
      (l x:ℤ)+h y ≤ 2*E+2 ∧
        (2*l x ≤ s.card → 2*h y ≤ u.card → (l x:ℤ)*h y ≤ E) := by
  intro x y l h hx hy
  obtain ⟨xs, L, d, p, hl, hx'⟩ := modeWitness s a x hi.2.1 hx.2
  obtain ⟨ys, M, e, q, hh, hy'⟩ := modeWitness u b y hi.2.2.1 hy.2
  change l x ≤ 2*xs.length at hl
  change h y ≤ 2*ys.length at hh
  have hprod : (xs.length:ℤ)*ys.length ≤ E := by
    have := (LPGrid.account hi p q).1
    omega
  constructor
  · by_cases h₀ : l x = 0
    · have ha (i : ι) (hi' : i ∈ s) : a i = x := by
        by_contra hn
        have hlp : 0 < l x := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi', hn⟩⟩
        omega
      have ht := hi.symm.modeConstant (E := E) (by rw [mul_comm]; exact hp) he ha q
      omega
    by_cases h₁ : h y = 0
    · have hb (j : κ) (hj : j ∈ u) : b j = y := by
        by_contra hn
        have hhp : 0 < h y := card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, hn⟩⟩
        omega
      have ht := hi.modeConstant hp he hb p
      omega
    have hlen : (xs.length:ℤ) + ys.length ≤ E+1 := by
      nlinarith only [hprod, mul_nonneg (show 0 ≤ (xs.length:ℤ)-1 by omega)
        (show 0 ≤ (ys.length:ℤ)-1 by omega)]
    omega
  · intro hxl hyh
    have h1 : (l x:ℤ) ≤ xs.length := by exact_mod_cast hx' hxl
    have h2 : (h y:ℤ) ≤ ys.length := by exact_mod_cast hy' hyh
    exact (mul_le_mul h1 h2 (Int.natCast_nonneg _) (Int.natCast_nonneg _)).trans hprod

end LPRes
namespace LPRes
open Finset
open scoped Classical

theorem Irr.center {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ}
    {P E : ℤ} (hi : Irr s u a b P) (hp : P = (s.card:ℤ)*u.card+E) (he : 0 < E)
    (hm : 2 ≤ s.card) (hn : (3*E+3)*((s.card:ℤ)+E)<u.card) (q : κ → ℤ)
    (hq : (∑ j ∈ u, q j) < (s.card:ℤ))
    (hk : ∀ k ∈ u, 0 ≤ q k ∧ 0 < b k - q k*u.card ∧
      b k-q k*u.card ≤ (s.card:ℤ)-(∑ j ∈ u, q j)+E) :
    ∃ F ⊆ u, (u.card:ℤ) - (2*E+2) ≤ F.card ∧
      ∀ j ∈ F, b j = (s.card:ℤ)-(∑ j ∈ u, q j) := by
  let m := (s.card : ℤ)
  let n := (u.card : ℤ)
  let Q := ∑ j ∈ u, q j
  let r := fun j => b j - q j*n
  have hm' : 2 ≤ m := by omega
  have hE : 1 ≤ E := by omega
  have hmE : 0 ≤ m+E := by omega
  have hQ : 0 ≤ Q := sum_nonneg fun j hj => (hk j hj).1
  have hr (j : κ) (hj : j ∈ u) : 0 < r j ∧ r j ≤ m+E := by
    have hh : 0 < r j ∧ r j ≤ m-Q+E := (hk j hj).2
    omega
  have hspace : (2*E+2)*(m+E) + E < n := by
    change (3*E+3)*(m+E) < n at hn
    nlinarith only [hn, mul_nonneg he.le hmE, hm', he]
  have hsize : m+E + (2*E+2) < n := by
    nlinarith only [hspace, mul_nonneg he.le (show 0 ≤ m+E-1 by omega), hm', he]
  obtain ⟨i, hi', hx⟩ := exists_min_image s
    (fun i => (s.filter fun z => a z ≠ a i).card) hi.nonempty
  obtain ⟨k, hk', hy⟩ := exists_min_image u
    (fun j => (u.filter fun z => b z ≠ b j).card) hi.symm.nonempty
  let y := b k
  let F := u.filter fun j => b j = y
  have hF : F ⊆ u := filter_subset _ _
  have hcount : (u.filter fun j => b j ≠ y).card + F.card = u.card := by
    exact add_comm _ _ |>.trans (card_filter_add_card_filter_not (s := u) (p := fun j => b j = y))
  have hmodal := (hi.modes hp he (a i) y ⟨⟨i, hi', rfl⟩, hx⟩ ⟨⟨k, hk', rfl⟩, hy⟩).1
  change _ + ((u.filter fun j => b j ≠ y).card:ℤ) ≤ 2*E+2 at hmodal
  have hlarge : n - (2*E+2) ≤ (F.card:ℤ) := by omega
  have hhit : ∃ j ∈ F, q j = 0 := by
    by_contra! hbad
    have hlow : (∑ _j ∈ F, (1:ℤ)) ≤ Q := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hF (fun j hj _ => (hk j hj).1))
      exact sum_le_sum fun j hj => by
        have := (hk j (hF hj)).1
        have := hbad j hj
        omega
    rw [sum_const, nsmul_eq_mul, mul_one] at hlow
    omega
  obtain ⟨z, hz, hqz⟩ := hhit
  have hY : 0 < y ∧ y ≤ m+E := by
    have hh := hr z (hF hz)
    simpa only [r, hqz, zero_mul, sub_zero, (mem_filter.mp hz).2] using hh
  have hrF (j : κ) (hj : j ∈ F) : r j = y := by
    have hbj : b j = y := (mem_filter.mp hj).2
    have hqj := (hk j (hF hj)).1
    have hrj : 0 < b j - q j*n := (hr j (hF hj)).1
    by_cases hz' : q j = 0
    · simp [r, hz', hbj]
    · have hge := mul_le_mul_of_nonneg_right (show 1 ≤ q j by omega) (show 0 ≤ n by omega)
      omega
  have hsum : (∑ j ∈ u, r j) = (m-Q)*n + E := by
    unfold r
    rw [sum_sub_distrib, ← sum_mul, hi.2.2.2.2.1, hp]
    change m*n+E-Q*n = (m-Q)*n+E
    ring
  let G := u \ F
  have hg : G ⊆ u := sdiff_subset
  have hgc : (G.card:ℤ) + (F.card:ℤ) = n := by
    unfold G n
    exact_mod_cast card_sdiff_add_card_eq_card hF
  have hsmall : (G.card:ℤ)*(m+E) + E < n := by
    have := mul_le_mul_of_nonneg_right (show (G.card:ℤ) ≤ 2*E+2 by omega) hmE
    omega
  have hLo : 0 ≤ ∑ j ∈ G, r j := sum_nonneg fun j hj => (hr j (hg hj)).1.le
  have hHi : (∑ j ∈ G, r j) ≤ (G.card:ℤ)*(m+E) := by
    have h' : (∑ j ∈ G, r j) ≤ ∑ _j ∈ G, (m+E) :=
      sum_le_sum fun j hj => (hr j (hg hj)).2
    rwa [sum_const, nsmul_eq_mul] at h'
  have heq : (∑ j ∈ G, r j) + (F.card:ℤ)*y = (m-Q)*n+E := by
    rw [← hsum, ← uniformSum hrF]
    exact sum_sdiff hF
  have hyEq : y = m-Q := by
    have hgcy := congrArg (fun z => z*y) hgc
    have hn0 : 0 ≤ n := by omega
    rcases lt_trichotomy y (m-Q) with h|h|h
    · have h1 := mul_le_mul_of_nonneg_right (show y+1 ≤ m-Q by omega) hn0
      nlinarith only [h1, hgcy, heq, hHi, hsmall, he,
        mul_nonneg (Int.natCast_nonneg G.card) hY.1.le]
    · exact h
    · have h1 := mul_le_mul_of_nonneg_right (show m-Q+1 ≤ y by omega) hn0
      have h2 := mul_le_mul_of_nonneg_left hY.2 (Int.natCast_nonneg G.card)
      nlinarith only [h1, h2, hgcy, heq, hLo, hsmall]
  exact ⟨F, hF, hlarge, fun j hj => (mem_filter.mp hj).2.trans hyEq⟩

end LPRes

namespace LPRes
open Finset
variable {ι κ : Type} {s : Finset ι} {u : Finset κ}
  {a : ι → ℤ} {b : κ → ℤ} {P E : ℤ}


theorem Irr.boundSmall (h : Irr s u a b P) (hp : P = (s.card:ℤ)*u.card + E)
    {i : ι} {j : κ} (hi : i ∈ s) (hj : j ∈ u) (ht : a i ≤ b j) :
    a i ≤ (u.card:ℤ)+E := by
  classical
  rcases ht.eq_or_lt with he|hlt
  · have hz := h.2.2.2.2.2 {i} (singleton_subset_iff.mpr hi)
        {j} (singleton_subset_iff.mpr hj) (by simpa using he)
    have hs : s = {i} := (hz.resolve_left (by simp)).1.symm
    have ha := h.2.2.2.1
    rw [hs, sum_singleton] at ha
    rw [hs,card_singleton,Int.natCast_one,one_mul] at hp
    omega
  · have hm := (h.reduce hi hj hlt).mass.1
    have hpos := card_pos.mpr h.nonempty
    rw [card_erase_of_mem hi, Int.natCast_sub hpos, Int.natCast_one] at hm
    linarith

theorem Irr.bigBound (h : Irr s u a b P) (hp : P = (s.card:ℤ)*u.card + E)
    {j : κ} (hj : j ∈ u) (hb : (s.card:ℤ) + E < b j) (i : ι) (hi : i ∈ s) :
    a i < b j ∧ a i ≤ (u.card:ℤ) + E := by
  have ht : a i < b j := lt_of_not_ge fun hg =>
    hb.not_ge (h.symm.boundSmall (by rw [mul_comm]; exact hp) hj hi hg)
  exact ⟨ht, h.boundSmall hp hi hj ht.le⟩

theorem Irr.strip (h : Irr s u a b P) (hp : P = (s.card:ℤ)*u.card + E) :
    ∃ q : κ → ℤ, (∑ k ∈ u, q k) < (s.card:ℤ) ∧ ∀ k ∈ u, 0 ≤ q k ∧
      0 < b k-q k*u.card ∧ b k-q k*u.card ≤ (s.card:ℤ)-(∑ j ∈ u, q j)+E := by
  classical
  induction hs : s.card using Nat.strong_induction_on generalizing s b P E with
  | ind m ih =>
    have hm := card_pos.mpr h.nonempty
    by_cases hall : ∀ j ∈ u, b j ≤ (s.card:ℤ)+E
    · refine ⟨fun _ => 0, by simp; omega, fun k hk => ?_⟩
      simpa [hs] using And.intro (h.2.2.1 k hk) (hall k hk)
    push Not at hall
    obtain ⟨j,hj,hb⟩ := hall
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image a h.nonempty
    have hmin : (u.card:ℤ) ≤ a i := by
      have hl := sum_le_card_nsmul s a _ hmax
      rw [h.2.2.2.1,nsmul_eq_mul] at hl
      exact le_of_not_gt fun ht => (mul_lt_mul_of_pos_left ht
        (show (0:ℤ) < s.card by omega)).not_ge (h.mass.1.trans hl)
    have h' := h.reduce hi hj (h.bigBound hp hj hb i hi).1
    have hc : ((s.erase i).card:ℤ) = (s.card:ℤ)-1 := by
      rw [card_erase_of_mem hi]; omega
    have hp' : P - a i = ((s.erase i).card:ℤ)*u.card + (E+u.card-a i) := by
      rw [hc,hp]; ring
    obtain ⟨q,hq,hk⟩ := ih _ (show (s.erase i).card < m by omega) h' hp' rfl
    let q' := fun k => q k + if k = j then (1:ℤ) else 0
    have qs : (∑ k ∈ u, q' k) = (∑ k ∈ u, q k)+1 := by simp [q',sum_add_distrib,hj]
    refine ⟨q', by omega, fun k hku => ?_⟩
    rw [qs]
    specialize hk k hku
    by_cases hkj : k = j
    · simp only [q',hkj,ite_true,add_mul,one_mul] at hk ⊢
      refine ⟨by omega,by omega,by omega⟩
    · simp only [q',hkj,ite_false,add_zero] at hk ⊢
      exact ⟨hk.1,hk.2.1,by omega⟩


def LongRule (s : Finset ι) (u : Finset κ) (a : ι → ℤ) (b : κ → ℤ)
    (x y : ℤ) (q : κ → ℤ) : Prop :=
  0 < y ∧ IsCoprime y x ∧ (∀ i ∈ s, y ∣ a i-x) ∧ (∀ k ∈ u, y ∣ b k-q k*x) ∧
    (∀ k ∈ u, 0 ≤ q k ∧ ∀ t ⊆ s, (t.card:ℤ) ≤ q k → (∑ i ∈ t, a i) < b k)

variable {x y : ℤ} {q : κ → ℤ}

theorem sum_mod (h : ∀ i ∈ s, y ∣ a i - x) :
    y ∣ (∑ i ∈ s, a i) - s.card * x := by
  have hd := Finset.dvd_sum h
  rwa [sum_sub_distrib,sum_const,nsmul_eq_mul] at hd

theorem LongRule.cover (hr : LongRule s u a b x y q)
    {Y : Finset κ} (hy : Y ⊆ u) (X : Finset ι) (hx : X ⊆ s)
    (hc : (X.card:ℤ) ≤ ∑ k ∈ Y, q k) :
    (∑ i ∈ X, a i) ≤ (∑ j ∈ Y, b j) ∧
      (Y.Nonempty → (∑ i ∈ X, a i) < ∑ j ∈ Y, b j) := by
  classical
  induction Y using Finset.induction_on generalizing X with
  | empty =>
    rw [sum_empty] at hc
    have X0 : X = ∅ := card_eq_zero.mp (by omega)
    simp [X0]
  | @insert k Y hk ih =>
    rw [sum_insert hk] at hc ⊢
    have hy' : Y ⊆ u := (subset_insert _ _).trans hy
    have hq := hr.2.2.2.2 k (hy (mem_insert_self _ _))
    obtain ⟨t,ht,htc⟩ := pickZ X (min (q k) X.card) (by have := hq.1; omega) (min_le_right _ _)
    have hpart := hq.2 t (ht.trans hx) (by omega)
    have htot : 0 ≤ ∑ j ∈ Y, q j := sum_nonneg fun j hj => (hr.2.2.2.2 j (hy' hj)).1
    have hrest := (ih hy' (X \ t) (sdiff_subset.trans hx) (by rw [card_sdiff_of_subset ht]; omega)).1
    have hsum := sum_sdiff (f := a) ht
    constructor <;> omega

theorem LongRule.spare (hr : LongRule s u a b x y q)
    {X : Finset ι} {Y : Finset κ} (hx : X ⊆ s) (hy : Y ⊆ u) (hne : Y.Nonempty)
    (he : (∑ i ∈ X, a i) = ∑ j ∈ Y, b j) :
    (∑ j ∈ Y, q j) + y ≤ (X.card:ℤ) := by
  have hd := sum_mod (s := X) (a := a) (x := x) (y := y) fun i hi => hr.2.2.1 i (hx hi)
  have hd' := Finset.dvd_sum (s := Y) (f := fun j => b j - q j*x)
    (fun j hj => hr.2.2.2.1 j (hy hj))
  rw [sum_sub_distrib,← sum_mul] at hd'
  rw [he] at hd
  have div : y ∣ ((X.card:ℤ) - ∑ j ∈ Y, q j) * x := by
    convert dvd_sub hd' hd using 1
    ring
  have lt : (∑ j ∈ Y,q j) < X.card := lt_of_not_ge fun hl =>
    (hr.cover hy X hx hl).2 hne |>.ne he
  have hh := Int.le_of_dvd (sub_pos.mpr lt) (hr.2.1.dvd_of_dvd_mul_right div)
  omega


theorem LongRule.back (hr : LongRule s u a b x y q) (hc : (∑ j ∈ u, q j)+y = s.card)
    (hp : 0 < P) (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ j ∈ u, 0 < b j)
    (ha' : (∑ i ∈ s, a i) = P) (hb' : (∑ j ∈ u, b j) = P) : Irr s u a b P := by
  classical
  obtain ⟨k,hk⟩ := show u.Nonempty from nonempty_iff_ne_empty.mpr (by
    intro hu
    rw [hu,sum_empty] at hb'
    omega)
  apply Irr.of_omitting k hp ha hb ha' hb'
  intro X hx Y hy hky _ hne he
  have hbig := hr.spare hx hy hne he
  have hn : (u \ Y).Nonempty := ⟨k,mem_sdiff.mpr ⟨hk,hky⟩⟩
  have ht := (hr.cover (Y := u \ Y) sdiff_subset (s \ X) sdiff_subset (by
    have hq := sum_sdiff (f := q) hy
    have := card_le_card hx
    rw [card_sdiff_of_subset hx]
    omega)).2 hn
  have hs := sum_sdiff (f := a) hx
  have hu := sum_sdiff (f := b) hy
  omega

theorem LongRule.exceptOne [DecidableEq ι] {i : ι} (hi : i ∈ s)
    (hr : LongRule (s.erase i) u a b x s.card q)
    (hp : 0 < P) (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ j ∈ u, 0 < b j)
    (ha' : (∑ i ∈ s, a i) = P) (hb' : (∑ j ∈ u, b j) = P) : Irr s u a b P := by
  apply Irr.symm
  apply Irr.of_omitting i hp hb ha hb' ha'
  intro Y hy X hx hix hne _ he
  have hx' : X ⊆ s.erase i := subset_erase.mpr ⟨hx,hix⟩
  have hbig := hr.spare hx' hy hne he.symm
  have hq : 0 ≤ ∑ j ∈ Y, q j := sum_nonneg fun j hj => (hr.2.2.2.2 j (hy hj)).1
  have := card_le_card hx'
  rw [card_erase_of_mem hi] at this
  have := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
  omega


variable {F : Finset κ} {S : Finset ι}

theorem Irr.noFit (h : Irr s u a b P) (hf : F ⊆ u) (hv : ∀ j ∈ F, b j = y)
    (hy : 0 < y) {t : Finset ι} (ht : t ⊆ s) (hn : t.Nonempty) (hts : t.card < s.card)
    {w : ℤ} (hw : ∃ U ⊆ u, U.card ≤ 1 ∧ (∑ k ∈ U, b k) = w)
    (hd : y ∣ (∑ i ∈ t,a i) - w) (hl : (∑ i ∈ t, a i) - w < (F.card:ℤ)*y) :
    (∑ i ∈ t, a i) < w := by
  classical
  by_contra! hge
  obtain ⟨U,hU,hUc,rfl⟩ := hw
  obtain ⟨r,hr⟩ := hd
  have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_right (hr ▸ sub_nonneg.mpr hge) hy
  have hr' : r < (F.card:ℤ) := by
    rw [hr,mul_comm] at hl
    exact lt_of_mul_lt_mul_right hl hy.le
  have hlen := card_le_card (show F ⊆ (F \ U) ∪ U from fun j hj =>
    mem_union.mpr <| or_iff_not_imp_right.mpr fun h => mem_sdiff.mpr ⟨hj,h⟩)
  have hlen' := card_union_le (F \ U) U
  obtain ⟨V,hV,hVc⟩ := pickZ (F \ U) r hr0 (by omega)
  have hvf : V ⊆ F := hV.trans sdiff_subset
  have hvu : Disjoint V U := disjoint_left.mpr fun _ hv' => (mem_sdiff.mp (hV hv')).2
  have eq : (∑ i ∈ t, a i) = ∑ k ∈ V ∪ U, b k := by
    rw [sum_union hvu,uniformSum (fun j hj => hv j (hvf hj)),hVc,mul_comm]
    omega
  rcases h.2.2.2.2.2 t ht _ (union_subset (hvf.trans hf) hU) eq with he|he
  · exact hn.ne_empty he.1
  · exact hts.ne (congrArg Finset.card he.1)

theorem Irr.getX (h : Irr s u a b P) (hf : F ⊆ u) (hv : ∀ j ∈ F, b j = y) (hy : 0 < y)
    (hs : S ⊆ s) (hsize : y ≤ (S.card:ℤ)+1) (hys : y ≤ s.card)
    (hlim : ∀ t ⊆ S, (t.card:ℤ) < y → (∑ i ∈ t,a i) < (F.card:ℤ)*y) :
    ∃ x : ℤ, IsCoprime y x ∧ ∀ i ∈ S, y ∣ a i - x := by
  apply residues hy hsize
  intro t ht hn hc hd
  have ha := sum_pos (fun i hi => h.2.1 i (hs (ht hi))) hn
  exact ha.not_ge (h.noFit hf hv hy (ht.trans hs) hn (by omega)
    (w := 0) ⟨∅,empty_subset _,by simp⟩ (by simpa) (by simpa using hlim t ht hc)).le

theorem Irr.kBound (h : Irr s u a b P) (hf : F ⊆ u) (hv : ∀ j ∈ F, b j = y) (hy : 0 < y)
    (hs : S ⊆ s) (ha : ∀ i ∈ S, y ∣ a i - x)
    {j : κ} (hj : j ∈ u) {r : ℤ} (hr : r < s.card) (hr' : r ≤ S.card)
    (hd : y ∣ b j - r*x)
    (hlim : ∀ t ⊆ S, (t.card:ℤ) = r → (∑ i ∈ t,a i) - b j < (F.card:ℤ)*y) :
    ∀ t ⊆ S, (t.card:ℤ) ≤ r → (∑ i ∈ t, a i) < b j := by
  intro t ht hc
  obtain ⟨T,hTt,hTS,hTc⟩ := exists_subsuperset_card_eq ht (n := r.toNat) (by omega) (by omega)
  have hTe : (T.card:ℤ) = r := by omega
  apply lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (f := a) hTt
    (fun i hi _ => (h.2.1 i (hs (hTS hi))).le))
  rcases T.eq_empty_or_nonempty with h0|hn
  · rw [h0,sum_empty]
    exact h.2.2.1 j hj
  have hdx := sum_mod (s := T) (a := a) (x := x) (y := y) fun i hi => ha i (hTS hi)
  rw [hTe] at hdx
  apply h.noFit hf hv hy (hTS.trans hs) hn (by omega)
    (w := b j) ⟨{j},singleton_subset_iff.mpr hj,by simp⟩ _ (hlim T hTS hTe)
  simpa using dvd_sub hdx hd

theorem chooseResidue (hy : 0 < y) (hx : IsCoprime y x) (b : ℤ) :
    ∃ k : ℤ, 0 ≤ k ∧ k < y ∧ y ∣ b - k*x := by
  obtain ⟨c,d,hd⟩ := hx
  refine ⟨d*b % y,Int.emod_nonneg _ hy.ne',Int.emod_lt_of_pos _ hy,?_⟩
  refine ⟨c*b+(d*b / y)*x,?_⟩
  linear_combination -b * hd - x * Int.emod_add_mul_ediv (d*b) y


theorem room {m n f : ℤ} (hm : 2 ≤ m) (he : 0 < E) (hn : (3*E+3)*(m+E)<n)
    (hy : 0 < y) (hym : y ≤ m) (hf : n-(2*E+2) ≤ f) :
    (y-1)*n + m*E < f*y ∧ m*E+(m+E) < n := by
  have h1 := mul_le_mul_of_nonneg_right hf hy.le
  have h2 := mul_le_mul_of_nonneg_left hym (show 0 ≤ 2*E+2 by omega)
  constructor <;> nlinarith

theorem Irr.onlyOne [DecidableEq ι] (h : Irr s u a b P) (hp : P = (s.card:ℤ)*u.card + E)
    (he : 0 < E) (hm : 2 ≤ (s.card:ℤ)) (hn : (3*E+3)*((s.card:ℤ)+E)<u.card)
    (hf : F ⊆ u) (hf' : (u.card:ℤ) - (2*E+2) ≤ F.card) (hv : ∀ j ∈ F, b j = s.card) :
    ∃ i ∈ s, ∃ x q, LongRule (s.erase i) u a b x s.card q ∧ ∀ k ∈ u, q k < (s.card:ℤ) := by
  obtain ⟨i,hi,hmax⟩ := s.exists_max_image a h.nonempty
  have hy : 0 < (s.card:ℤ) := by omega
  have hsz := room hm he hn hy le_rfl hf'
  have hsum := sum_le_card_nsmul s a _ hmax
  rw [h.2.2.2.1,nsmul_eq_mul] at hsum
  have hai : (u.card:ℤ) ≤ a i := le_of_not_gt fun ht =>
    (mul_lt_mul_of_pos_left ht hy).not_ge (h.mass.1.trans hsum)
  have lim (t : Finset ι) (ht : t ⊆ s.erase i) :
      (∑ k ∈ t, a k) < (F.card:ℤ)*s.card := by
    have hle := sum_le_sum_of_subset_of_nonneg (f := a) ht
      (fun k hk _ => (h.2.1 k (mem_of_mem_erase hk)).le)
    have htot := sum_erase_add _ a hi
    rw [h.2.2.2.1] at htot
    nlinarith only [hsz.1,hle,htot,hai,hp,mul_le_mul_of_nonneg_right
      (show (1:ℤ) ≤ s.card by omega) he.le]
  have hcard : ((s.erase i).card:ℤ)+1 = (s.card:ℤ) := by rw [card_erase_of_mem hi];omega
  obtain ⟨x,hx,ha⟩ := h.getX hf hv hy (erase_subset i s) hcard.ge le_rfl (fun t ht _ => lim t ht)
  choose q hq using fun k => chooseResidue hy hx (b k)
  refine ⟨i,hi,x,q,⟨hy,hx,ha,fun k _ => (hq k).2.2,?_⟩,fun k _ => (hq k).2.1⟩
  intro j hj
  refine ⟨(hq j).1,h.kBound hf hv hy (erase_subset i s) ha hj (hq j).2.1
    (by have := (hq j).2.1; omega) (hq j).2.2 ?_⟩
  intro t ht _
  exact (sub_lt_self _ (h.2.2.1 j hj)).trans (lim t ht)

theorem Irr.window (h : Irr s u a b P) (hp : P = (s.card:ℤ)*u.card+E)
    (he : 0 < E) (ha : ∀ i ∈ s, a i ≤ (u.card:ℤ)+E) (t : Finset ι) (ht : t ⊆ s) :
    (t.card:ℤ)*u.card - (s.card:ℤ)*E ≤ (∑ i ∈ t, a i) ∧
    (∑ i ∈ t, a i) ≤ (t.card:ℤ)*u.card + (s.card:ℤ)*E := by
  classical
  have up (v : Finset ι) (hv : v ⊆ s) :
      (∑ i ∈ v, a i) ≤ (v.card:ℤ)*u.card+(s.card:ℤ)*E := by
    have hle := sum_le_card_nsmul v a _ fun i hi => ha i (hv hi)
    rw [nsmul_eq_mul,mul_add] at hle
    exact hle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_card hv) he.le))
  refine ⟨?_,up t ht⟩
  have hb := up (s \ t) sdiff_subset
  rw [card_sdiff_of_subset ht,Int.natCast_sub (card_le_card ht)] at hb
  have htot := sum_sdiff (f := a) ht
  rw [h.2.2.2.1] at htot
  linarith


theorem Irr.allSteps (h : Irr s u a b P) (hp : P = (s.card:ℤ)*u.card+E)
    (he : 0 < E) (hm : 2 ≤ (s.card:ℤ)) (hn : (3*E+3)*((s.card:ℤ)+E)<u.card)
    (hf : F ⊆ u) (hf' : (u.card:ℤ) - (2*E+2) ≤ F.card) (hv : ∀ j ∈ F, b j = y)
    (hy : 0 < y) (hym : y < s.card) (q : κ → ℤ)
    (hq : (∑ k ∈ u, q k) + y = s.card)
    (hk : ∀ k ∈ u, 0 ≤ q k ∧ 0 < b k - q k*u.card ∧ b k-q k*u.card ≤ y+E) :
    ∃ x, LongRule s u a b x y q := by
  have hsz := room hm he hn hy hym.le hf'
  have hlarge : (s.card:ℤ)+E < u.card := by
    have := mul_nonneg (Int.natCast_nonneg s.card) he.le
    omega
  have hx : ∃ k ∈ u, 0 < q k := by
    by_contra! hno
    have := sum_nonpos hno
    omega
  obtain ⟨k,hku,hkq⟩ := hx
  have hbk : (s.card:ℤ)+E < b k := by
    have := (hk k hku).2.1
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ q k by omega) (Int.natCast_nonneg u.card)
    rw [one_mul] at hh
    omega
  have wa := h.window hp he fun i hi => (h.bigBound hp hku hbk i hi).2
  have climb {t : Finset ι} (ht : t ⊆ s) {r : ℤ} (hc : (t.card:ℤ) < r + y) :
      (∑ i ∈ t,a i) - r*u.card < (F.card:ℤ)*y := by
    have hm' := mul_le_mul_of_nonneg_right (show (t.card:ℤ) ≤ r+y-1 by omega)
      (Int.natCast_nonneg u.card)
    linarith only [hm',hsz.1,(wa t ht).2]
  obtain ⟨x,hx,ha⟩ := h.getX hf hv hy (Subset.refl s) (by omega) hym.le (by
    intro t ht hc
    simpa using climb ht (r := 0) (by omega))
  have maxq (j : κ) (hj : j ∈ u) : q j + y ≤ s.card := by
    have := single_le_sum (f := q) (fun i hi => (hk i hi).1) hj
    omega
  have hb (j : κ) (hj : j ∈ u) : y ∣ b j - q j*x := by
    obtain ⟨d,hd,hd',hdv⟩ := chooseResidue hy hx (b j - q j*x)
    by_cases hzero : d = 0
    · simpa [hzero] using hdv
    have hbj := hk j hj
    have hqj := maxq j hj
    obtain ⟨t,ht,hc⟩ := pickZ s (q j+d) (by omega) (by omega)
    have hdx := sum_mod (s := t) (a := a) (x := x) (y := y) fun i hi => ha i (ht hi)
    rw [hc] at hdx
    have hmul := mul_le_mul_of_nonneg_right (show q j+1 ≤ (t.card:ℤ) by omega)
      (Int.natCast_nonneg u.card)
    rw [add_mul,one_mul] at hmul
    have bound := climb ht (r := q j) (by omega)
    have hab := h.noFit hf hv hy ht (card_pos.mp (by omega)) (by omega)
      (w := b j) ⟨{j},singleton_subset_iff.mpr hj,by simp⟩
      (by convert dvd_sub hdx hdv using 1; ring) (by omega)
    have := (wa t ht).1
    omega
  refine ⟨x,hy,hx,ha,hb,fun j hj => ⟨(hk j hj).1,?_⟩⟩
  have hqj := maxq j hj
  apply h.kBound hf hv hy (Subset.refl s) ha hj (by omega) (by omega) (hb j hj)
  intro t ht hc
  have := climb ht (r := q j) (by omega)
  have := (hk j hj).2.1
  omega


end LPRes


theorem Conjectures.Goldbach.LongPartitionResidueTest : (by
  classical
  exact ∀ (ι κ : Type) (s : Finset ι) (u : Finset κ) (a : ι → ℤ) (b : κ → ℤ) (P : ℤ),
    let m := (s.card : ℤ)
    let n := (u.card : ℤ)
    let irr := 0 < P ∧ (∀ i ∈ s, 0 < a i) ∧ (∀ j ∈ u, 0 < b j) ∧
      (∑ i ∈ s, a i) = P ∧ (∑ j ∈ u, b j) = P ∧
      ∀ X ⊆ s, ∀ Y ⊆ u, (∑ i ∈ X, a i) = (∑ j ∈ Y, b j) →
        X = ∅ ∧ Y = ∅ ∨ X = s ∧ Y = u
    ∀ E : ℤ, P = m*n+E → 0 < E →
    (irr → ∃ q : κ → ℤ, (∑ k ∈ u, q k) < m ∧ ∀ k ∈ u, 0 ≤ q k ∧
        0 < b k-q k*n ∧ b k-q k*n ≤ m-(∑ j ∈ u, q j)+E) ∧
    (3*E ≤ n → (∀ i ∈ s, 0 < a i) → (∀ j ∈ u, 0 < b j) →
      (∑ i ∈ s, a i) = P → (∑ j ∈ u, b j) = P → (∀ k ∈ u, m ∣ b k) →
      (irr ↔ ∃ x : ℤ, IsCoprime m x ∧ ∀ i ∈ s, m ∣ a i-x)) ∧
    (irr → ∀ x y : ℤ,
      let l := fun v : ℤ => (s.filter fun i => a i ≠ v).card
      let h := fun v : ℤ => (u.filter fun k => b k ≠ v).card
      ((∃ i ∈ s, a i = x) ∧ ∀ i ∈ s, l x ≤ l (a i)) →
      ((∃ k ∈ u, b k = y) ∧ ∀ k ∈ u, h y ≤ h (b k)) →
      (l x:ℤ)+h y ≤ 2*E+2 ∧
        (2*l x ≤ s.card → 2*h y ≤ u.card → (l x:ℤ)*h y ≤ E)) ∧
    (2 ≤ m → (3*E+3)*(m+E) < n →
      (∀ i ∈ s, 0 < a i) → (∀ j ∈ u, 0 < b j) → (∑ i ∈ s, a i) = P → (∑ j ∈ u, b j) = P →
      let rule := fun (S : Finset ι) (x y : ℤ) (q : κ → ℤ) =>
        0 < y ∧ IsCoprime y x ∧ (∀ i ∈ S, y ∣ a i-x) ∧ (∀ k ∈ u, y ∣ b k-q k*x) ∧
        (∀ k ∈ u, 0 ≤ q k ∧ ∀ t ⊆ S, (t.card:ℤ) ≤ q k → (∑ i ∈ t, a i) < b k)
      irr ↔ (∃ x y q, rule s x y q ∧ (∑ k ∈ u, q k)+y = m) ∨
        (∃ i ∈ s, ∃ x q, rule (s.erase i) x m q ∧ ∀ k ∈ u, q k < m))) := by
  classical
  intro ι κ s u a b P
  dsimp only
  intro E hp he
  refine ⟨fun h => LPRes.Irr.strip h hp,
    LPRes.divisible (a := a) (b := b) (s := s) (u := u) hp he,
    fun h => LPRes.Irr.modes h hp he, ?_⟩
  intro hm hn ha hb hs hu
  have hpos : 0 < P := by
    rw [hp]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by omega) (by omega)) he
  constructor
  · intro hi
    have h : LPRes.Irr s u a b P := hi
    obtain ⟨q,hq,hk⟩ := h.strip hp
    obtain ⟨F,hF,hF',hv⟩ := h.center hp he (by omega) hn q hq hk
    have hq' := Finset.sum_nonneg (s := u) (f := q) fun k hh => (hk k hh).1
    by_cases h0 : (∑ j ∈ u,q j) = 0
    · simp only [h0,sub_zero] at hv
      exact Or.inr (h.onlyOne hp he hm hn hF hF' hv)
    · obtain ⟨x,hx⟩ := h.allSteps hp he hm hn hF hF' hv (by omega) (by omega) q (by omega) hk
      exact Or.inl ⟨x,_,q,hx,by omega⟩
  · rintro (⟨x,y,q,hr,hq⟩|⟨i,hi,x,q,hr,_⟩)
    · exact LPRes.LongRule.back (s := s) (u := u) (x := x) (y := y) (q := q) hr hq hpos ha hb hs hu
    · exact LPRes.LongRule.exceptOne (x := x) (q := q) hi hr hpos ha hb hs hu

