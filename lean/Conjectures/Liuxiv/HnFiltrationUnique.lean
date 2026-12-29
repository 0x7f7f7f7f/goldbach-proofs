import Mathlib

theorem Conjectures.Liuxiv.HnFiltrationUnique : (∀ (L : Type) [Lattice L] [BoundedOrder L] [IsModularLattice L]
  (r : L → ℕ) (d : L → ℤ),
  StrictMono r → (∀ x y, r (x ⊓ y) + r (x ⊔ y) = r x + r y) →
  (∀ x y, d (x ⊓ y) + d (x ⊔ y) = d x + d y) →
  BddAbove (Set.range d) →
  let μ := fun x y => ((d y : ℚ) - d x) / ((r y : ℚ) - r x)
  let ss := fun x y => x < y ∧ ∀ z, x < z → z ≤ y → μ x z ≤ μ x y
  ∃! l : List L, (⊥ :: l).getLast? = some ⊤ ∧ (⊥ :: l).IsChain ss ∧
    ((⊥ :: l).zipWith μ l).IsChain (· > ·)) := by
  classical
  intro L _ _ _ r d hr hrm hdm hb μ ss
  have pos {x y : L} (h : x < y) : 0 < (r y : ℚ) - r x :=
    sub_pos.mpr (by exact_mod_cast hr h)
  let φ (q : ℚ) (x : L) := (d x : ℚ) - q * r x
  have mle {x y : L} (h : x < y) (q : ℚ) : μ x y ≤ q ↔ φ q y ≤ φ q x := by
    unfold μ φ
    rw [div_le_iff₀ (pos h), mul_sub]
    constructor <;> intro h' <;> linarith only [h']
  have mlt {x y : L} (h : x < y) (q : ℚ) : μ x y < q ↔ φ q y < φ q x := by
    unfold μ φ
    rw [div_lt_iff₀ (pos h), mul_sub]
    constructor <;> intro h' <;> linarith only [h']
  have meq {x y : L} (h : x < y) : φ (μ x y) y = φ (μ x y) x :=
    le_antisymm ((mle h _).mp le_rfl) (le_of_not_gt (fun a => lt_irrefl _ ((mlt h _).mpr a)))
  have val (q : ℚ) (y z : L) :
      φ q (y ⊓ z) + φ q (y ⊔ z) = φ q y + φ q z := by
    have hr' : (r (y ⊓ z) : ℚ) + r (y ⊔ z) = (r y : ℚ) + r z := by exact_mod_cast hrm y z
    have hd' : (d (y ⊓ z) : ℚ) + d (y ⊔ z) = (d y : ℚ) + d z := by exact_mod_cast hdm y z
    have he := congrArg (q * ·) hr'
    simp only [mul_add] at he
    unfold φ
    linarith only [he, hd']
  have pick (x : L) (hx : x ≠ ⊤) :
      ∃ y, ss x y ∧ ∀ z, y < z → μ y z < μ x y := by
    obtain ⟨b, hb⟩ := hb
    have reps (n : ℕ) (hn : ∃ y, x < y ∧ r y = n) :
        ∃ y, x < y ∧ r y = n ∧ ∀ z, x < z → r z = n → d z ≤ d y := by
      obtain ⟨a, ha, ha'⟩ := hn
      obtain ⟨_, ⟨y, hy, hy', rfl⟩, hm⟩ := Int.exists_greatest_of_bdd
        (P := fun i => ∃ y, x < y ∧ r y = n ∧ d y = i)
        ⟨b, by rintro _ ⟨y, _, _, rfl⟩; exact hb ⟨y, rfl⟩⟩
        ⟨d a, a, ha, ha', rfl⟩
      exact ⟨y, hy, hy', fun z hz hz' => hm _ ⟨z, hz, hz', rfl⟩⟩
    choose! f hf using reps
    let A := ((Finset.range (r ⊤ + 1)).image f).filter (fun y => x < y)
    have dom (z : L) (hz : x < z) :
        f (r z) ∈ A ∧ r (f (r z)) = r z ∧ μ x z ≤ μ x (f (r z)) := by
      obtain ⟨h1, h2, h3⟩ := hf (r z) ⟨z, hz, rfl⟩
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r z,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hr.monotone le_top)), rfl⟩, h1⟩, h2, ?_⟩
      unfold μ
      rw [h2]
      exact div_le_div_of_nonneg_right
        (sub_le_sub (by exact_mod_cast h3 z hz rfl) le_rfl) (pos hz).le
    obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image A (μ x)
      ⟨_, (dom ⊤ (lt_top_iff_ne_top.mpr hx)).1⟩
    obtain ⟨y, hy, hy'⟩ := Finset.exists_max_image (A.filter (fun y => μ x a ≤ μ x y)) r
      ⟨a, Finset.mem_filter.mpr ⟨ha, le_rfl⟩⟩
    obtain ⟨hym, hya⟩ := Finset.mem_filter.mp hy
    have hxy := (Finset.mem_filter.mp hym).2
    have maxμ (z : L) (hz : x < z) : μ x z ≤ μ x y :=
      (dom z hz).2.2.trans ((ha' _ (dom z hz).1).trans hya)
    refine ⟨y, ⟨hxy, fun z hz _ => maxμ z hz⟩, ?_⟩
    intro z hz
    have hzx : μ x z < μ x y := by
      by_contra! h
      have hh := hy' _ (Finset.mem_filter.mpr ⟨(dom z (hxy.trans hz)).1,
        hya.trans (h.trans (dom z (hxy.trans hz)).2.2)⟩)
      rw [(dom z (hxy.trans hz)).2.1] at hh
      exact (hr hz).not_ge hh
    rw [mlt hz, meq hxy]
    exact (mlt (hxy.trans hz) _).mp hzx
  let good (x : L) (l : List L) := (x :: l).getLast? = some ⊤ ∧ (x :: l).IsChain ss ∧
    ((x :: l).zipWith μ l).IsChain (· > ·)
  have head {x y : L} {l : List L} (h : good x (y :: l)) : ss x y :=
    (List.isChain_cons_cons.mp h.2.1).1
  have tail {x y : L} {l : List L} (h : good x (y :: l)) : good y l :=
    ⟨h.1, (List.isChain_cons_cons.mp h.2.1).2, List.IsChain.tail h.2.2⟩
  have best (x y : L) (l : List L) (h : good x (y :: l)) :
      ∀ z, x < z → μ x y ≤ μ x z → z ≤ y := by
    induction l generalizing x y with
    | nil =>
      have hy : y = ⊤ := by simpa using h.1
      exact fun z _ _ => hy ▸ le_top
    | cons w l ih =>
      have hw := tail h
      have hxy := (head h).1
      have hyw := (head hw).1
      have hμ : μ y w < μ x y := (List.isChain_cons_cons.mp h.2.2).1
      intro z hxz hz
      by_contra hn
      have hsup : y < y ⊔ z := lt_of_le_not_ge le_sup_left (fun a => hn (le_sup_right.trans a))
      have hlt : μ y (y ⊔ z) ≤ μ y w := by
        by_contra! ha
        exact ha.not_ge ((head hw).2 _ hsup (ih y w hw _ hsup ha.le))
      have hv := (mlt hsup _).mp (hlt.trans_lt hμ)
      have hvi : φ (μ x y) (y ⊓ z) ≤ φ (μ x y) x := by
        rcases (le_inf hxy.le hxz.le).eq_or_lt with he | hi
        · rw [← he]
        · exact (mle hi _).mp ((head h).2 _ hi inf_le_left)
      have hvz : φ (μ x y) x ≤ φ (μ x y) z :=
        le_of_not_gt fun hh => hz.not_gt ((mlt hxz _).mpr hh)
      linarith only [hv, hvi, hvz, val (μ x y) y z]
  have compare {x y z : L} {l t : List L} (h : good x (y :: l)) (k : good x (z :: t)) :
      z ≤ y := by
    rcases le_total (μ x y) (μ x z) with a | a
    · exact best _ _ _ h z (head k).1 a
    · have hyz := best _ _ _ k y (head h).1 a
      exact best _ _ _ h z (head k).1 ((head k).2 y (head h).1 hyz)
  have build (n : ℕ) (x : L) (hn : r ⊤ - r x ≤ n) : ∃! l, good x l := by
    induction n generalizing x with
    | zero =>
      have hx : x = ⊤ := by
        by_contra h
        have := hr (lt_top_iff_ne_top.mpr h)
        omega
      subst x
      refine ⟨[], by simp [good], ?_⟩
      rintro (_ | ⟨y, l⟩) h
      · rfl
      · exact ((head h).1.not_ge le_top).elim
    | succ n ih =>
      by_cases hx : x = ⊤
      · subst x
        exact ih ⊤ (by simp)
      obtain ⟨y, hxy, hdrop⟩ := pick x hx
      obtain ⟨l, hl, huniq⟩ := ih y (by have := hr hxy.1; omega)
      have hgood : good x (y :: l) := by
        refine ⟨hl.1, List.isChain_cons_cons.mpr ⟨hxy, hl.2.1⟩, ?_⟩
        cases l with
        | nil => exact List.IsChain.singleton _
        | cons w t => exact List.isChain_cons_cons.mpr ⟨hdrop _ (head hl).1, hl.2.2⟩
      refine ⟨_, hgood, ?_⟩
      rintro (_ | ⟨z, t⟩) ht
      · exact (hx (by simpa using ht.1)).elim
      · have hz : z = y := le_antisymm (compare hgood ht) (compare ht hgood)
        subst z
        rw [huniq t (tail ht)]
  exact build _ ⊥ le_rfl
