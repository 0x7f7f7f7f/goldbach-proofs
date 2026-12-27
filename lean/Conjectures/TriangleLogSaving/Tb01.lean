import Mathlib

open scoped symmDiff

private theorem tbKer (W : Finset (Finset ℕ)) (c : Finset ℕ → ℕ) (h0 : ∅ ∈ W)
    (hadd : ∀ U ∈ W, ∀ V ∈ W, (U ∆ V) ∈ W ∧ c (U ∆ V) = (c U + c V) % 2)
    (hz : c ∅ = 0) (hc : ∀ U, c U < 2) (U : Finset ℕ) (hu : U ∈ W) (hne : U ≠ ∅) :
    (W.filter fun V => c V = 0) = {∅,U} ↔ (W.card = 2 ∧ c U = 0) ∨
      (W.card = 4 ∧ c U = 0 ∧ ∃ V ∈ W, c V = 1) := by
  let K := W.filter fun V => c V = 0
  let L := W.filter fun V => ¬ c V = 0
  have pair : ({∅,U} : Finset (Finset ℕ)).card = 2 := by
    simp [Ne.symm hne]
  have size (ex : ∃ V ∈ W, c V = 1) : W.card = 2*K.card := by
    obtain ⟨V, hv, hv1⟩ := ex
    have heq : K.card = L.card := by
      refine Finset.card_bij (fun S _ => S ∆ V) ?_ ?_ ?_
      · intro S hS
        obtain ⟨hs, h⟩ := Finset.mem_filter.mp hS
        obtain ⟨hs', h'⟩ := hadd S hs V hv
        exact Finset.mem_filter.mpr ⟨hs', by omega⟩
      · intro S _ T _ hst
        exact symmDiff_left_injective V hst
      · intro S hS
        obtain ⟨hs, h⟩ := Finset.mem_filter.mp hS
        obtain ⟨hs', h'⟩ := hadd S hs V hv
        have := hc S
        exact ⟨S ∆ V, Finset.mem_filter.mpr ⟨hs', by omega⟩, symmDiff_symmDiff_cancel_right _ _⟩
    have ht : K.card + L.card = W.card :=
      Finset.card_filter_add_card_filter_not (s := W) (fun V => c V = 0)
    omega
  change K = {∅,U} ↔ _
  constructor
  · intro eq
    have hu0 : c U = 0 := (Finset.mem_filter.mp (show U ∈ K by rw [eq]; simp)).2
    have hk : K.card = 2 := eq ▸ pair
    by_cases ex : ∃ V ∈ W, c V = 1
    · exact Or.inr ⟨by rw [size ex, hk], hu0, ex⟩
    · have he : K = W := by
        apply Finset.filter_true_of_mem
        intro V hV
        have h1 : c V ≠ 1 := fun hv => ex ⟨V, hV, hv⟩
        have := hc V
        omega
      exact Or.inl ⟨he ▸ hk, hu0⟩
  · intro h
    have cu : c U = 0 := h.elim (fun a => a.2) (fun a => a.2.1)
    have hs : ({∅,U} : Finset (Finset ℕ)) ⊆ K := by
      intro V hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h0, hz⟩
      · exact Finset.mem_filter.mpr ⟨hu, cu⟩
    apply Eq.symm
    refine Finset.eq_of_subset_of_card_le hs ?_
    rw [pair]
    rcases h with ⟨hw, _⟩ | ⟨hw, _, ex⟩
    · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hw.le
    · have := size ex
      omega

private theorem tbSum (f : ℕ → ℕ) (U V : Finset ℕ) :
    (∑ q ∈ U ∆ V, f q) % 2 = ((∑ q ∈ U, f q) + ∑ q ∈ V, f q) % 2 := by
  have eq : U ∆ V = (U ∪ V) \ (U ∩ V) := by
    ext q
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    grind
  have hsub : U ∩ V ⊆ U ∪ V := Finset.inter_subset_left.trans Finset.subset_union_left
  have ha := Finset.sum_sdiff (f := f) hsub
  have hb : (∑ q ∈ U ∪ V, f q) + (∑ q ∈ U ∩ V, f q) = (∑ q ∈ U, f q) + ∑ q ∈ V, f q := Finset.sum_union_inter
  rw [eq]
  omega

open scoped Classical

noncomputable section

def tbBit := fun a q : ℕ =>
 if ∃ x : ℕ, x < q ∧ (x*x) % q = a % q then (0:ℕ) else 1

def tbB := fun q p : ℕ =>
 if p = 2 then tbBit 2 q else (tbBit q p + if p % 4 = 3 then tbBit q 3 else 0) % 2

private theorem tbSq (a q : ℕ) (hq : Nat.Prime q) :
    tbBit a q = if IsSquare (a : ZMod q) then 0 else 1 := by
  let : NeZero q := ⟨hq.ne_zero⟩
  have hh : (∃ x : ℕ, x < q ∧ (x*x) % q = a % q) ↔ IsSquare (a : ZMod q) := by
    constructor
    · rintro ⟨x,_,he⟩
      refine ⟨(x:ZMod q), ?_⟩
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
      exact he.symm
    · rintro ⟨x,hx⟩
      refine ⟨x.val,x.val_lt,?_⟩
      rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_zmod_val, hx]
  by_cases hs : IsSquare (a : ZMod q) <;> simp [tbBit,hh,hs]

private theorem tbFlip (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h : p < q) (hp2 : p ≠ 2) :
    tbBit p q = if p % 4 = 3 ∧ q % 4 = 3 then 1 - tbBit q p else tbBit q p := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by have := hp.two_le; omega
  have hpo := (hp.mod_two_eq_one_iff_ne_two).mpr hp2
  have hqo := (hq.mod_two_eq_one_iff_ne_two).mpr hq2
  rw [tbSq p q hq, tbSq q p hp]
  by_cases hp1 : p % 4 = 1
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp1 hq2]
    simp [hp1]
  by_cases hq1 : q % 4 = 1
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq1 hp2]
    simp [hq1]
  have hpa : p % 4 = 3 := by omega
  have hqa : q % 4 = 3 := by omega
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hpa hqa h.ne]
  by_cases hs : IsSquare (p : ZMod q) <;> simp [hpa,hqa,hs]

private theorem tbSmall (q : ℕ) (hq : Nat.Prime q) (h3 : 3 < q) :
    tbBit q 3 = if q % 3 = 1 then 0 else 1 := by
  have h0 : q % 3 ≠ 0 := by
    intro e
    have hd := Nat.dvd_of_mod_eq_zero e
    rcases (Nat.dvd_prime hq).mp hd with h|h <;> omega
  have hh : (∃ x : ℕ, x < 3 ∧ (x*x) % 3 = q % 3) ↔ q % 3 = 1 := by
    constructor
    · rintro ⟨x,hx,h⟩
      have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases this with rfl|rfl|rfl <;> omega
    · exact fun h => ⟨1,by decide,h.symm⟩
  simp only [tbBit,hh]

private theorem tbAtTwo (q : ℕ) (hq : Nat.Prime q) (ho : q ≠ 2) :
    tbBit 2 q = if q % 8 = 1 ∨ q % 8 = 7 then 0 else 1 := by
  let : Fact q.Prime := ⟨hq⟩
  simp only [tbSq 2 q hq, Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff ho]

private theorem tbRec (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p < q) (h3 : 3 < q) :
    tbBit p q % 2 = (tbB q p + if p % 4 = 3 then tbBit 3 q else 0) % 2 := by
  by_cases hp2 : p = 2
  · subst p
    simp [tbB]
  rw [tbFlip p q hp hq h hp2, tbB, ite_eq_right hp2, tbFlip 3 q Nat.prime_three hq h3 (by decide)]
  have hlo : tbBit q p ≤ 1 := by unfold tbBit; split <;> omega
  have hhi : tbBit q 3 ≤ 1 := by unfold tbBit; split <;> omega
  split_ifs <;> omega

private theorem tbTwo (n q : ℕ) (hn : n % 24 = 18) (hq : Nat.Prime q) (h3 : 3 < q)
    (hlt : q < n) (hr : Nat.Prime (n-q)) (ho : Odd (n-q)) :
    tbBit 2 (n-q) % 2 = (tbBit 2 q + tbBit 3 q + if (n-q) % 3 = 1 then 1 else 0) % 2 := by
  have h2 := Nat.odd_iff.mp ho
  have h0 : q % 3 ≠ 0 := by
    intro e
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero e) with h|h <;> omega
  rw [tbAtTwo (n-q) hr (by omega), tbAtTwo q hq (by omega),
      tbFlip 3 q Nat.prime_three hq h3 (by decide), tbSmall q hq h3]
  split_ifs <;> omega

end

open scoped symmDiff

private theorem tbCong (U : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ x ∈ U, f x % 2 = g x % 2) :
    (∑ x ∈ U, f x) % 2 = (∑ x ∈ U, g x) % 2 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, h a (by simp),
      ih (fun x hx => h x (by simp [hx])), ← Nat.add_mod]



theorem Conjectures.TriangleLogSaving.Tb01 : (open scoped Classical in
let bit := fun a q : ℕ =>
 if ∃ x : ℕ, x < q ∧ (x*x) % q = a % q then (0:ℕ) else 1
let primes := fun m : ℕ => (Finset.range m).image (Nat.nth Nat.Prime)
let R := fun n : ℕ => (Finset.range n).filter fun q =>
 n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)
let P := fun n => primes (R n).card
let B := fun q p : ℕ =>
 if p = 2 then bit 2 q else (bit q p + if p % 4 = 3 then bit q 3 else 0) % 2
let W := fun n => (R n).powerset.filter fun U =>
 ∀ p ∈ (P n).erase 3, (∑ q ∈ U, B q p) % 2 = 0
let tailRows := fun n => (R n).filter fun q => ((R n).filter fun r => q < r).card < 2
let T := fun n => (W n).filter fun U => tailRows n ⊆ U
let c := fun U : Finset ℕ => (∑ q ∈ U, bit 3 q) % 2
let d := fun (n : ℕ) (U : Finset ℕ) =>
 (∑ q ∈ U, if (n-q) % 3 = 1 then (1:ℕ) else 0) % 2
∀ n : ℕ, n % 24 = 18 → 2 ≤ (R n).card →
 let K := (R n).powerset.filter fun U =>
   ∀ p ∈ P n, (∑ q ∈ U, bit p q) % 2 = 0
 (∀ U ∈ T n, K = {∅,U} ↔
   ((W n).card = 2 ∧ c U = 0) ∨
   ((W n).card = 4 ∧ c U = 0 ∧ ∃ V ∈ W n, c V = 1)) ∧
 (∀ U ∈ W n, (∑ q ∈ U, bit 2 (n-q)) % 2 = (c U + d n U) % 2)) := by
  classical
  intro bit primes R P B W tailRows T c d n hn hm K
  have h2 : 2 ∈ P n := Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),Nat.nth_prime_zero_eq_two⟩
  have h3 : 3 ∈ P n := Finset.mem_image.mpr ⟨1,Finset.mem_range.mpr (by omega),Nat.nth_prime_one_eq_three⟩
  have prime (p) (hp : p ∈ P n) : Nat.Prime p := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact Nat.prime_nth_prime _
  have lt (p) (hp : p ∈ P n) (q) (hq : q ∈ R n) : p < q := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    apply Nat.nth_lt_of_lt_count
    apply (Finset.mem_range.mp hi).trans_le
    rw [Nat.count_eq_card_filter_range]
    refine Finset.card_le_card_of_injOn (fun r => n-r) ?_ ?_
    · intro r hr
      obtain ⟨_,h1,_,_,h4,_⟩ := Finset.mem_filter.mp hr
      have h5 := (Finset.mem_filter.mp hq).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change n-r < q; omega),h4⟩
    · intro r hr s hs e
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have h2' := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
      dsimp at e
      omega
  have mem (U) : U ∈ W n ↔ U ⊆ R n ∧
      ∀ p ∈ (P n).erase 3, (∑ q ∈ U, B q p) % 2 = 0 := by
    simp only [W,Finset.mem_filter,Finset.mem_powerset]
  have rel (U : Finset ℕ) (hs : U ⊆ R n) (hc : c U = 0) (p) (hp : p ∈ P n) :
      (∑ q ∈ U, bit p q) % 2 = (∑ q ∈ U, B q p) % 2 := by
    have eq := tbCong U (bit p) (fun q => B q p + if p % 4 = 3 then bit 3 q else 0)
      (fun q hq => tbRec p q (prime p hp) (Finset.mem_filter.mp (hs hq)).2.2.1
        (lt p hp q (hs hq)) (lt 3 h3 q (hs hq)))
    unfold c at hc
    by_cases e : p % 4 = 3
    · simp only [e,if_true,Finset.sum_add_distrib] at eq
      rw [eq,Nat.add_mod,hc,add_zero,Nat.mod_mod]
    · simpa [e] using eq
  have k : K = (W n).filter fun U => c U = 0 := by
    ext U
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro ⟨hs,h⟩
      have hc : c U = 0 := h 3 h3
      refine ⟨(mem U).mpr ⟨hs,fun p hp => ?_⟩,hc⟩
      have h' := (Finset.mem_erase.mp hp).2
      exact (rel U hs hc p h').symm.trans (h p h')
    · rintro ⟨hw,hc⟩
      obtain ⟨hs,h⟩ := (mem U).mp hw
      refine ⟨hs,fun p hp => ?_⟩
      by_cases e : p = 3
      · subst p; exact hc
      exact (rel U hs hc p hp).trans (h p (Finset.mem_erase.mpr ⟨e,hp⟩))
  constructor
  · intro U hu
    obtain ⟨hw,ht⟩ := Finset.mem_filter.mp hu
    have hne : U ≠ ∅ := by
      have hpos : (R n).Nonempty := Finset.card_pos.mp (by omega)
      let q := (R n).max' hpos
      have hq : q ∈ R n := Finset.max'_mem _ _
      have e : ((R n).filter fun r => q < r) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun r hr => not_lt.mpr (Finset.le_max' _ r hr)
      exact Finset.nonempty_iff_ne_empty.mp ⟨q,ht (Finset.mem_filter.mpr ⟨hq,by rw [e];simp⟩)⟩
    rw [k]
    refine tbKer _ _ ((mem ∅).mpr (by simp)) ?_ (by simp) (fun _ => Nat.mod_lt _ (by decide)) U hw hne
    intro X hx Y hy
    obtain ⟨ax,bx⟩ := (mem X).mp hx
    obtain ⟨ay,by'⟩ := (mem Y).mp hy
    refine ⟨(mem _).mpr ⟨Finset.symmDiff_subset_union.trans (Finset.union_subset ax ay),?_⟩,?_⟩
    · intro p hp
      rw [tbSum (fun q => B q p),Nat.add_mod,bx p hp,by' p hp]
    · rw [tbSum,Nat.add_mod]
  · intro U hu
    obtain ⟨hs,h⟩ := (mem U).mp hu
    have hzero : (∑ q ∈ U, bit 2 q) % 2 = 0 := h 2 (Finset.mem_erase.mpr ⟨by decide,h2⟩)
    have e := tbCong U (fun q => bit 2 (n-q))
      (fun q => bit 2 q + bit 3 q + if (n-q) % 3 = 1 then 1 else 0) (by
        intro q hq
        obtain ⟨hlt,_,hp,_,hr,ho⟩ := Finset.mem_filter.mp (hs hq)
        exact tbTwo n q hn hp (lt 3 h3 q (hs hq)) (Finset.mem_range.mp hlt) hr ho)
    rw [e,Finset.sum_add_distrib,Finset.sum_add_distrib,Nat.add_mod,
      Nat.add_mod (∑ q ∈ U, bit 2 q),hzero,zero_add,Nat.mod_mod]
