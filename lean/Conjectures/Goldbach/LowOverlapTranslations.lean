import Mathlib.Tactic

section
open Finset
noncomputable section
namespace PatternCount

variable {V G : Type} [Fintype V] [DecidableEq V] [Fintype G] [AddCommGroup G]
variable (E : Finset (Finset V)) (P : Finset V → Finset (V × V → G))

def pat (I : Finset V) (x : V → G) (ij : V × V) : G :=
  if ij.1 ∈ I ∧ ij.2 ∈ I then x ij.2 - x ij.1 else 0

def stable (s : Finset V) (x : V → G) : Prop :=
  ∀ I ∈ E, I ⊆ s → pat I x ∉ P I

def pack (X s : Finset V) : Finset (V → G) := by
  classical
  exact univ.filter fun x => (∀ i, i ∉ X → x i = 0) ∧ stable E P s x

def ok (X : Finset V) := pack E P X X

theorem mem_pack {X s : Finset V} {x : V → G} :
    x ∈ pack E P X s ↔ (∀ i, i ∉ X → x i = 0) ∧ stable E P s x := by
  classical
  simp [pack]

omit [Fintype V] [Fintype G] in
theorem agrees {I : Finset V} {x y : V → G} (h : ∀ i ∈ I, x i = y i) :
    pat I x = pat I y := by
  funext ij
  unfold pat
  split
  · next ht => rw [h _ ht.1,h _ ht.2]
  · rfl

theorem restrict {X s Y : Finset V} {x : V → G} (hx : x ∈ pack E P X s) (hY : Y ⊆ s) :
    (fun i => if i ∈ Y then x i else 0) ∈ ok E P Y := by
  refine (mem_pack E P).mpr ⟨fun i hi => ite_eq_right hi,?_⟩
  intro I hI hs
  rw [agrees (y := x) (fun i hi => ite_eq_left (hs hi))]
  exact ((mem_pack E P).mp hx).2 I hI (hs.trans hY)

theorem extend {X : Finset V} {v : V} (hv : v ∈ X) :
    Fintype.card G * (ok E P (X.erase v)).card ≤ (pack E P X (X.erase v)).card := by
  classical
  rw [← card_univ,← card_product]
  apply card_le_card_of_injOn (fun z : G × (V → G) => Function.update z.2 v z.1)
  · rintro ⟨a,x⟩ ht
    have hx := (mem_pack E P).mp (mem_product.mp ht).2
    refine (mem_pack E P).mpr ⟨?_,?_⟩
    · intro i hi
      have hn : i ≠ v := by rintro rfl; contradiction
      change Function.update x v a i = 0
      rw [Function.update_of_ne hn]
      exact hx.1 i (fun h => hi (mem_erase.mp h).2)
    · intro I hI hs
      rw [agrees (y := x) (fun i hi => Function.update_of_ne (mem_erase.mp (hs hi)).1 _ _)]
      exact hx.2 I hI hs
  · rintro ⟨a,x⟩ hx ⟨b,y⟩ hy h
    change Function.update x v a = Function.update y v b at h
    refine Prod.ext ?_ (funext fun i => ?_)
    · simpa using congrFun h v
    · change x i = y i
      by_cases hi : i = v
      · subst i
        exact (((mem_pack E P).mp (mem_product.mp hx).2).1 v (notMem_erase _ _)).trans
          (((mem_pack E P).mp (mem_product.mp hy).2).1 v (notMem_erase _ _)).symm
      · simpa [Function.update_of_ne hi] using congrFun h i

def bad (X : Finset V) (v : V) (I : Finset V) : Finset (V → G) := by
  classical
  exact (pack E P X (X.erase v)).filter fun x => pat I x ∈ P I

theorem mem_bad {X : Finset V} {v : V} {I : Finset V} {x : V → G} :
    x ∈ bad E P X v I ↔ x ∈ pack E P X (X.erase v) ∧ pat I x ∈ P I := by
  classical
  exact mem_filter

theorem encode {X I : Finset V} {v a : V} (hi : I ⊆ X)
    (hv : v ∈ I) (ha : a ∈ I.erase v) :
    (bad E P X v I).card ≤ (P I).card * (ok E P (X \ (I.erase a))).card := by
  classical
  let Y := X \ (I.erase a)
  have hy : Y ⊆ X.erase v := by
    intro i h
    obtain ⟨hi',hn⟩ := mem_sdiff.mp h
    exact mem_erase.mpr ⟨fun he => hn (he.symm ▸ mem_erase.mpr ⟨(mem_erase.mp ha).1.symm,hv⟩),hi'⟩
  have ha' : a ∈ Y := mem_sdiff.mpr ⟨hi (mem_erase.mp ha).2,notMem_erase _ _⟩
  rw [← card_product]
  apply card_le_card_of_injOn (fun x : V → G => (pat I x,fun i => if i ∈ Y then x i else 0))
  · intro x hx
    obtain ⟨hs,hp⟩ := (mem_bad E P).mp hx
    exact mem_product.mpr ⟨hp,restrict E P hs hy⟩
  · intro x hx y hyy he
    have he' (i : V) (h : i ∈ Y) : x i = y i := by
      simpa [h] using congrFun (congrArg Prod.snd he) i
    funext i
    by_cases hix : i ∈ X
    · by_cases hit : i ∈ I.erase a
      · have ht := congrFun (congrArg Prod.fst he) (a,i)
        have hsub : x i - x a = y i - y a := by
          simpa [pat,(mem_erase.mp ha).2,(mem_erase.mp hit).2] using ht
        rw [he' a ha'] at hsub
        exact sub_left_inj.mp hsub
      · exact he' i (mem_sdiff.mpr ⟨hix,hit⟩)
    · exact (((mem_pack E P).mp ((mem_bad E P).mp hx).1).1 i hix).trans
        (((mem_pack E P).mp ((mem_bad E P).mp hyy).1).1 i hix).symm

def star (X : Finset V) (v : V) : Finset (Finset V) :=
  E.filter fun I => v ∈ I ∧ I ⊆ X

theorem account {X : Finset V} {v : V} (hv : v ∈ X) :
    Fintype.card G * (ok E P (X.erase v)).card ≤
      (ok E P X).card + ∑ I ∈ star E X v, (bad E P X v I).card := by
  classical
  have hs : pack E P X (X.erase v) ⊆
      ok E P X ∪ (star E X v).biUnion (bad E P X v) := by
    intro x hx
    obtain ⟨hz,ht⟩ := (mem_pack E P).mp hx
    rw [mem_union]
    by_cases h : stable E P X x
    · exact Or.inl ((mem_pack E P).mpr ⟨hz,h⟩)
    · unfold stable at h
      push Not at h
      obtain ⟨I,hi,hix,hp⟩ := h
      have hvi : v ∈ I := by
        by_contra hn
        exact ht I hi (fun i hei => mem_erase.mpr
          ⟨fun he => hn (he ▸ hei),hix hei⟩) hp
      exact Or.inr (mem_biUnion.mpr ⟨I,mem_filter.mpr ⟨hi,hvi,hix⟩,
        (mem_bad E P).mpr ⟨hx,hp⟩⟩)
  exact (extend E P hv).trans ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))

variable {k b : ℕ}

def grows (b : ℕ) (X : Finset V) :=
  ∀ Y ⊆ X, b^(X.card - Y.card) * (ok E P Y).card ≤ (ok E P X).card

theorem penalty {X : Finset V} {v : V} {I : Finset V}
    (hI : I ∈ star E X v) (hc : I.card = k+2) (h : grows E P b (X.erase v)) :
    b^k * (bad E P X v I).card ≤ (P I).card * (ok E P (X.erase v)).card := by
  obtain ⟨_,hv,hx⟩ := mem_filter.mp hI
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (I.erase v).card by
    rw [card_erase_of_mem hv,hc]; omega)
  let Y := X \ (I.erase a)
  have hy : Y ⊆ X.erase v := by
    intro i h'
    obtain ⟨hi,hn⟩ := mem_sdiff.mp h'
    exact mem_erase.mpr ⟨fun he => hn (he.symm ▸ mem_erase.mpr ⟨(mem_erase.mp ha).1.symm,hv⟩),hi⟩
  have hh := h Y hy
  have hd : (X.erase v).card - Y.card = k := by
    have ht := card_sdiff_add_card_eq_card ((erase_subset a I).trans hx)
    rw [card_erase_of_mem (mem_erase.mp ha).2] at ht
    rw [card_erase_of_mem (hx hv)]
    unfold Y
    omega
  rw [hd] at hh
  refine (Nat.mul_le_mul_left (b^k) (encode E P hx hv ha)).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ hh

theorem step {X : Finset V} {v : V} (hv : v ∈ X) (hb : 0 < b)
    (hc : ∀ I ∈ E, I.card = k+2)
    (hs : b * b^k + (∑ I ∈ E with v ∈ I, (P I).card) ≤ Fintype.card G * b^k)
    (h : grows E P b (X.erase v)) :
    b * (ok E P (X.erase v)).card ≤ (ok E P X).card := by
  let A := (ok E P (X.erase v)).card
  have hp : b^k * (∑ I ∈ star E X v, (bad E P X v I).card) ≤
      (∑ I ∈ E with v ∈ I, (P I).card) * A := by
    rw [mul_sum,sum_mul]
    refine (sum_le_sum fun I hi => penalty E P hi (hc I (mem_filter.mp hi).1) h).trans ?_
    exact sum_le_sum_of_subset_of_nonneg
      (fun I hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩)
      (fun _ _ _ => Nat.zero_le _)
  have hu := Nat.mul_le_mul_right A hs
  rw [add_mul,mul_comm b,mul_assoc,mul_comm (Fintype.card G),mul_assoc] at hu
  have hd := Nat.mul_le_mul_left (b^k) (account E P hv)
  rw [mul_add] at hd
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hb k)
  exact Nat.le_of_add_le_add_right ((hu.trans hd).trans (Nat.add_le_add_left hp _))

theorem induction {b k : ℕ} (hb : 0 < b) (hc : ∀ I ∈ E, I.card = k+2)
    (hs : ∀ v, b * b^k + (∑ I ∈ E with v ∈ I, (P I).card) ≤ Fintype.card G * b^k)
    (X : Finset V) : grows E P b X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    intro Y hy
    by_cases he : Y = X
    · simp [he]
    obtain ⟨v,hv,hn⟩ := (ssubset_iff_of_subset hy).mp (Finset.ssubset_iff_subset_ne.mpr ⟨hy,he⟩)
    have ht : Y ⊆ X.erase v :=
      fun i hi => mem_erase.mpr ⟨fun hh => hn (hh ▸ hi),hy hi⟩
    have hg := ih _ (erase_ssubset hv)
    have hd : X.card - Y.card = (X.erase v).card - Y.card + 1 := by
      have ha := card_le_card ht
      have hp := card_pos.mpr ⟨v,hv⟩
      rw [card_erase_of_mem hv] at ha ⊢
      omega
    rw [hd,pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left b (hg Y ht)).trans (step E P hv hb hc (hs v) hg)

theorem count (hb : 0 < b) (hc : ∀ I ∈ E, I.card = k+2)
    (hs : ∀ v, b * b^k + (∑ I ∈ E with v ∈ I, (P I).card) ≤ Fintype.card G * b^k)
    (X : Finset V) : b^X.card ≤ (ok E P X).card := by
  have h := induction E P hb hc hs X ∅ (empty_subset _)
  rw [card_empty,Nat.sub_zero] at h
  refine le_trans ?_ h
  apply Nat.le_mul_of_pos_right
  refine card_pos.mpr ⟨fun _ => 0,(mem_pack E P).mpr ⟨fun _ _ => rfl,?_⟩⟩
  intro I hi he
  have := hc I hi
  have hh := card_le_card he
  rw [card_empty] at hh
  omega

end PatternCount
end
end

section
open Finset PatternCount
noncomputable section
namespace ShiftPatterns

variable {V G : Type} [Fintype V] [DecidableEq V] [Fintype G] [AddCommGroup G] [DecidableEq G]
variable (B : V → Finset G) {b k : ℕ}

def difference (I : Finset V) (x : V → G) (u : V × V) : G :=
  if u.1 ∈ I ∧ u.2 ∈ I then x u.1 - x u.2 else 0

def patterns (I : Finset V) : Finset (V × V → G) :=
  (univ.filter fun x : V → G => ∀ i ∈ I, x i ∈ B i).image (difference I)

def solutions (r : ℕ) : Finset (V → G) :=
  univ.filter fun t => ∀ z : G, (univ.filter fun i => z - t i ∈ B i).card < r

def load (r : ℕ) (v : V) :=
  ∑ I ∈ (univ : Finset V).powersetCard r with v ∈ I, (patterns B I).card

theorem no_overlap (r : ℕ) :
    ok (univ.powersetCard r) (patterns B) univ ⊆ solutions B r := by
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,fun z => ?_⟩
  by_contra! hn
  obtain ⟨I,hI⟩ := powersetCard_nonempty.mpr hn
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hI
  apply ((mem_pack _ _).mp hx).2 I (mem_powersetCard.mpr ⟨subset_univ _,hc⟩) (subset_univ _)
  refine mem_image.mpr ⟨fun i => z - x i,
    mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp (hs hi)).2⟩,?_⟩
  funext a
  unfold difference pat
  split
  · exact sub_sub_sub_cancel_left _ _ _
  · rfl

theorem plentiful (hb : 0 < b) (hQ : b ≤ Fintype.card G)
    (hs : ∀ v, load B (k+2) v ≤ (Fintype.card G - b)*b^k) :
    b^(Fintype.card V) ≤ (solutions B (k+2)).card := by
  rw [← card_univ]
  refine le_trans (PatternCount.count _ _ (k := k) hb
    (fun _ hi => (mem_powersetCard.mp hi).2) ?_ _) (card_le_card (no_overlap _ _))
  intro v
  apply (Nat.add_le_add_left (hs v) _).trans
  rw [← add_mul,Nat.add_sub_of_le hQ]

theorem cyclic {q n : ℕ} (C : Fin n → Finset (ZMod (q+1))) (hb : 0 < b)
    (hQ : b ≤ q+1) (hs : ∀ v, load C (k+2) v ≤ (q+1-b)*b^k) :
    ∃ t : Fin n → ZMod (q+1), ∀ z : ZMod (q+1),
      (univ.filter fun i => z - t i ∈ C i).card < k+2 := by
  have h := plentiful C (k := k) hb (by simpa only [ZMod.card] using hQ)
    (by simpa only [ZMod.card] using hs)
  obtain ⟨t,ht⟩ := card_pos.mp ((pow_pos hb _).trans_le h)
  exact ⟨t,(mem_filter.mp ht).2⟩

end ShiftPatterns
end
end

theorem Conjectures.Goldbach.LowOverlapTranslations :
  (by
  classical
  exact ∀ (V G : Type) [Fintype V] [DecidableEq V] [Fintype G] [AddCommGroup G] [DecidableEq G]
    (B : V → Finset G) (k b : ℕ),
    let patterns := fun I : Finset V =>
      (Finset.univ.filter fun x : V → G => ∀ i ∈ I, x i ∈ B i).image
        (fun x (p : V × V) => if p.1 ∈ I ∧ p.2 ∈ I then x p.1 - x p.2 else 0)
    0 < b → b ≤ Fintype.card G →
    (∀ v, (∑ I ∈ (Finset.univ : Finset V).powersetCard (k+2) with v ∈ I, (patterns I).card) ≤
      (Fintype.card G - b)*b^k) →
    b^(Fintype.card V) ≤ (Finset.univ.filter fun t : V → G =>
      ∀ z : G, (Finset.univ.filter fun i => z - t i ∈ B i).card < k+2).card) := by
  intro V G _ _ _ _ _ B k b patterns hb hQ h
  exact ShiftPatterns.plentiful B hb hQ h
