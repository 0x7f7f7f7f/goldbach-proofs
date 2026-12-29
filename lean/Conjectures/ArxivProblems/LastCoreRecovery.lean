import Mathlib

namespace LCShift
open Finset
open scoped Classical

def family (n j : ℕ) (Q : Finset ℕ) : Finset (Finset ℕ) :=
  (range n).powerset.filter (fun X => (X \ Q).card ≤ j)
def layer (r j : ℕ) (G : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  G.filter (fun X => X.card = r+j)
def near (n r j : ℕ) (F : Finset (Finset ℕ)) (Q : Finset ℕ) : Prop :=
  (layer r j (family n j Q) \ layer r j F).card +
    (layer r j F \ layer r j (family n j Q)).card <
    (Q.card-1).choose (r-1) * (n-Q.card-1).choose j
def freq (r j : ℕ) (F : Finset (Finset ℕ)) (x y : ℕ) : ℕ :=
  ((layer r j F).filter (fun X => x ∈ X ∧ y ∉ X)).card
def rows (n r j : ℕ) (P A D : Finset ℕ) :=
  (layer r j (family n j P)).filter (fun X => A ⊆ X ∧ (X \ P).card = j ∧ Disjoint X D)

theorem many {n r j : ℕ} {P A D : Finset ℕ} (hp : P ⊆ range n)
    (ha : A ⊆ P) (hd : D ⊆ range n) (hpd : Disjoint P D) (hr : A.card ≤ r) :
    (P.card-A.card).choose (r-A.card) * (n-P.card-D.card).choose j ≤ (rows n r j P A D).card := by
  let I := powersetCard (r-A.card) (P \ A)
  let O := powersetCard j ((range n \ P) \ D)
  let W := I ×ˢ O
  let f := fun z : Finset ℕ × Finset ℕ => (A ∪ z.1) ∪ z.2
  have hd' : D ⊆ range n \ P := fun i hi =>
    mem_sdiff.mpr ⟨hd hi,fun hh => disjoint_left.mp hpd hh hi⟩
  have hw : W.card = (P.card-A.card).choose (r-A.card) * (n-P.card-D.card).choose j := by
    unfold W I O
    rw [card_product,card_powersetCard,card_powersetCard,card_sdiff_of_subset ha,
      card_sdiff_of_subset hd',card_sdiff_of_subset hp,card_range]
  have props (z) (hz : z ∈ W) :
      f z ∈ rows n r j P A D ∧ (f z \ P) = z.2 ∧ (f z ∩ P) \ A = z.1 := by
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    obtain ⟨in1,c1⟩ := mem_powersetCard.mp h1
    obtain ⟨in2,c2⟩ := mem_powersetCard.mp h2
    have ai : A ∪ z.1 ⊆ P := union_subset ha (in1.trans sdiff_subset)
    have sub : z.2 ⊆ range n \ P := in2.trans sdiff_subset
    have dis : Disjoint (A ∪ z.1) z.2 :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (sub h')).2 (ai h)
    have dis' : Disjoint A z.1 :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (in1 h')).2 h
    have hdiff : f z \ P = z.2 := by
      ext i
      constructor
      · intro h
        obtain ⟨h,hn⟩ := mem_sdiff.mp h
        exact (mem_union.mp h).resolve_left (fun e => hn (ai e))
      · exact fun h => mem_sdiff.mpr ⟨mem_union_right _ h,(mem_sdiff.mp (sub h)).2⟩
    have inside : (f z ∩ P) \ A = z.1 := by
      ext i
      constructor
      · intro h
        obtain ⟨h,hn⟩ := mem_sdiff.mp h
        obtain ⟨hf,hp'⟩ := mem_inter.mp h
        exact (mem_union.mp ((mem_union.mp hf).resolve_right
          (fun hh => (mem_sdiff.mp (sub hh)).2 hp'))).resolve_left hn
      · intro h
        obtain ⟨ho,hn⟩ := mem_sdiff.mp (in1 h)
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_union_left _ (mem_union_right _ h),ho⟩,hn⟩
    have hc : (f z).card = r+j := by
      unfold f
      rw [card_union_of_disjoint dis,card_union_of_disjoint dis',c1,c2]
      omega
    have df : Disjoint (f z) D := by
      apply disjoint_left.mpr
      intro x hx hD
      rcases mem_union.mp hx with e|e
      · exact disjoint_left.mp hpd (ai e) hD
      · exact (mem_sdiff.mp (in2 e)).2 hD
    have fn' : f z ⊆ range n := union_subset (ai.trans hp) (sub.trans sdiff_subset)
    have af : A ⊆ f z := fun _ h => mem_union_left _ (mem_union_left _ h)
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fn',?_⟩,hc⟩,
      af,?_,df⟩,hdiff,inside⟩ <;> rw [hdiff,c2]
  rw [← hw]
  refine card_le_card_of_injOn f (fun z hz => (props z hz).1) ?_
  intro a ha b hb h
  apply Prod.ext
  · rw [← (props _ ha).2.2,← (props _ hb).2.2,h]
  · rw [← (props _ ha).2.1,← (props _ hb).2.1,h]

theorem obstruct {n r j s a : ℕ} {P : Finset ℕ} {F : Finset (Finset ℕ)}
    (hp : P ⊆ range n) (hs : 3 ≤ s) (ha : 1 ≤ a) (har : a ≤ r) (hr : r ≤ P.card)
    (hbound : P.card ≤ r+(s-2)*a)
    (hu : F ⊆ (range n).powerset)
    (hcap : ∀ X : Fin s → Finset ℕ, (∀ i, X i ∈ F) → (univ.biUnion X).card ≤ P.card+s*j)
    (rich : ∀ A ⊆ P, A.card ≤ a → ∀ D ⊆ range n, Disjoint P D → D.card ≤ (s-1)*j+1 →
      ∃ X ∈ F, X ∈ rows n r j P A D) : F ⊆ family n j P := by
  have _hroom : 1 ≤ n := ha.trans (har.trans (hr.trans ((card_le_card hp).trans_eq (card_range n))))
  intro X hX
  refine mem_filter.mpr ⟨hu hX, ?_⟩
  by_contra! hbad
  obtain ⟨D₀, hd₀, hc₀⟩ := exists_subset_card_eq (s := X \ P) (n := j+1) hbad
  have build (k : ℕ) (hk : k+1 ≤ s) :
      ∃ (Y : Fin (k+1) → Finset ℕ) (D : Finset ℕ),
        (∀ i, Y i ∈ F) ∧ D ⊆ range n ∧ Disjoint P D ∧ D ⊆ univ.biUnion Y ∧
        D.card = (k+1)*j+1 ∧
        (k = 0 ∨ (P \ univ.biUnion Y).card ≤ (s-(k+1))*a) := by
    induction k with
    | zero =>
      refine ⟨fun _ => X, D₀, fun _ => hX, ?_, ?_, ?_, by simpa using hc₀, Or.inl rfl⟩
      · exact hd₀.trans (sdiff_subset.trans (mem_powerset.mp (hu hX)))
      · exact disjoint_left.mpr (fun _ hx hd => (mem_sdiff.mp (hd₀ hd)).2 hx)
      · intro x hx
        exact mem_biUnion.mpr ⟨0, mem_univ _, (mem_sdiff.mp (hd₀ hx)).1⟩
    | succ k ih =>
      obtain ⟨Y, D, hY, hd, hpd, hdu, hdc, hmiss⟩ := ih (by omega)
      let T := P \ univ.biUnion Y
      obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (s := T) (min_le_right a T.card)
      have hAp : A ⊆ P := hA.trans sdiff_subset
      have hdc' : D.card ≤ (s-1)*j+1 := by
        rw [hdc]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right j (by omega)) _
      obtain ⟨Z, hZ, hrow⟩ := rich A hAp (by omega) D hd hpd hdc'
      obtain ⟨hlayer, hAZ, hzj, hzd⟩ := mem_filter.mp hrow
      have hzc := (mem_filter.mp hlayer).2
      let Y' : Fin (k+1+1) → Finset ℕ := Fin.cons (α := fun _ => Finset ℕ) Z Y
      have subZ : Z ⊆ univ.biUnion Y' := by
        intro x hx
        exact mem_biUnion.mpr ⟨0, mem_univ _, hx⟩
      have subY : univ.biUnion Y ⊆ univ.biUnion Y' := by
        intro x hx
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨i.succ, mem_univ _, by simpa only [Y', Fin.cons_succ] using hi⟩
      refine ⟨Y', D ∪ (Z \ P), ?_, ?_, ?_, ?_, ?_, Or.inr ?_⟩
      · intro i
        refine Fin.cases ?_ (fun l => ?_) i
        · exact hZ
        · simpa only [Y', Fin.cons_succ] using hY l
      · exact union_subset hd (sdiff_subset.trans (mem_powerset.mp (hu hZ)))
      · exact disjoint_union_right.mpr ⟨hpd, disjoint_left.mpr
          (fun _ hx hz => (mem_sdiff.mp hz).2 hx)⟩
      · exact union_subset (hdu.trans subY) (sdiff_subset.trans subZ)
      · rw [card_union_of_disjoint (disjoint_of_subset_right sdiff_subset hzd.symm), hdc,
          hzj, Nat.succ_mul (k+1)]
        omega
      · rcases hmiss with rfl | hmiss
        · have hsub : P \ univ.biUnion Y' ⊆ P \ Z := by
            intro x hx
            obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
            exact mem_sdiff.mpr ⟨hx, fun hz => hn (subZ hz)⟩
          have hc := card_sdiff_add_card_inter Z P
          rw [inter_comm] at hc
          have hc' := card_sdiff_add_card_inter P Z
          have := card_le_card hsub
          change (P \ univ.biUnion Y').card ≤ (s-2)*a
          omega
        · have hsub : P \ univ.biUnion Y' ⊆ T \ A := by
            intro x hx
            obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
            exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx, fun hy => hn (subY hy)⟩,
              fun ha' => hn (subZ (hAZ ha'))⟩
          apply (card_le_card hsub).trans
          rw [card_sdiff_of_subset hA, hAc]
          change T.card ≤ _ at hmiss
          rw [show s-(k+1) = (s-(k+1+1))+1 by omega, Nat.succ_mul] at hmiss
          omega
  have final := build (s-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ s by omega)] at final
  obtain ⟨Y, D, hY, _, hpd, hdu, hdc, hmiss⟩ := final
  have hz : (P \ univ.biUnion Y).card = 0 := by
    rw [Nat.sub_self, Nat.zero_mul] at hmiss
    omega
  have hP : P ⊆ univ.biUnion Y := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
  have hc := (card_le_card (union_subset hP hdu)).trans (hcap Y hY)
  rw [card_union_of_disjoint hpd, hdc] at hc
  omega


theorem ample {n r j a B : ℕ} {P : Finset ℕ} {F : Finset (Finset ℕ)}
    (hp : P ⊆ range n) (ha : a ≤ r) (hr : r ≤ P.card)
    (h : (layer r j (family n j P) \ F).card <
      (P.card-a).choose (r-a) * (n-P.card-B).choose j) :
    ∀ A ⊆ P, A.card ≤ a → ∀ D ⊆ range n, Disjoint P D → D.card ≤ B →
      ∃ X ∈ F, X ∈ rows n r j P A D := by
  intro A hA hca D hD hdis hcd
  have hle : (P.card-a).choose (r-a) ≤ (P.card-A.card).choose (r-A.card) := by
    rw [← Nat.choose_symm (show r-a ≤ P.card-a by omega),
        ← Nat.choose_symm (show r-A.card ≤ P.card-A.card by omega),
        show P.card-a-(r-a) = P.card-A.card-(r-A.card) by omega]
    exact Nat.choose_le_choose _ (by omega)
  have hc := (h.trans_le (Nat.mul_le_mul hle
    (Nat.choose_le_choose j (show n-P.card-B ≤ n-P.card-D.card by omega)))).trans_le
      (many hp hA hD hdis (hca.trans ha))
  obtain ⟨X,hX,hn⟩ := exists_mem_notMem_of_card_lt_card hc
  exact ⟨X,by by_contra h0; exact hn (mem_sdiff.mpr ⟨(mem_filter.mp hX).1,h0⟩),hX⟩

end LCShift
namespace LCShift
open Finset
open scoped Classical

theorem exactTail {n k b : ℕ} {P : Finset ℕ} (hp : P ⊆ range n) (hb : b ≤ k) :
    ((range n).powerset.filter fun X => X.card = k ∧ (X \ P).card = b).card =
      P.card.choose (k-b) * (n-P.card).choose b := by
  let W := powersetCard (k-b) P ×ˢ powersetCard b (range n \ P)
  have hc : W.card = P.card.choose (k-b) * (n-P.card).choose b := by
    unfold W
    rw [card_product, card_powersetCard, card_powersetCard, card_sdiff_of_subset hp,
      card_range]
  rw [← hc]
  refine card_bij (fun X _ => (X ∩ P, X \ P)) ?_ ?_ ?_
  · intro X hX
    obtain ⟨hU, hsize, hout⟩ := mem_filter.mp hX
    have hi := card_sdiff_add_card_inter X P
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, by change (X ∩ P).card = k-b; omega⟩,
      mem_powersetCard.mpr ⟨?_, hout⟩⟩
    intro x hx
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_powerset.mp hU hx, hn⟩
  · intro X _ Y _ he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    exact (sdiff_union_inter X P).symm.trans (by rw [h1, h2, sdiff_union_inter])
  · rintro ⟨A, B⟩ h
    obtain ⟨hA, hB⟩ := mem_product.mp h
    obtain ⟨ha, hca⟩ := mem_powersetCard.mp hA
    obtain ⟨hb', hcb⟩ := mem_powersetCard.mp hB
    change A.card = k-b at hca
    change B.card = b at hcb
    have hd : Disjoint A B :=
      disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (hb' hy)).2 (ha hx))
    have he : (A ∪ B) \ P = B := by
      ext x
      constructor
      · intro h
        obtain ⟨hx, hn⟩ := mem_sdiff.mp h
        exact (mem_union.mp hx).resolve_left (fun h => hn (ha h))
      · exact fun h => mem_sdiff.mpr ⟨mem_union_right _ h, (mem_sdiff.mp (hb' h)).2⟩
    have hf : (A ∪ B) ∩ P = A := by
      ext x
      constructor
      · intro h
        obtain ⟨hx, hp'⟩ := mem_inter.mp h
        exact (mem_union.mp hx).resolve_right (fun h => (mem_sdiff.mp (hb' h)).2 hp')
      · exact fun h => mem_inter.mpr ⟨mem_union_left _ h, ha h⟩
    refine ⟨A ∪ B, mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset (ha.trans hp) (hb'.trans sdiff_subset)), ?_, by rw [he, hcb]⟩, Prod.ext hf he⟩
    · rw [card_union_of_disjoint hd]
      omega

theorem fullCount {n k j : ℕ} {P : Finset ℕ} (hp : P ⊆ range n) (hj : j ≤ k) :
    ((family n j P).filter fun X => X.card = k).card =
      ∑ b ∈ range (j+1), P.card.choose (k-b) * (n-P.card).choose b := by
  let W := (range n).powerset.filter fun X => X.card = k
  have hW : (family n j P).filter (fun X => X.card = k) =
      W.filter (fun X => (X \ P).card ∈ range (j+1)) := by
    ext X
    simp only [family, W, mem_filter, mem_range, Nat.lt_succ_iff]
    exact and_right_comm
  rw [hW, ← sum_card_fiberwise_eq_card_filter W (range (j+1)) (fun X => (X \ P).card)]
  apply sum_congr rfl
  intro b hb
  unfold W
  rw [filter_filter, exactTail hp ((Nat.le_of_lt_succ (mem_range.mp hb)).trans hj)]

theorem familyUnion {n s j : ℕ} {P : Finset ℕ} (X : Fin s → Finset ℕ)
    (hX : ∀ i, X i ∈ family n j P) : (univ.biUnion X).card ≤ P.card + s*j := by
  let T := fun i => X i \ P
  have hs : univ.biUnion X ⊆ P ∪ univ.biUnion T := by
    intro x hx
    by_cases h : x ∈ P
    · exact mem_union_left _ h
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hx, h⟩⟩)
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  have h : (∑ i, (T i).card) ≤ ∑ _i : Fin s, j :=
    sum_le_sum (fun i _ => (mem_filter.mp (hX i)).2)
  simpa using h

theorem finish {n s q k j p M E D : ℕ} (hq : q<n) (hj : j≤k) (hp : p+s*j=q)
    (hM : M = ∑ b ∈ range (j+1), p.choose (k-b) * (n-p).choose b)
    (hfirst : ∀ F : Finset (Finset ℕ), (F ⊆ (range n).powerset ∧
        ∀ X : Fin s → Finset ℕ, (∀ i, X i ∈ F) → (univ.biUnion X).card ≤ q) →
      M+E < (F.filter fun X => X.card=k).card+D →
      ∃ P ⊆ range n, P.card=p ∧ F ⊆ family n j P) :
    E < D →
    ((family n j (range p)) ⊆ (range n).powerset ∧
      ∀ X : Fin s → Finset ℕ, (∀ i, X i ∈ family n j (range p)) →
        (univ.biUnion X).card ≤ q) ∧
    ((family n j (range p)).filter fun X => X.card=k).card = M ∧
    ∀ F : Finset (Finset ℕ), (F ⊆ (range n).powerset ∧
      ∀ X : Fin s → Finset ℕ, (∀ i, X i ∈ F) → (univ.biUnion X).card ≤ q) →
      (F.filter fun X => X.card=k).card ≤ M ∧
        ((F.filter fun X => X.card=k).card = M ↔ ∃ P ⊆ range n, P.card=p ∧
          F ⊆ family n j P ∧ (F.filter fun X => X.card=k) =
            ((family n j P).filter fun X => X.card=k)) := by
  intro hED
  have hc (P : Finset ℕ) (hP : P ⊆ range n) (hcP : P.card = p) :
      ((family n j P).filter fun X => X.card=k).card = M := by
    rw [fullCount hP hj, hcP, hM]
  refine ⟨⟨filter_subset _ _, ?_⟩, hc (range p) (range_mono (by omega)) (card_range p), ?_⟩
  · intro X hX
    have hl := familyUnion X hX
    rw [card_range, hp] at hl
    exact hl
  intro F hF
  have ht (hle : M ≤ (F.filter fun X => X.card=k).card) :
      ∃ P ⊆ range n, P.card=p ∧ F ⊆ family n j P ∧ (F.filter fun X => X.card=k) =
          ((family n j P).filter fun X => X.card=k) := by
    obtain ⟨P, hP, hcP, hsub⟩ := hfirst F hF (by omega)
    refine ⟨P, hP, hcP, hsub, eq_of_subset_of_card_le (filter_subset_filter _ hsub) ?_⟩
    rw [hc P hP hcP]
    exact hle
  have heq (hle : M ≤ (F.filter fun X => X.card=k).card) :
      (F.filter fun X => X.card=k).card = M := by
    obtain ⟨P, hP, hcP, _, he⟩ := ht hle
    rw [he, hc P hP hcP]
  refine ⟨?_, fun he => ht he.ge, ?_⟩
  · rcases le_total (F.filter fun X => X.card=k).card M with h | h
    · exact h
    · exact (heq h).le
  · rintro ⟨P, hP, hcP, _, he⟩
    rw [he, hc P hP hcP]

end LCShift

namespace LCShift
open Finset
open scoped Classical

theorem moreInTail {s q k j : ℕ} {X : Finset ℕ} (hs : 3 ≤ s)
    (hk : k ≤ q) (hj : j = (q-k)/(s-1)) (hx : X.card = k)
    (hno : ¬ ∃ i ≤ j, (X \ range (q-s*i)).card = i) :
    ∀ i < k, i < (X \ range (q-s*i)).card := by
  intro i
  induction i with
  | zero =>
    intro _
    exact Nat.pos_of_ne_zero (fun he => hno ⟨0, Nat.zero_le _, he⟩)
  | succ i ih =>
    intro hi
    by_cases hle : i+1 ≤ j
    · have sub : range (q-s*(i+1)) ⊆ range (q-s*i) := by
        apply range_mono
        rw [Nat.mul_succ]
        omega
      have ht := card_le_card (sdiff_subset_sdiff (Subset.refl X) sub)
      have := ih (by omega)
      exact lt_of_le_of_ne (by omega) (fun he => hno ⟨i+1, hle, he.symm⟩)
    · have hdiv : (q-k)/(s-1) < i+1 := by omega
      have hmul := (Nat.div_lt_iff_lt_mul (show 0 < s-1 by omega)).mp hdiv
      rw [mul_comm, Nat.sub_mul, one_mul] at hmul
      have hcard := card_le_card_sdiff_add_card (s := X) (t := range (q-s*(i+1)))
      rw [card_range] at hcard
      omega

theorem tailSwap {X : Finset ℕ} {x y t : ℕ} (hx : x ∉ X) (hy : y ∈ X)
    (ht : t ≤ x) (hxy : x < y) :
    (insert x (X.erase y) \ range t).card = (X \ range t).card := by
  have hxt : x ∉ range t := fun h => (not_lt_of_ge ht) (mem_range.mp h)
  have hyt : y ∈ X \ range t :=
    mem_sdiff.mpr ⟨hy, fun h => (not_lt_of_ge (ht.trans hxy.le)) (mem_range.mp h)⟩
  have herase : X.erase y \ range t = (X \ range t).erase y := by
    ext z
    simp only [mem_sdiff, mem_erase, and_assoc]
  have hne : x ∉ (X \ range t).erase y :=
    fun h => hx (mem_sdiff.mp (mem_erase.mp h).2).1
  rw [insert_sdiff_of_notMem _ hxt, herase, card_insert_of_notMem hne, card_erase_add_one hyt]

theorem coverBucket {s q k : ℕ} {F : Finset (Finset ℕ)}
    (hd : ∀ X ∈ F, ∀ x y : ℕ, x < y → x ∉ X → y ∈ X → insert x (X.erase y) ∈ F)
    {X : Finset ℕ} (hX : X ∈ F) (hmore : ∀ i < k, i < (X \ range (q-s*i)).card)
    (r : Fin s) : ∃ Y ∈ F, (range k).image (fun i => q-(s*i+r.val)) ⊆ Y := by
  let f := fun i => q-(s*i+r.val)
  have step (a : ℕ) (ha : a ≤ k) : ∃ Y ∈ F, (range a).image f ⊆ Y ∧
      ∀ i, a ≤ i → i < k → i < (Y \ range (q-s*i)).card := by
    induction a with
    | zero =>
      exact ⟨X, hX, by simp, fun i _ => hmore i⟩
    | succ a ih =>
      obtain ⟨Y, hY, hsub, htail⟩ := ih (by omega)
      rw [range_add_one, image_insert]
      by_cases hx : f a ∈ Y
      · exact ⟨Y, hY, insert_subset hx hsub, fun i hi => htail i (by omega)⟩
      have hfee : ((range a).image f).card ≤ a := card_image_le.trans_eq (card_range a)
      obtain ⟨y, hy, hused⟩ := exists_mem_notMem_of_card_lt_card
        (hfee.trans_lt (htail a le_rfl (by omega)))
      obtain ⟨hyY, hyq⟩ := mem_sdiff.mp hy
      rw [mem_range] at hyq
      have hxy : f a < y := by
        have hne : f a ≠ y := fun e => hx (e.symm ▸ hyY)
        unfold f at *
        omega
      refine ⟨insert (f a) (Y.erase y), hd _ hY _ _ hxy hx hyY, ?_, ?_⟩
      · apply insert_subset (mem_insert_self _ _)
        intro z hz
        have hne : z ≠ y := fun he => hused (he ▸ hz)
        exact mem_insert_of_mem (mem_erase.mpr ⟨hne, hsub hz⟩)
      · intro i hi hik
        have hlow : q-s*i ≤ f a := by
          have h1 := Nat.mul_le_mul_left s hi
          rw [Nat.mul_succ] at h1
          have h2 := r.isLt
          unfold f
          omega
        rw [tailSwap hx hyY hlow hxy]
        exact htail i (by omega) hik
  obtain ⟨Y, hY, hy, _⟩ := step k le_rfl
  exact ⟨Y, hY, hy⟩

theorem downBound {n s q k j : ℕ} {F : Finset (Finset ℕ)} (hs : 3 ≤ s) (hq : q<n)
    (hk : k≤q) (hl : q<s*k) (hj : j = (q-k)/(s-1)) (hu : F ⊆ (range n).powerset)
    (hc : ∀ X : Fin s → Finset ℕ, (∀ i, X i ∈ F) → (univ.biUnion X).card ≤ q)
    (hd : ∀ X ∈ F, ∀ x y : ℕ, x < y → x ∉ X → y ∈ X → insert x (X.erase y) ∈ F) :
    ∀ X ∈ F, X.card = k → ∃ i ≤ j, (X \ range (q-s*i)).card = i := by
  intro X hX hx
  by_contra hbad
  have hmore := moreInTail hs hk hj hx hbad
  have hh := coverBucket hd hX hmore
  choose Y hY hcover using hh
  have hsub : univ.biUnion Y ⊆ range n := by
    intro z hz
    obtain ⟨i, _, hzi⟩ := mem_biUnion.mp hz
    exact mem_powerset.mp (hu (hY i)) hzi
  have hlow : range (q+1) ⊆ range n ∩ univ.biUnion Y := by
    intro z hz
    refine mem_inter.mpr ⟨range_mono hq hz, ?_⟩
    rw [mem_range] at hz
    have hpos : 0 < s := by omega
    let r : Fin s := ⟨(q-z) % s, Nat.mod_lt _ hpos⟩
    have hi : (q-z)/s < k := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm]; omega)
    have he : q - (s*((q-z)/s)+r.val) = z := by
      change q - (s*((q-z)/s) + (q-z) % s) = z
      rw [Nat.div_add_mod]
      omega
    exact mem_biUnion.mpr ⟨r, mem_univ _, hcover r (mem_image.mpr ⟨_, mem_range.mpr hi, he⟩)⟩
  rw [inter_eq_right.mpr hsub] at hlow
  have hc' := (card_le_card hlow).trans (hc Y hY)
  rw [card_range] at hc'
  omega

end LCShift

namespace LCShift
open Finset
open scoped Classical

theorem baseCase {n s q k j p M E D : ℕ} {F : Finset (Finset ℕ)}
    (hs : 3 ≤ s) (hq : q<n) (hk : k≤q) (hl : q<s*k) (hj : j = (q-k)/(s-1))
    (hp : p=q-s*j)
    (hM : M=∑ b ∈ range (j+1), p.choose (k-b)*(n-p).choose b)
    (hE : E=∑ i ∈ range j, (n-(q-s*i)).choose i * (q-s*i).choose (k-i))
    (hD : D=(p-1).choose (k-j-1)*(n-p-((s-1)*j+1)).choose j)
    (hu : F ⊆ (range n).powerset)
    (hc : ∀ X : Fin s → Finset ℕ, (∀ i, X i ∈ F) → (univ.biUnion X).card ≤ q)
    (hsize : ∀ X ∈ F, X.card=k)
    (hd : ∀ X ∈ F, ∀ x y : ℕ, x < y → x ∉ X → y ∈ X → insert x (X.erase y) ∈ F)
    (hbig : M+E < F.card+D) : F ⊆ family n j (range p) := by
  have hs1 : 0 < s-1 := by omega
  have hjk : j < k := by
    rw [hj, Nat.div_lt_iff_lt_mul hs1, mul_comm, Nat.sub_mul, one_mul]
    omega
  have hlo : (s-1)*j ≤ q-k := by rw [hj]; exact Nat.mul_div_le _ _
  have hhi : q-k < (s-1)*(j+1) := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul hs1, ← hj]
    omega
  rw [Nat.sub_mul, one_mul] at hlo
  rw [Nat.mul_succ, Nat.sub_mul, one_mul] at hhi
  have hsj : j ≤ s*j := Nat.le_mul_of_pos_left _ (by omega)
  have hpt : p+s*j=q := by omega
  have hr : k-j ≤ (range p).card := by rw [card_range]; omega
  have ha : 1 ≤ k-j := by omega
  have hbound : (range p).card ≤ k-j+(s-2)*1 := by rw [card_range, mul_one]; omega
  have hsub : range p ⊆ range n := range_mono (by omega)
  let G := layer (k-j) j (family n j (range p))
  have hG : G.card = M := by
    unfold G layer
    rw [Nat.sub_add_cancel hjk.le, fullCount hsub hjk.le, card_range, hM]
  let T := fun i => (range n).powerset.filter
    fun X => X.card = k ∧ (X \ range (q-s*i)).card = i
  have hcov : F \ G ⊆ (range j).biUnion T := by
    intro X hX
    obtain ⟨hF, hout⟩ := mem_sdiff.mp hX
    obtain ⟨i, hij, hei⟩ := downBound hs hq hk hl hj hu hc hd X hF (hsize X hF)
    rcases hij.eq_or_lt with h | h
    · subst i
      rw [← hp] at hei
      have hb : X ∈ family n j (range p) := mem_filter.mpr ⟨hu hF, hei.le⟩
      exact (hout (mem_filter.mpr ⟨hb, (hsize X hF).trans (Nat.sub_add_cancel hjk.le).symm⟩)).elim
    · exact mem_biUnion.mpr ⟨i, mem_range.mpr h, mem_filter.mpr ⟨hu hF, hsize X hF, hei⟩⟩
  have hout : (F \ G).card ≤ E := by
    refine (card_le_card hcov).trans (card_biUnion_le.trans ?_)
    rw [hE]
    apply sum_le_sum
    intro i hi
    have hsubi : range (q-s*i) ⊆ range n := range_mono (by omega)
    unfold T
    rw [exactTail hsubi ((mem_range.mp hi).le.trans hjk.le), card_range, mul_comm]
  have hmiss : (G \ F).card < D := by
    have h1 := card_sdiff_add_card_inter F G
    have h2 := card_sdiff_add_card_inter G F
    rw [inter_comm G F] at h2
    omega
  apply obstruct hsub hs (a := 1) le_rfl ha hr hbound hu
  · intro X hX
    rw [card_range, hpt]
    exact hc X hX
  · apply ample hsub ha hr
    rw [card_range, ← hD]
    exact hmiss

end LCShift


namespace LCShift
open Finset
open scoped Classical

theorem pairFull {n r j s y : ℕ} {P X Z : Finset ℕ} {G : Finset (Finset ℕ)}
    (hp : P ⊆ range n) (hs : 3 ≤ s) (hb : P.card ≤ r+(s-2)) (hy : y ∈ range n)
    (hyp : y ∉ P) (hu : G ⊆ (range n).powerset) (hX : X ∈ G) (hZ : Z ∈ G)
    (hc : X.card = r+j) (ht : (X \ P).card = j) (ht' : (Z \ P).card = j)
    (hd : Disjoint (X \ P) (Z \ P)) (hm : y ∉ X) (hm' : y ∉ Z)
    (rich : ∀ A ⊆ P, A.card ≤ 1 → ∀ D ⊆ range n, Disjoint P D → D.card ≤ (s-1)*j+1 →
      ∃ T ∈ G, T ∈ rows n r j P A D) :
    ∃ V : Fin s → Finset ℕ, (∀ i, V i ∈ G) ∧ (∃ i, V i = X) ∧ (∃ i, V i = Z) ∧
      y ∉ univ.biUnion V ∧ P.card+s*j ≤ (univ.biUnion V).card := by
  have _hspace : P.card < n := by
    have h := card_le_card (insert_subset hy hp)
    rw [card_insert_of_notMem hyp, card_range] at h
    exact h
  have build (k : ℕ) (hk : k+2 ≤ s) :
      ∃ (V : Fin (k+2) → Finset ℕ) (D : Finset ℕ),
        (∀ i, V i ∈ G ∧ y ∉ V i) ∧ (∃ i, V i = X) ∧ (∃ i, V i = Z) ∧
        D ⊆ range n ∧ Disjoint P D ∧ D ⊆ univ.biUnion V ∧ D.card = (k+2)*j ∧
        (P \ univ.biUnion V).card ≤ s-(k+2) := by
    induction k with
    | zero =>
      let V : Fin 2 → Finset ℕ := fun i => if i = 0 then X else Z
      have hx : V 0 = X := by simp [V]
      have hz : V 1 = Z := by simp [V]
      have subX : X ⊆ univ.biUnion V := fun _ h =>
        mem_biUnion.mpr ⟨0, mem_univ _, by rwa [hx]⟩
      have subZ : Z ⊆ univ.biUnion V := fun _ h =>
        mem_biUnion.mpr ⟨1, mem_univ _, by rwa [hz]⟩
      refine ⟨V, (X \ P) ∪ (Z \ P), ?_, ⟨0,hx⟩, ⟨1,hz⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        unfold V
        split
        · exact ⟨hX, hm⟩
        · exact ⟨hZ, hm'⟩
      · exact union_subset (sdiff_subset.trans (mem_powerset.mp (hu hX)))
          (sdiff_subset.trans (mem_powerset.mp (hu hZ)))
      · exact disjoint_union_right.mpr ⟨disjoint_left.mpr
          (fun _ h h' => (mem_sdiff.mp h').2 h),
          disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)⟩
      · exact union_subset (sdiff_subset.trans subX) (sdiff_subset.trans subZ)
      · rw [card_union_of_disjoint hd, ht, ht']
        omega
      · have hsub : P \ univ.biUnion V ⊆ P \ X := by
          intro x h
          obtain ⟨hx', hn⟩ := mem_sdiff.mp h
          exact mem_sdiff.mpr ⟨hx', fun e => hn (subX e)⟩
        have hl := card_sdiff_add_card_inter X P
        rw [inter_comm] at hl
        have hl' := card_sdiff_add_card_inter P X
        apply (card_le_card hsub).trans
        omega
    | succ k ih =>
      obtain ⟨V, D, hV, ⟨i, hi⟩, ⟨l, hl⟩, hD, hpd, hdu, hdc, hmiss⟩ := ih (by omega)
      let U := P \ univ.biUnion V
      obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (s := U) (min_le_right 1 U.card)
      have hAp : A ⊆ P := hA.trans sdiff_subset
      have hd' : Disjoint P (insert y D) := by
        apply disjoint_left.mpr
        intro x hx h
        rcases mem_insert.mp h with rfl | h
        · exact hyp hx
        · exact disjoint_left.mp hpd hx h
      have hdc' : (insert y D).card ≤ (s-1)*j+1 := by
        apply (card_insert_le _ _).trans
        rw [hdc]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right j (by omega)) _
      obtain ⟨T, hT, hrow⟩ := rich A hAp (by omega) (insert y D) (insert_subset hy hD) hd' hdc'
      obtain ⟨_, hAT, htj, htd⟩ := mem_filter.mp hrow
      let V' : Fin (k+2+1) → Finset ℕ := Fin.cons (α := fun _ => Finset ℕ) T V
      have subT : T ⊆ univ.biUnion V' := fun _ h => mem_biUnion.mpr ⟨0, mem_univ _, h⟩
      have subV : univ.biUnion V ⊆ univ.biUnion V' := by
        intro x hx
        obtain ⟨l, _, hl⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨l.succ, mem_univ _, by simpa only [V', Fin.cons_succ] using hl⟩
      refine ⟨V', D ∪ (T \ P), ?_, ⟨i.succ, by simpa only [V', Fin.cons_succ] using hi⟩,
        ⟨l.succ, by simpa only [V', Fin.cons_succ] using hl⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun l => ?_) i
        · exact ⟨hT, fun h => disjoint_left.mp htd h (mem_insert_self _ _)⟩
        · simpa only [V', Fin.cons_succ] using hV l
      · exact union_subset hD (sdiff_subset.trans (mem_powerset.mp (hu hT)))
      · exact disjoint_union_right.mpr ⟨hpd, disjoint_left.mpr
          (fun _ hx ht => (mem_sdiff.mp ht).2 hx)⟩
      · exact union_subset (hdu.trans subV) (sdiff_subset.trans subT)
      · have hdis : Disjoint D (T \ P) := disjoint_left.mpr
          (fun _ h h' => disjoint_left.mp htd (mem_sdiff.mp h').1 (mem_insert_of_mem h))
        rw [card_union_of_disjoint hdis, hdc, htj]
        exact (Nat.succ_mul (k+2) j).symm
      · have hsub : P \ univ.biUnion V' ⊆ U \ A := by
          intro x hx
          obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx, fun hv => hn (subV hv)⟩,
            fun ha => hn (subT (hAT ha))⟩
        apply (card_le_card hsub).trans
        rw [card_sdiff_of_subset hA, hAc]
        change U.card ≤ _ at hmiss
        omega
  have final := build (s-2) (by omega)
  rw [Nat.sub_add_cancel (show 2 ≤ s by omega)] at final
  obtain ⟨V, D, hV, hx, hz, _, hpd, hdu, hdc, hmiss⟩ := final
  refine ⟨V, fun i => (hV i).1, hx, hz, ?_, ?_⟩
  · intro h
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact (hV i).2 hi
  · have hP : P ⊆ univ.biUnion V :=
      sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have hsub : P ∪ D ⊆ univ.biUnion V := union_subset hP hdu
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hpd, hdc] at hle
    exact hle

end LCShift

namespace LCShift
open Finset
open scoped Classical
def Stable (q s : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ X : Fin s → Finset ℕ, (∀ i, X i ∈ F) → (univ.biUnion X).card ≤ q
def Slide (F : Finset (Finset ℕ)) (x y : ℕ) (X : Finset ℕ) : Prop :=
  x ∉ X ∧ y ∈ X ∧ insert x (X.erase y) ∉ F
def slide (F : Finset (Finset ℕ)) (x y : ℕ) (X : Finset ℕ) : Finset ℕ :=
  if x ∉ X ∧ y ∈ X ∧ insert x (X.erase y) ∉ F then insert x (X.erase y) else X
def reduced (F : Finset (Finset ℕ)) (x y : ℕ) := F.image (slide F x y)
def energy (F : Finset (Finset ℕ)) := ∑ X ∈ F, ∑ v ∈ X, v

variable {F G : Finset (Finset ℕ)} {X Y P Q : Finset ℕ} {x y n s q k j r : ℕ}

theorem slide_mem (hm : ¬Slide F x y X) : slide F x y X = X := by unfold Slide at hm; exact ite_eq_right hm

theorem Slide.moved (h : Slide F x y X) : slide F x y X = insert x (X.erase y) := by unfold Slide at h; exact ite_eq_left h

theorem Slide.undo (h : Slide F x y X) :
    insert y ((slide F x y X).erase x) = X := by
  rw [h.moved,erase_insert (by simp [h.1]),insert_erase h.2.1]

theorem slide_inj (F : Finset (Finset ℕ)) (x y : ℕ) :
    Set.InjOn (slide F x y) F := by
  intro X hX Y hY he
  change X ∈ F at hX
  change Y ∈ F at hY
  by_cases hx : Slide F x y X
  · by_cases hy : Slide F x y Y
    · rw [← hx.undo,he,hy.undo]
    · rw [hx.moved,slide_mem hy] at he
      exact (hx.2.2 (he ▸ hY)).elim
  · by_cases hy : Slide F x y Y
    · rw [slide_mem hx,hy.moved] at he
      exact (hy.2.2 (he ▸ hX)).elim
    · rwa [slide_mem hx,slide_mem hy] at he

theorem slide_card (F : Finset (Finset ℕ)) (x y : ℕ) (X : Finset ℕ) :
    (slide F x y X).card = X.card := by
  by_cases h : Slide F x y X
  · rw [h.moved, card_insert_of_notMem (by simp [h.1]),card_erase_of_mem h.2.1]
    have := card_pos.mpr (show X.Nonempty from ⟨_,h.2.1⟩)
    omega
  · rw [slide_mem h]

theorem slide_out (F : Finset (Finset ℕ)) (X : Finset ℕ) {z : ℕ} (hz : z ≠ x) :
    z ∈ slide F x y X → z ∈ X := by
  by_cases h : Slide F x y X
  · rw [h.moved]
    exact fun hz' => mem_of_mem_erase ((mem_insert.mp hz').resolve_left hz)
  · rw [slide_mem h];exact id

theorem slide_energy (h : Slide F x y X) (hX : X ∈ F) (hxy : x < y) :
    energy (reduced F x y) < energy F := by
  unfold energy reduced
  rw [sum_image (slide_inj _ _ _)]
  have dec (Z) (hz : Slide F x y Z) :
      (∑ v ∈ slide F x y Z, v) < ∑ v ∈ Z,v := by
    rw [hz.moved,sum_insert (by simp [hz.1])]
    have hh := sum_erase_add Z (fun v => v) hz.2.1
    omega
  apply sum_lt_sum _ ⟨X,hX,dec X h⟩
  intro Z _
  by_cases hz : Slide F x y Z
  · exact (dec Z hz).le
  · rw [slide_mem hz]

theorem slide_sub (hu : F ⊆ (range n).powerset) (hx : x ∈ range n) :
    reduced F x y ⊆ (range n).powerset := by
  intro T hT
  obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hT
  apply mem_powerset.mpr
  intro v hv
  by_cases he : v = x
  · exact he.symm ▸ hx
  · exact mem_powerset.mp (hu hZ) (slide_out F Z he hv)


theorem Stable.slide_ok (hc : Stable q s F) (hxy : x < y) : Stable q s (reduced F x y) := by
  intro T hT
  choose V hV hv using fun i => mem_image.mp (hT i)
  have hv' : ∀ i, slide F x y (V i) = T i := hv
  let U := univ.biUnion T
  let W := univ.biUnion V
  have sub {v} (hz : v ≠ x) (hn : v ∈ U) : v ∈ W := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hn
    rw [← hv' i] at hi
    exact mem_biUnion.mpr ⟨i,mem_univ _,slide_out F _ hz hi⟩
  by_cases ht : x ∈ U → x ∈ W
  · apply le_trans _ (hc V hV)
    apply card_le_card
    intro v hv
    by_cases he : v = x
    · subst v; exact ht hv
    · exact sub he hv
  push Not at ht
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht.1
  rw [← hv' i] at hi
  have miss (j) : x ∉ V j := fun h => ht.2 (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)
  have hact : Slide F x y (V i) := by
    by_contra h
    rw [slide_mem h] at hi
    exact miss i hi
  have hy : y ∈ W := mem_biUnion.mpr ⟨i,mem_univ _,hact.2.1⟩
  by_cases hm : y ∈ U
  · obtain ⟨k,_,hk⟩ := mem_biUnion.mp hm
    rw [← hv' k] at hk
    have hfix : ¬Slide F x y (V k) := by
      intro ha
      rw [ha.moved] at hk
      exact (mem_erase.mp ((mem_insert.mp hk).resolve_left hxy.ne')).1 rfl
    rw [slide_mem hfix] at hk
    have hki : i ≠ k := fun he => hfix (he ▸ hact)
    let Z := fun l => if l = k then insert x ((V k).erase y) else V l
    have hz (l) : Z l ∈ F := by
      dsimp only [Z]
      split
      · exact by_contra fun hn => hfix ⟨miss k,hk,hn⟩
      · exact hV _
    apply le_trans _ (hc Z hz)
    apply card_le_card
    intro v hv
    by_cases he : v = x
    · subst v; exact mem_biUnion.mpr ⟨k,mem_univ _,by simp [Z]⟩
    by_cases hey : v = y
    · subst v; exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa only [Z,ite_eq_right hki] using hact.2.1⟩
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp (sub he hv)
    refine mem_biUnion.mpr ⟨l,mem_univ _,?_⟩
    by_cases hlk : l = k
    · subst l; simp [Z,hey,hl]
    · simpa only [Z,ite_eq_right hlk] using hl
  · have hle : U.erase x ⊆ W.erase y := by
      intro v hv
      obtain ⟨he,hv⟩ := mem_erase.mp hv
      exact mem_erase.mpr ⟨fun e => hm (e ▸ hv),sub he hv⟩
    have h1 := card_le_card hle
    rw [card_erase_of_mem ht.1,card_erase_of_mem hy] at h1
    have h2 := card_pos.mpr (show W.Nonempty from ⟨y,hy⟩)
    have h3 : W.card ≤ q := hc V hV
    change U.card ≤ q
    omega


def Rich (n s j r : ℕ) (P : Finset ℕ) (G : Finset (Finset ℕ)) : Prop :=
  ∀ A ⊆ P, A.card ≤ 1 → ∀ D ⊆ range n, Disjoint P D → D.card ≤ (s-1)*j+1 →
    ∃ T ∈ G, T ∈ rows n r j P A D

theorem twoColors {Z : Finset ℕ} (hp : P ⊆ range n) (hs : 3 ≤ s)
    (hb : P.card ≤ r+(s-2)) (hy : y ∈ range n) (hyp : y ∉ P)
    (hu : reduced F x y ⊆ (range n).powerset)
    (hc : Stable (P.card+s*j) s F)
    (hX : X ∈ F) (hZ : Z ∈ F) (hx : Slide F x y X) (hz : ¬Slide F x y Z)
    (hzx : x ∈ Z) (hzy : y ∉ Z)
    (hsize : X.card = r+j) (ht : (slide F x y X \ P).card = j)
    (ht' : (Z \ P).card = j)
    (hd : Disjoint (slide F x y X \ P) (Z \ P))
    (rich : Rich n s j r P (reduced F x y)) : False := by
  have hX' : slide F x y X ∈ reduced F x y := mem_image_of_mem _ hX
  have hZ' : Z ∈ reduced F x y := mem_image.mpr ⟨Z,hZ,slide_mem hz⟩
  have hxy : y ≠ x := fun e => hx.1 (e ▸ hx.2.1)
  have hym : y ∉ slide F x y X := by rw [hx.moved];simp [hxy]
  obtain ⟨V,hV,⟨i,hi⟩,⟨k,hk⟩,hyV,hvc⟩ :=
    pairFull hp hs hb hy hyp hu hX' hZ' ((slide_card _ _ _ _).trans hsize) ht ht' hd hym hzy rich
  choose W hW hw using fun i => mem_image.mp (hV i)
  have eqi : W i = X := slide_inj F x y (hW i) hX ((hw i).trans hi)
  have eqk : W k = Z := slide_inj F x y (hW k) hZ ((hw k).trans (hk.trans (slide_mem hz).symm))
  have big : insert y (univ.biUnion V) ⊆ univ.biUnion W := by
    intro z hz'
    rcases mem_insert.mp hz' with rfl|hv
    · exact mem_biUnion.mpr ⟨i,mem_univ _,eqi.symm ▸ hx.2.1⟩
    by_cases he : z = x
    · subst z; exact mem_biUnion.mpr ⟨k,mem_univ _,eqk.symm ▸ hzx⟩
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hv
    rw [← hw l] at hl
    exact mem_biUnion.mpr ⟨l,mem_univ _,slide_out F _ he hl⟩
  have hh := (card_le_card big).trans (hc W hW)
  rw [card_insert_of_notMem hyV] at hh
  omega


end LCShift

namespace LCShift
open Finset
open scoped Classical

theorem oneMore {A B : Finset ℕ} {z j : ℕ} (ha : j < A.card) (hb : B.card ≤ j)
    (hz : z ∉ B) (hsub : A ⊆ insert z B) : A = insert z B ∧ B.card = j := by
  have h := card_le_card hsub
  rw [card_insert_of_notMem hz] at h
  exact ⟨eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hz]; omega), by omega⟩

theorem blue {n j x y : ℕ} {P X : Finset ℕ} {F : Finset (Finset ℕ)} (hxy : x<y)
    (hu : F ⊆ (range n).powerset) (hg : reduced F x y ⊆ family n j P)
    (hX : X ∈ F) (hbad : X ∉ family n j P) :
    x ∈ P ∧ y ∉ P ∧ Slide F x y X ∧ (slide F x y X \ P).card = j := by
  have hg' := hg (mem_image_of_mem (slide F x y) hX)
  have hm : Slide F x y X := by
    by_contra h
    rw [slide_mem h] at hg'
    exact hbad hg'
  have ha : j < (X \ P).card :=
    lt_of_not_ge (fun h => hbad (mem_filter.mpr ⟨hu hX, h⟩))
  have hb : (slide F x y X \ P).card ≤ j := (mem_filter.mp hg').2
  have hy : y ∉ slide F x y X \ P := by simp [hm.moved, hxy.ne']
  have hsub : X \ P ⊆ insert y (slide F x y X \ P) := by
    intro z hz
    obtain ⟨hzX, hzP⟩ := mem_sdiff.mp hz
    by_cases he : z = y
    · exact mem_insert.mpr (Or.inl he)
    rw [hm.moved]
    exact mem_insert_of_mem (mem_sdiff.mpr
      ⟨mem_insert_of_mem (mem_erase.mpr ⟨he, hzX⟩), hzP⟩)
  obtain ⟨he, hc⟩ := oneMore ha hb hy hsub
  refine ⟨?_, ?_, hm, hc⟩
  · by_contra hn
    have hh : x ∈ X \ P := by
      rw [he, hm.moved]
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_insert_self _ _, hn⟩)
    exact hm.1 (mem_sdiff.mp hh).1
  · exact (mem_sdiff.mp (show y ∈ X \ P by rw [he]; exact mem_insert_self _ _)).2

theorem red {n j x y : ℕ} {P X : Finset ℕ} {F : Finset (Finset ℕ)} (hxy : x<y)
    (hu : F ⊆ (range n).powerset) (hg : reduced F x y ⊆ family n j P)
    (hx : x ∈ P) (hy : y ∉ P) (hX : X ∈ F)
    (hbad : X ∉ family n j (insert y (P.erase x))) :
    ¬Slide F x y X ∧ x ∈ X ∧ y ∉ X ∧ (X \ P).card = j := by
  let Q := insert y (P.erase x)
  have ha : j < (X \ Q).card :=
    lt_of_not_ge (fun h => hbad (mem_filter.mpr ⟨hu hX, h⟩))
  have hb : (slide F x y X \ P).card ≤ j :=
    (mem_filter.mp (hg (mem_image_of_mem (slide F x y) hX))).2
  have hstep (z : ℕ) (hz : z ∈ X \ Q) (hne : z ≠ x) : z ∈ X \ P := by
    obtain ⟨hzX, hzQ⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨hzX, fun hzP =>
      hzQ (mem_insert_of_mem (mem_erase.mpr ⟨hne, hzP⟩))⟩
  have hyQ : y ∈ Q := mem_insert_self _ _
  have hm : ¬Slide F x y X := by
    intro hm
    apply (not_le.mpr ha)
    refine le_trans (card_le_card ?_) hb
    intro z hz
    obtain ⟨hzX, hzQ⟩ := mem_sdiff.mp hz
    have hne : z ≠ x := fun e => hm.1 (e ▸ hzX)
    have hne' : z ≠ y := fun e => hzQ (e.symm ▸ hyQ)
    rw [hm.moved]
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hne', hzX⟩),
      (mem_sdiff.mp (hstep z hz hne)).2⟩
  rw [slide_mem hm] at hb
  have hsub : X \ Q ⊆ insert x (X \ P) := by
    intro z hz
    exact mem_insert.mpr (or_iff_not_imp_left.mpr (hstep z hz))
  have hx' : x ∉ X \ P := fun h => (mem_sdiff.mp h).2 hx
  obtain ⟨he, hc⟩ := oneMore ha hb hx' hsub
  refine ⟨hm, ?_, ?_, hc⟩
  · have hxx : x ∈ X ↔ x ∈ X \ Q := by simp [Q, hxy.ne]
    rw [hxx, he]
    exact mem_insert_self _ _
  · intro hyX
    have hh : y ∈ X \ Q := by
      rw [he]
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨hyX, hy⟩)
    exact (mem_sdiff.mp hh).2 hyQ

end LCShift


namespace LCShift
open Finset
open scoped Classical
variable {F G : Finset (Finset ℕ)} {X Y P Q : Finset ℕ} {x y n s q k j r : ℕ}

theorem unshift (hxy : x < y) (hu : F ⊆ (range n).powerset)
    (hp : P ⊆ range n) (hs : 3 ≤ s) (hb : P.card ≤ r+(s-2))
    (hc : Stable (P.card+s*j) s F)
    (hsize : ∀ U ∈ F, U.card = r+j)
    (hg : reduced F x y ⊆ family n j P)
    (rich : Rich n s j r P (reduced F x y)) :
    ∃ Q ⊆ range n, Q.card = P.card ∧ F ⊆ family n j Q := by
  by_cases h : F ⊆ family n j P
  · exact ⟨P,hp,rfl,h⟩
  obtain ⟨X,hX,hbad⟩ := not_subset.mp h
  obtain ⟨hx,hy,hbX,ht⟩ := blue hxy hu hg hX hbad
  have hy' := mem_powerset.mp (hu hX) hbX.2.1
  have hx' := hp hx
  have hsub := slide_sub (y := y) hu hx'
  refine ⟨insert y (P.erase x),insert_subset hy' ((erase_subset x P).trans hp),?_,?_⟩
  · rw [card_insert_of_notMem (by simp [hy]),card_erase_of_mem hx]
    have := card_pos.mpr (show P.Nonempty from ⟨_,hx⟩)
    omega
  intro Z hZ
  by_contra hz
  obtain ⟨hrZ,hxz,hyz,htz⟩ := red hxy hu hg hx hy hZ hz
  let D := insert y ((slide F x y X \ P) ∪ (Z \ P))
  have hD : D ⊆ range n := insert_subset hy' (union_subset
    (sdiff_subset.trans (mem_powerset.mp (hsub (mem_image_of_mem _ hX))))
    (sdiff_subset.trans (mem_powerset.mp (hu hZ))))
  have hd : Disjoint P D := by
    refine disjoint_insert_right.mpr ⟨hy, disjoint_union_right.mpr ⟨?_,?_⟩⟩ <;>
      exact disjoint_left.mpr fun _ hm hv => (mem_sdiff.mp hv).2 hm
  have hdc : D.card ≤ (s-1)*j+1 := by
    have h1 := card_insert_le y ((slide F x y X \ P) ∪ (Z \ P))
    have h2 := card_union_le (slide F x y X \ P) (Z \ P)
    have h3 := Nat.mul_le_mul_right j (show 2 ≤ s-1 by omega)
    dsimp only [D]
    omega
  obtain ⟨T,hT,hrow⟩ := rich {x} (singleton_subset_iff.mpr hx) (by simp) D hD hd hdc
  obtain ⟨_,hxt,htt,htd⟩ := mem_filter.mp hrow
  have htx := singleton_subset_iff.mp hxt
  have hty : y ∉ T := fun h => disjoint_left.mp htd h (mem_insert_self _ _)
  obtain ⟨V,hV,he⟩ := mem_image.mp hT
  by_cases hm : Slide F x y V
  · rw [← he] at htt htd
    apply twoColors hp hs hb hy' hy hsub hc hV hZ hm hrZ hxz hyz (hsize V hV) htt htz _ rich
    exact disjoint_left.mpr fun z h1 h2 => disjoint_left.mp htd (mem_sdiff.mp h1).1
      (mem_insert_of_mem (mem_union_right _ h2))
  · rw [slide_mem hm] at he
    subst T
    apply twoColors hp hs hb hy' hy hsub hc hX hV hbX hm htx hty (hsize X hX) ht htt _ rich
    exact disjoint_left.mpr fun z h1 h2 => disjoint_left.mp htd (mem_sdiff.mp h2).1
      (mem_insert_of_mem (mem_union_left _ h1))


variable {p M E D : ℕ}

theorem richCase (hjk : j < k) (hr : k-j ≤ p) (hM : M=∑ b ∈ range (j+1), p.choose (k-b)*(n-p).choose b)
    (hD : D=(p-1).choose (k-j-1)*(n-p-((s-1)*j+1)).choose j)
    (hp : P ⊆ range n) (hpc : P.card = p)
    (hsize : ∀ X ∈ F, X.card=k) (hg : F ⊆ family n j P)
    (hbig : M+E < F.card+D) : Rich n s j (k-j) P F := by
  let G := layer (k-j) j (family n j P)
  have hG : G.card = M := by
    unfold G layer
    rw [Nat.sub_add_cancel hjk.le,fullCount hp hjk.le,hpc,hM]
  have hsub : F ⊆ G := fun X hX => mem_filter.mpr
    ⟨hg hX,(hsize _ hX).trans (Nat.sub_add_cancel hjk.le).symm⟩
  apply ample hp (by omega : 1 ≤ k-j) (by omega)
  change (G \ F).card < _
  rw [card_sdiff_of_subset hsub,hpc]
  have := card_le_card hsub
  omega

theorem inductionCase
    (hs : 3 ≤ s) (hq : q<n) (hk : k≤q) (hl : q<s*k) (hj : j = (q-k)/(s-1))
    (hp : p=q-s*j)
    (hM : M=∑ b ∈ range (j+1), p.choose (k-b)*(n-p).choose b)
    (hE : E=∑ i ∈ range j, (n-(q-s*i)).choose i * (q-s*i).choose (k-i))
    (hD : D=(p-1).choose (k-j-1)*(n-p-((s-1)*j+1)).choose j)
    (hu : F ⊆ (range n).powerset) (hc : Stable q s F)
    (hsize : ∀ X ∈ F, X.card=k) (hbig : M+E < F.card+D) :
    ∃ P ⊆ range n, P.card=p ∧ F ⊆ family n j P := by
  have hs1 : 0 < s-1 := by omega
  have hjk : j < k := by
    rw [hj, Nat.div_lt_iff_lt_mul hs1, mul_comm, Nat.sub_mul, one_mul]
    omega
  have hlo : (s-1)*j ≤ q-k := by rw [hj]; exact Nat.mul_div_le _ _
  have hhi : q-k < (s-1)*(j+1) := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul hs1, ← hj]
    omega
  rw [Nat.sub_mul, one_mul] at hlo
  rw [Nat.mul_succ, Nat.sub_mul, one_mul] at hhi
  have hsj : j ≤ s*j := Nat.le_mul_of_pos_left _ (by omega)
  have hpt : p+s*j=q := by omega
  have hr : k-j ≤ (range p).card := by rw [card_range]; omega
  have ha : 1 ≤ k-j := by omega
  have hbound : (range p).card ≤ k-j+(s-2)*1 := by rw [card_range, mul_one]; omega
  have hsub : range p ⊆ range n := range_mono (by omega)
  induction he : energy F using Nat.strong_induction_on generalizing F with
  | ind d ih =>
    by_cases hd : ∀ X ∈ F, ∀ x y : ℕ, x < y → x ∉ X → y ∈ X → insert x (X.erase y) ∈ F
    · exact ⟨_,hsub,card_range p,baseCase hs hq hk hl hj hp hM hE hD hu hc hsize hd hbig⟩
    push Not at hd
    obtain ⟨X,hX,x,y,hxy,hx,hy,hbad⟩ := hd
    have h : Slide F x y X := ⟨hx,hy,hbad⟩
    have hxr : x ∈ range n := mem_range.mpr
      (hxy.trans (mem_range.mp (mem_powerset.mp (hu hX) hy)))
    have hcnt : (reduced F x y).card = F.card := card_image_of_injOn (slide_inj F x y)
    have hsz (Z) (hZ : Z ∈ reduced F x y) : Z.card = k := by
      obtain ⟨Y,hY,rfl⟩ := mem_image.mp hZ
      exact (slide_card _ _ _ _).trans (hsize Y hY)
    have hbig' : M+E < (reduced F x y).card+D := by omega
    obtain ⟨P,hP,hPc,hG⟩ := ih _ ((slide_energy h hX hxy).trans_eq he) (slide_sub hu hxr)
      (hc.slide_ok hxy) hsz hbig' rfl
    rw [card_range] at hr hbound
    have rich := richCase hjk hr hM hD hP hPc hsz hG hbig'
    have hqeq : P.card+s*j=q := by omega
    obtain ⟨Q,hQ,hQc,hF⟩ := unshift hxy hu hP hs (by omega) (by rw [hqeq]; exact hc)
      (fun U hU => (hsize U hU).trans (Nat.sub_add_cancel hjk.le).symm) hG rich
    exact ⟨Q,hQ,hQc.trans hPc,hF⟩


theorem firstCase
    (hs : 3 ≤ s) (hq : q<n) (hk : k≤q) (hl : q<s*k) (hj : j = (q-k)/(s-1))
    (hp : p=q-s*j)
    (hM : M=∑ b ∈ range (j+1), p.choose (k-b)*(n-p).choose b)
    (hE : E=∑ i ∈ range j, (n-(q-s*i)).choose i * (q-s*i).choose (k-i))
    (hD : D=(p-1).choose (k-j-1)*(n-p-((s-1)*j+1)).choose j)
    (F : Finset (Finset ℕ)) (ho : F ⊆ (range n).powerset ∧
      ∀ X : Fin s → Finset ℕ, (∀ i, X i ∈ F) → (univ.biUnion X).card ≤ q)
    (hbig : M+E < (F.filter fun X => X.card=k).card+D) :
    ∃ P ⊆ range n, P.card=p ∧ F ⊆ family n j P := by
  have hs1 : 0 < s-1 := by omega
  have hjk : j < k := by
    rw [hj, Nat.div_lt_iff_lt_mul hs1, mul_comm, Nat.sub_mul, one_mul]
    omega
  have hlo : (s-1)*j ≤ q-k := by rw [hj]; exact Nat.mul_div_le _ _
  have hhi : q-k < (s-1)*(j+1) := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul hs1, ← hj]
    omega
  rw [Nat.sub_mul, one_mul] at hlo
  rw [Nat.mul_succ, Nat.sub_mul, one_mul] at hhi
  have hsj : j ≤ s*j := Nat.le_mul_of_pos_left _ (by omega)
  have hpt : p+s*j=q := by omega
  have hr : k-j ≤ p := by omega
  have ha : 1 ≤ k-j := by omega
  have hbound : p ≤ k-j+(s-2)*1 := by rw [mul_one]; omega
  let G := F.filter fun X => X.card=k
  have hg : G ⊆ F := filter_subset _ _
  have hc : Stable q s G := fun X hX => ho.2 X (fun i => hg (hX i))
  have hsize : ∀ X ∈ G, X.card=k := fun _ hX => (mem_filter.mp hX).2
  obtain ⟨P,hP,hPc,hG⟩ := inductionCase hs hq hk hl hj hp hM hE hD (hg.trans ho.1) hc hsize hbig
  have rich := richCase hjk hr hM hD hP hPc hsize hG hbig
  refine ⟨P,hP,hPc,obstruct hP hs (a := 1) le_rfl ha (by omega) (by omega) ho.1 ?_ ?_⟩
  · intro X hX
    rw [hPc,hpt]
    exact ho.2 X hX
  · intro A hA hAc Z hZ hd hZc
    obtain ⟨U,hU,hu⟩ := rich A hA hAc Z hZ hd hZc
    exact ⟨U,hg hU,hu⟩

end LCShift


theorem Conjectures.ArxivProblems.LastCoreRecovery : (by
  classical
  exact ∀ (n s q : ℕ), 3 ≤ s → q < n →
    let pick := fun (F : Finset (Finset ℕ)) (D : Finset ℕ → Prop) => F.filter D
    let U := (Finset.range n).powerset
    let ok := fun F : Finset (Finset ℕ) => F ⊆ U ∧
      ∀ X : Fin s → Finset ℕ, (∀ i, X i ∈ F) → (Finset.univ.biUnion X).card ≤ q
    let B := fun (P : Finset ℕ) (j : ℕ) => pick U (fun X => (X \ P).card ≤ j)
    let C := fun j : ℕ => B (Finset.range (q-s*j)) j
    ∀ k : ℕ, k ≤ q → q < s*k →
    let j := (q-k)/(s-1)
    let p := q-s*j
    let L := fun F => pick F (fun X => X.card = k)
    let M := ∑ b ∈ Finset.range (j+1), p.choose (k-b) * (n-p).choose b
    let E := ∑ i ∈ Finset.range j, (n-(q-s*i)).choose i * (q-s*i).choose (k-i)
    let D := (p-1).choose (k-j-1) * (n-p-((s-1)*j+1)).choose j
    (∀ F, ok F → M+E < (L F).card+D →
      ∃ P ⊆ Finset.range n, P.card = p ∧ F ⊆ B P j) ∧
    (E < D → ok (C j) ∧ (L (C j)).card = M ∧
      ∀ F, ok F → (L F).card ≤ M ∧
        ((L F).card = M ↔ ∃ P ⊆ Finset.range n, P.card = p ∧ F ⊆ B P j ∧ L F = L (B P j)))) := by
  classical
  intro n s q hs hq pick U ok B C k hk hl j p L M E D
  have hjk : j < k := by
    dsimp only [j]
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < s-1), mul_comm,Nat.sub_mul,one_mul]
    omega
  have hpt : p+s*j=q := by
    have hlo : (s-1)*j ≤ q-k := Nat.mul_div_le _ _
    rw [Nat.sub_mul,one_mul] at hlo
    have hsj : j ≤ s*j := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [p]
    omega
  have h1 := LCShift.firstCase hs hq hk hl (j := j) rfl (p := p) rfl (M := M) rfl
    (E := E) rfl (D := D) rfl
  have h2 := LCShift.finish hq hjk.le hpt (M := M) rfl h1
  have hb (P : Finset ℕ) (v : ℕ) : B P v = LCShift.family n v P := by
    ext X
    simp only [B,pick,U,LCShift.family,Finset.mem_filter]
  have hL (F : Finset (Finset ℕ)) : L F = F.filter (fun X => X.card = k) := by
    ext X
    simp only [L,pick,Finset.mem_filter]
  simp only [C,hb,hL,ok,U]
  exact ⟨h1,h2⟩

