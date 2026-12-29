import Mathlib

namespace Robust
open Finset
abbrev Fam := Finset (Finset ℕ)
def model (n j : ℕ) (P : Finset ℕ) : Fam := (range n).powerset.filter fun X => (X \ P).card ≤ j
def layer (r j : ℕ) (F : Fam) : Fam := F.filter fun X => X.card = r+j
def side (F : Fam) (x y : ℕ) : Fam := F.filter fun X => x ∈ X ∧ y ∉ X
def gap (n r j p : ℕ) := (p-1).choose (r-1) * (n-p-1).choose j
def near (n r j : ℕ) (P : Finset ℕ) (F : Fam) :=
  (layer r j (model n j P) \ layer r j F).card + (layer r j F \ layer r j (model n j P)).card < gap n r j P.card
variable {n r j s a : ℕ} {P Q : Finset ℕ} {F : Fam}


theorem pieces {D E : Finset ℕ} (hP : P ⊆ range n) (hD : D ⊆ P) (hd : D.card ≤ r)
    (j : ℕ) {X Y : Finset ℕ} (hX : X ∈ (P \ D).powersetCard (r-D.card))
    (hY : Y ∈ ((range n \ P) \ E).powersetCard j) :
    let W := D ∪ X ∪ Y
    W ∈ layer r j (model n j P) ∧ D ⊆ W ∧ (W ∩ P).card = r ∧
    (W \ P).card = j ∧ Disjoint (W \ P) E ∧ (W ∩ P) \ D = X ∧ W \ P = Y := by
  obtain ⟨hx,hcx⟩ := mem_powersetCard.mp hX
  obtain ⟨hy,hcy⟩ := mem_powersetCard.mp hY
  intro W
  have hp : D ∪ X ⊆ P := union_subset hD (hx.trans sdiff_subset)
  have hy' : Y ⊆ range n \ P := hy.trans sdiff_subset
  have hi : W ∩ P = D ∪ X := by
    ext z
    simp only [W,mem_inter,mem_union]
    grind
  have ho : W \ P = Y := by
    ext z
    simp only [W,mem_sdiff,mem_union]
    grind
  have hdX : Disjoint D X := disjoint_left.mpr fun _ hh ht => (mem_sdiff.mp (hx ht)).2 hh
  have hYd : Disjoint Y E := disjoint_left.mpr fun _ ht hh => (mem_sdiff.mp (hy ht)).2 hh
  have hc : (W ∩ P).card = r := by rw [hi,card_union_of_disjoint hdX,hcx];omega
  have hco : (W \ P).card = j := by rw [ho,hcy]
  refine ⟨?_,?_,hc,hco,ho.symm ▸ hYd,?_,ho⟩
  · have hw := card_sdiff_add_card_inter W P
    have hsub : W ⊆ range n := union_subset (hp.trans hP) (hy'.trans sdiff_subset)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hsub,hco.le⟩,by omega⟩
  · exact fun x h => mem_union_left _ (mem_union_left _ h)
  · rw [hi]
    ext z
    simp only [mem_sdiff,mem_union]
    grind

theorem many {D E : Finset ℕ} (hP : P ⊆ range n) (hD : D ⊆ P) (hd : D.card ≤ r)
    (_hr : r ≤ P.card) (j : ℕ) :
    ∃ G : Fam, G ⊆ layer r j (model n j P) ∧
      (P.card-D.card).choose (r-D.card) * (n-P.card-E.card).choose j ≤ G.card ∧
      ∀ X ∈ G, D ⊆ X ∧ (X ∩ P).card = r ∧ (X \ P).card = j ∧ Disjoint (X \ P) E := by
  let T := (P \ D).powersetCard (r-D.card) ×ˢ ((range n \ P) \ E).powersetCard j
  let f : Finset ℕ × Finset ℕ → Finset ℕ := fun z => D ∪ z.1 ∪ z.2
  have get (z : Finset ℕ × Finset ℕ) (hz : z ∈ T) :
      f z ∈ layer r j (model n j P) ∧ D ⊆ f z ∧ (f z ∩ P).card = r ∧
      (f z \ P).card = j ∧ Disjoint (f z \ P) E ∧
      (f z ∩ P) \ D = z.1 ∧ f z \ P = z.2 :=
    pieces hP hD hd j (mem_product.mp hz).1 (mem_product.mp hz).2
  refine ⟨T.image f,?_,?_,?_⟩
  · intro Z hZ
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hZ
    exact (get z hz).1
  · have hinj : Set.InjOn f (↑T) := by
      intro z hz w hw he
      obtain ⟨_,_,_,_,_,hi,ho⟩ := get z hz
      obtain ⟨_,_,_,_,_,hi',ho'⟩ := get w hw
      rw [he] at hi ho
      exact Prod.ext (hi.symm.trans hi') (ho.symm.trans ho')
    rw [card_image_iff.mpr hinj]
    dsimp only [T]
    rw [card_product,card_powersetCard,card_powersetCard,card_sdiff_of_subset hD]
    apply Nat.mul_le_mul_left
    apply Nat.choose_le_choose
    have h := card_le_card_sdiff_add_card (s := range n \ P) (t := E)
    rw [card_sdiff_of_subset hP,card_range] at h
    omega
  · intro Z hZ
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hZ
    obtain ⟨_,h1,h2,h3,h4,_⟩ := get z hz
    exact ⟨h1,h2,h3,h4⟩

theorem count_layer (hP : P ⊆ range n) (r j : ℕ) :
    (layer r j (model n j P)).card =
      ∑ k ∈ range (j+1), P.card.choose (r+j-k) * (n-P.card).choose k := by
  have hmap : ((layer r j (model n j P)) : Set (Finset ℕ)).MapsTo
      (fun X => (X \ P).card) ↑(range (j+1)) := by
    intro X hX
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp (mem_filter.mp hX).1).2)
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl (fun k hk => ?_)
  have hkj := Nat.le_of_lt_succ (mem_range.mp hk)
  have hcard : n-P.card = (range n \ P).card := by rw [card_sdiff_of_subset hP,card_range]
  rw [hcard, ← card_powersetCard, ← card_powersetCard,
    ← card_product]
  refine card_bij' (fun X _ => (X ∩ P,X \ P)) (fun z _ => z.1 ∪ z.2) ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨hX,hk'⟩ := mem_filter.mp hX
    obtain ⟨hx,hc⟩ := mem_filter.mp hX
    have hsub := mem_powerset.mp (mem_filter.mp hx).1
    change (X \ P).card = k at hk'
    have hf := card_sdiff_add_card_inter X P
    have hdisj : X \ P ⊆ range n \ P := by
      intro i hi
      exact mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,show (X ∩ P).card = r+j-k by omega⟩,
      mem_powersetCard.mpr ⟨hdisj,hk'⟩⟩
  · rintro ⟨X,Y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hx',hcx⟩ := mem_powersetCard.mp hx
    obtain ⟨hy',hcy⟩ := mem_powersetCard.mp hy
    change X ⊆ P at hx'
    change Y ⊆ range n \ P at hy'
    change X.card = r+j-k at hcx
    change Y.card = k at hcy
    have hsub := union_subset (hx'.trans hP) (hy'.trans sdiff_subset)
    have he : (X ∪ Y) \ P = Y := by ext z; simp only [mem_sdiff,mem_union]; grind
    have hd : Disjoint X Y := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hy' h2)).2 (hx' h1)
    have ho : ((X ∪ Y) \ P).card = k := by rw [he,hcy]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hsub,ho.le.trans hkj⟩,
      by rw [card_union_of_disjoint hd,hcx,hcy]; omega⟩, ho⟩
  · intro X _
    exact (union_comm _ _).trans (sdiff_union_inter X P)
  · rintro ⟨X,Y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    have hx' : X ⊆ P := (mem_powersetCard.mp hx).1
    have hy' : Y ⊆ range n \ P := (mem_powersetCard.mp hy).1
    exact Prod.ext (show (X ∪ Y) ∩ P = X by ext z; simp only [mem_inter,mem_union]; grind)
      (show (X ∪ Y) \ P = Y by ext z; simp only [mem_sdiff,mem_union]; grind)

theorem equicard (hP : P ⊆ range n) (hQ : Q ⊆ range n) (he : Q.card = P.card) (r j : ℕ) :
    (layer r j (model n j P)).card = (layer r j (model n j Q)).card := by
  rw [count_layer hP, count_layer hQ, he]



theorem wsSide (A B : Fam) (x y : ℕ) :
    (side A x y).card ≤ (side B x y).card + (A \ B).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro X hX
  obtain ⟨ha,hxy⟩ := mem_filter.mp hX
  by_cases hb : X ∈ B
  · exact mem_union_left _ (mem_filter.mpr ⟨hb,hxy⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨ha,hb⟩)

theorem freq (hP : P ⊆ range n) (hr : 1 ≤ r) (hn : near n r j P F)
    {x y : ℕ} (hx : x ∈ P) (hy : y ∉ P) (hy' : y ∈ range n)
    (many : ∀ {D E : Finset ℕ}, D ⊆ P → D.card ≤ r → r ≤ P.card →
      ∃ G : Fam, G ⊆ layer r j (model n j P) ∧
        (P.card-D.card).choose (r-D.card) * (n-P.card-E.card).choose j ≤ G.card ∧
        ∀ X ∈ G, D ⊆ X ∧ (X ∩ P).card = r ∧ (X \ P).card = j ∧ Disjoint (X \ P) E) :
    (side (layer r j F) y x).card < (side (layer r j F) x y).card := by
  let A := layer r j (model n j P)
  let B := layer r j F
  change (A \ B).card + (B \ A).card < gap n r j P.card at hn
  have hrP : r ≤ P.card := by
    by_contra! h
    have hp : 0 < P.card := card_pos.mpr ⟨x,hx⟩
    have he : (P.card-1).choose (r-1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [gap,he] at hn
  obtain ⟨G,hG,hGc,hGX⟩ := many (D := {x}) (E := {y})
    (singleton_subset_iff.mpr hx) (by simpa using hr) hrP
  have hgap : gap n r j P.card ≤ G.card := by simpa only [gap,card_singleton] using hGc
  have hg : G ⊆ side A x y := by
    intro X hX
    obtain ⟨hd,_,_,hdis⟩ := hGX X hX
    refine mem_filter.mpr ⟨hG hX, singleton_subset_iff.mp hd,?_⟩
    intro h
    exact disjoint_left.mp hdis (mem_sdiff.mpr ⟨h,hy⟩) (mem_singleton_self _)
  have hxy : y ≠ x ∧ x ∈ range n ∧ y ∈ range n := ⟨by rintro rfl; contradiction,hP hx,hy'⟩
  let f := fun X : Finset ℕ => insert x (X.erase y)
  have hback : ∀ X ∈ side A y x, insert y ((f X).erase x) = X := by
    intro X hX
    obtain ⟨_,hyX,hxX⟩ := mem_filter.mp hX
    unfold f
    rw [erase_insert (show x ∉ X.erase y from fun h => hxX (mem_erase.mp h).2),insert_erase hyX]
  have hinj : Set.InjOn f ↑(side A y x) := by
    intro X hX Y hY he
    exact (hback X hX).symm.trans ((congrArg (fun Z : Finset ℕ => insert y (Z.erase x)) he).trans
      (hback Y hY))
  have hswap : ∀ X ∈ side A y x, f X ∈ side A x y ∧ (f X \ P).card < j := by
    intro X hX
    obtain ⟨ha,hyX,hxX⟩ := mem_filter.mp hX
    obtain ⟨hm,hXc⟩ := mem_filter.mp ha
    obtain ⟨hu,hout⟩ := mem_filter.mp hm
    have hsub := mem_powerset.mp hu
    have hlt : (f X \ P).card < j := by
      have heq : f X \ P = (X \ P).erase y := by
        unfold f
        rw [insert_sdiff_of_mem _ hx]
        ext l
        simp [and_assoc]
      rw [heq]
      exact (card_erase_lt_of_mem (mem_sdiff.mpr ⟨hyX,hy⟩)).trans_le hout
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,hlt.le⟩,?_⟩,
      mem_insert_self _ _,?_⟩,hlt⟩
    · exact insert_subset hxy.2.1 ((erase_subset _ _).trans hsub)
    · unfold f
      rw [card_insert_of_notMem (show x ∉ X.erase y from fun h => hxX (mem_erase.mp h).2),
        card_erase_add_one hyX,hXc]
    · simp [f,hxy.1]
  have hs : (side A y x).image f ∪ G ⊆ side A x y := by
    refine union_subset ?_ hg
    intro Y hY
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
    exact (hswap X hX).1
  have hd : Disjoint ((side A y x).image f) G := by
    apply disjoint_left.mpr
    intro Y hY hYG
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
    exact (hswap X hX).2.ne (hGX _ hYG).2.2.1
  have hC := card_le_card hs
  rw [card_union_of_disjoint hd,card_image_of_injOn hinj] at hC
  have h₁ := wsSide B A y x
  have h₂ := wsSide A B x y
  change (side B y x).card < (side B x y).card
  omega



theorem occCons {t : ℕ} (B : Finset ℕ) (hB : B ∈ F) (X : Fin t → Finset ℕ)
    (hX : ∀ i, X i ∈ F) :
    ∃ Y : Fin (t+1) → Finset ℕ, (∀ i, Y i ∈ F) ∧
      univ.biUnion Y = B ∪ univ.biUnion X := by
  let Y : Fin (t+1) → Finset ℕ := Fin.cons B X
  have h0 : Y 0 = B := Fin.cons_zero _ _
  have hs (i : Fin t) : Y i.succ = X i := Fin.cons_succ _ _ _
  refine ⟨Y, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact h0.symm ▸ hB
    | succ i => rw [hs]; exact hX i
  · ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨i,hi⟩
      cases i using Fin.cases with
      | zero => rw [h0] at hi; exact Or.inl hi
      | succ i => rw [hs] at hi; exact Or.inr ⟨i,hi⟩
    · rintro (h | ⟨i,h⟩)
      · exact ⟨0, by rw [h0]; exact h⟩
      · exact ⟨i.succ, by rw [hs]; exact h⟩

theorem occGrow {E U R : Finset ℕ} (hE : E ⊆ U \ P) :
    (R \ P) ∪ E ⊆ (U ∪ R) \ P := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_union.mpr (.inr ha),hb⟩
  · obtain ⟨ha,hb⟩ := mem_sdiff.mp (hE h)
    exact mem_sdiff.mpr ⟨mem_union.mpr (.inl ha),hb⟩

theorem occFill (hs : 3 ≤ s) (hap : a ≤ P.card)
    (chooseRow : ∀ D E : Finset ℕ, D ⊆ P → D.card = a → E.card ≤ (s-1)*j+1 →
      ∃ X ∈ F, D ⊆ X ∧ (X ∩ P).card = r ∧ (X \ P).card = j ∧ Disjoint (X \ P) E)
    (t : ℕ) (U E : Finset ℕ) (hE : E ⊆ U \ P)
    (hgap : (P \ U).card ≤ t*a) (hsize : E.card + t*j ≤ s*j+1) :
    ∃ X : Fin t → Finset ℕ, (∀ i, X i ∈ F) ∧
      P.card + (E.card + t*j) ≤ (U ∪ univ.biUnion X).card := by
  induction t generalizing U E with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    have hPU : P ⊆ U := sdiff_eq_empty_iff_subset.mp
      (card_eq_zero.mp (by simpa using hgap))
    have hEU : E ⊆ U := hE.trans sdiff_subset
    have hPE : Disjoint P E := Disjoint.mono_right hE disjoint_sdiff
    have hb := card_le_card (union_subset hPU hEU)
    rw [card_union_of_disjoint hPE] at hb
    simp only [Nat.zero_mul, Nat.add_zero]
    exact hb.trans (card_le_card subset_union_left)
  | succ t ih =>
    rw [Nat.succ_mul] at hgap hsize ⊢
    obtain ⟨C,hC,hc⟩ := exists_subset_card_eq
      (show (P \ U).card - t*a ≤ (P \ U).card by omega)
    obtain ⟨D,hCD,hDP,hD⟩ := exists_subsuperset_card_eq (hC.trans sdiff_subset)
      (show C.card ≤ a by omega) hap
    have hEcard : E.card ≤ (s-1)*j + 1 := by
      have hmul : (s-1)*j + j = s*j := by rw [← Nat.succ_mul, show (s-1).succ = s by omega]
      omega
    obtain ⟨B,hB,hDB,_,hb,hdis⟩ := chooseRow D E hDP hD hEcard
    have hrem : (P \ (U ∪ B)).card ≤ t*a := by
      have sub : P \ (U ∪ B) ⊆ (P \ U) \ C := by
        intro x hx
        obtain ⟨hxP,hxN⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxP,fun h => hxN (mem_union.mpr (.inl h))⟩,
          fun h => hxN (mem_union.mpr (.inr (hDB (hCD h))))⟩
      refine (card_le_card sub).trans ?_
      rw [card_sdiff_of_subset hC, hc]
      omega
    have hcard : ((B \ P) ∪ E).card = j + E.card := by rw [card_union_of_disjoint hdis,hb]
    obtain ⟨X,hX,hsz⟩ := ih (U ∪ B) ((B \ P) ∪ E) (occGrow hE) hrem (by rw [hcard]; omega)
    obtain ⟨Y,hY,hYeq⟩ := occCons B hB X hX
    refine ⟨Y,hY,?_⟩
    rw [hYeq, ← union_assoc]
    rw [hcard] at hsz
    omega

theorem containment (hs : 3 ≤ s) (ha : 1 ≤ a) (har : a ≤ r) (hr : r ≤ P.card)
    (hp : P.card ≤ r+(s-2)*a) (hf : F ⊆ (range n).powerset)
    (hsum : ∀ X : Fin s → Finset ℕ, (∀ i, X i ∈ F) → (Finset.univ.biUnion X).card ≤ P.card+s*j)
    (chooseRow : ∀ D E : Finset ℕ, D ⊆ P → D.card = a → E.card ≤ (s-1)*j+1 →
      ∃ X ∈ F, D ⊆ X ∧ (X ∩ P).card = r ∧ (X \ P).card = j ∧ Disjoint (X \ P) E) :
    F ⊆ model n j P := by
  intro A hA
  refine mem_filter.mpr ⟨hf hA,?_⟩
  by_contra! hbad
  obtain ⟨E,hE,hEc⟩ := exists_subset_card_eq (show j+1 ≤ (A \ P).card by omega)
  have hap : a ≤ P.card := har.trans hr
  obtain ⟨x,hx⟩ := card_pos.mp (ha.trans hap)
  obtain ⟨D,_,hD,hDc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
    (by simpa using ha) hap
  have hj : j ≤ (s-1)*j := Nat.le_mul_of_pos_left j (by omega)
  obtain ⟨B,hB,_,hBP,hb,hdis⟩ := chooseRow D E hD hDc (by omega)
  have hrem : (P \ (A ∪ B)).card ≤ (s-2)*a := by
    have hb' := card_sdiff_add_card_inter P B
    rw [inter_comm, hBP] at hb'
    exact (card_le_card (sdiff_subset_sdiff (Subset.refl P) (subset_union_right (s₁ := A) (s₂ := B)))).trans
      (by omega)
  have hcnt : ((B \ P) ∪ E).card + (s-2)*j = s*j+1 := by
    rw [card_union_of_disjoint hdis, hb, hEc]
    have he : (s-2)*j + 2*j = s*j := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  obtain ⟨X,hX,hlo⟩ := occFill hs hap chooseRow (s-2) (A ∪ B) ((B \ P) ∪ E)
    (occGrow hE) hrem hcnt.le
  obtain ⟨Y,hY,hYeq⟩ := occCons B hB X hX
  obtain ⟨Z,hZ,hZeq⟩ := occCons A hA Y hY
  have hsum' : ∀ t : ℕ, t = s → ∀ W : Fin t → Finset ℕ,
      (∀ i, W i ∈ F) → (univ.biUnion W).card ≤ P.card + s*j := by
    rintro t rfl
    exact hsum
  have hup := hsum' _ (by omega) Z hZ
  rw [hZeq,hYeq, ← union_assoc] at hup
  rw [hcnt] at hlo
  omega


theorem compareSide (hP : P ⊆ range n) (hr : 1 ≤ r) (h : near n r j P F)
    {x y : ℕ} (hx : x ∈ P) (hy : y ∉ P) (hy' : y ∈ range n) :
    (side (layer r j F) y x).card < (side (layer r j F) x y).card :=
  freq hP hr h hx hy hy' (fun {_ E} hd ha hb => many (E := E) hP hd ha hb j)

theorem uniqueCore (hP : P ⊆ range n) (hr : 1 ≤ r) (h : near n r j P F)
    (hQ : Q ⊆ range n) (he : Q.card = P.card) (g : near n r j Q F) : P = Q := by
  by_contra ne
  have a : ¬ P ⊆ Q := fun t => ne (eq_of_subset_of_card_le t he.le)
  have b : ¬ Q ⊆ P := fun t => ne (eq_of_subset_of_card_le t he.ge).symm
  obtain ⟨x,hx,hx'⟩ := not_subset.mp a
  obtain ⟨y,hy,hy'⟩ := not_subset.mp b
  exact (compareSide hP hr h hx hy' (hQ hy)).not_ge (compareSide hQ hr g hy hx' (hP hx)).le

theorem loss (sub : F ⊆ model n j P) (r : ℕ) :
    (layer r j (model n j P) \ layer r j F).card +
      (layer r j F \ layer r j (model n j P)).card =
        (layer r j (model n j P)).card - (layer r j F).card := by
  have incl : layer r j F ⊆ layer r j (model n j P) := filter_subset_filter _ sub
  rw [sdiff_eq_empty_iff_subset.mpr incl,card_empty,add_zero,card_sdiff_of_subset incl]

theorem second (hP : P ⊆ range n) (hs : 3 ≤ s) (ha : 1 ≤ a) (har : a ≤ r)
    (hr : r ≤ P.card) (hp : P.card ≤ r+(s-2)*a) (hf : F ⊆ (range n).powerset)
    (hsum : ∀ X : Fin s → Finset ℕ, (∀ i, X i ∈ F) → (univ.biUnion X).card ≤ P.card+s*j)
    (hm : (layer r j (model n j P) \ F).card <
      (P.card-a).choose (r-a) * (n-P.card-((s-1)*j+1)).choose j) :
    F ⊆ model n j P ∧ near n r j P F ∧
      ∀ Q ⊆ range n, Q.card = P.card → F ⊆ model n j Q → P = Q := by
  have sub : F ⊆ model n j P := by
    apply containment hs ha har hr hp hf hsum
    intro D E hD hda he
    obtain ⟨G,g1,g2,g3⟩ := many (E := E) hP hD (hda.le.trans har) hr j
    rw [hda] at g2
    have low : (layer r j (model n j P) \ F).card < G.card :=
      hm.trans_le ((Nat.mul_le_mul_left _ (Nat.choose_le_choose j
        (Nat.sub_le_sub_left he (n-P.card)))).trans g2)
    have ex : ∃ X ∈ G, X ∈ F := by
      by_contra! bad
      exact low.not_ge (card_le_card (fun X hX => mem_sdiff.mpr ⟨g1 hX,bad X hX⟩))
    obtain ⟨X,hX,hF⟩ := ex
    exact ⟨X,hF,g3 X hX⟩
  have hcnt : (P.card-a).choose (r-a) ≤ (P.card-1).choose (r-1) := by
    rw [← Nat.choose_symm (show r-a ≤ P.card-a by omega),
        ← Nat.choose_symm (show r-1 ≤ P.card-1 by omega),
        show P.card-a-(r-a) = P.card-1-(r-1) by omega]
    exact Nat.choose_le_choose _ (by omega)
  have hmiss : layer r j (model n j P) \ layer r j F = layer r j (model n j P) \ F := by
    ext X
    simp only [mem_sdiff,layer,mem_filter]
    tauto
  have hn : near n r j P F := by
    unfold near
    have incl : layer r j F ⊆ layer r j (model n j P) := filter_subset_filter _ sub
    rw [hmiss,sdiff_eq_empty_iff_subset.mpr incl,card_empty,add_zero]
    exact hm.trans_le (Nat.mul_le_mul hcnt (Nat.choose_le_choose _ (by omega)))
  refine ⟨sub,hn,?_⟩
  intro Q hQ he hsub
  apply uniqueCore hP (ha.trans har) hn hQ he
  unfold near at hn ⊢
  rw [loss sub] at hn
  rw [loss hsub, ← equicard hP hQ he r j, he]
  exact hn
end Robust

theorem Conjectures.ArxivProblems.RobustCoreDecoding : (by
  classical
  exact ∀ (n r j : ℕ) (P : Finset ℕ) (F : Finset (Finset ℕ)), P ⊆ Finset.range n → 1 ≤ r →
    let pick := fun (G : Finset (Finset ℕ)) (D : Finset ℕ → Prop) => G.filter D
    let U := (Finset.range n).powerset
    let B := fun (Q : Finset ℕ) => pick U (fun X => (X \ Q).card ≤ j)
    let L := fun G => pick G (fun X => X.card = r+j)
    let p := P.card
    let near := fun Q : Finset ℕ =>
      (L (B Q) \ L F).card + (L F \ L (B Q)).card <
        (Q.card-1).choose (r-1) * (n-Q.card-1).choose j
    let c := fun (x y : ℕ) => (pick (L F) (fun X => x ∈ X ∧ y ∉ X)).card
    (near P → (∀ x ∈ P, ∀ y ∉ P, y ∈ Finset.range n → c y x < c x y) ∧
      (∀ Q ⊆ Finset.range n, Q.card = p → near Q → P = Q)) ∧
    (∀ s a : ℕ, 3 ≤ s → 1 ≤ a → a ≤ r → r ≤ p → p ≤ r+(s-2)*a →
      F ⊆ U → (∀ X : Fin s → Finset ℕ, (∀ i, X i ∈ F) → (Finset.univ.biUnion X).card ≤ p+s*j) →
      (L (B P) \ F).card < (p-a).choose (r-a) * (n-p-((s-1)*j+1)).choose j →
      F ⊆ B P ∧ near P ∧ ∀ Q ⊆ Finset.range n, Q.card = p → F ⊆ B Q → P = Q)) := by
  classical
  intro n r j P F hP hr pick U B L p near c
  have hB : B = Robust.model n j := by
    funext Q
    ext X
    simp [B, U, pick, Robust.model]
  have hL : L = Robust.layer r j := by
    funext G
    ext X
    simp [L, pick, Robust.layer]
  have hc : c = fun x y => (Robust.side (Robust.layer r j F) x y).card := by
    funext x y
    dsimp [c]
    congr 1
    ext X
    simp [pick,hL,Robust.side]
  have hn' : near = fun Q => Robust.near n r j Q F := by
    funext Q
    simp only [near,hL,hB,Robust.near,Robust.gap]
  rw [hc,hn',hL,hB]
  constructor
  · intro hn
    exact ⟨fun _ hx _ hy hy' => Robust.compareSide hP hr hn hx hy hy',
      fun _ hQ he h => Robust.uniqueCore hP hr hn hQ he h⟩
  · intro s a hs ha har hpr hp hf hsum hm
    exact Robust.second (j := j) hP hs ha har hpr hp hf hsum hm
