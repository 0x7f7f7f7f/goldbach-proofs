import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/- Single-layer core recovery is adapted from the verified community proof
   Conjectures.ArxivProblems.RobustCoreDecoding
   SHA256 b9caaff5cf4cd3dc5e3e1ca0a1238bd27e6f747bcd1645905573b2526830086f. -/
namespace BlendedCore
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

noncomputable def mass (w : ℕ → ℝ) (F : Fam) := ∑ X ∈ F, w X.card

theorem missing_identity (w : ℕ → ℝ) (B F : Fam) :
    mass w (B \ F) = mass w B - mass w F + mass w (F \ B) := by
  have h1 : B \ F ∪ B ∩ F = B := sdiff_union_inter _ _
  have h2 : F \ B ∪ B ∩ F = F := by rw [inter_comm]; exact sdiff_union_inter _ _
  have e1 := sum_union (f := fun X : Finset ℕ => w X.card)
    (show Disjoint (B \ F) (B ∩ F) from sdiff_disjoint.mono_right inter_subset_right)
  have e2 := sum_union (f := fun X : Finset ℕ => w X.card)
    (show Disjoint (F \ B) (B ∩ F) from sdiff_disjoint.mono_right inter_subset_left)
  rw [h1] at e1
  rw [h2] at e2
  unfold mass
  linarith

theorem layer_budget (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (B F : Fam)
    (T : Finset ℕ) (j : ℕ) :
    ∑ r ∈ T, w (r+j) * ((layer r j B \ F).card : ℝ) ≤ mass w (B \ F) := by
  classical
  let G := fun r => layer r j B \ F
  have sep : (↑T : Set ℕ).PairwiseDisjoint G := by
    intro r _ t _ ne
    refine disjoint_left.mpr fun X hX hY => ne ?_
    have e : X.card = r+j := (mem_filter.mp (mem_sdiff.mp hX).1).2
    have f : X.card = t+j := (mem_filter.mp (mem_sdiff.mp hY).1).2
    omega
  have sub : T.biUnion G ⊆ B \ F := by
    intro X hx
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp hx
    obtain ⟨b,c⟩ := mem_sdiff.mp hr
    exact mem_sdiff.mpr ⟨(mem_filter.mp b).1,c⟩
  calc
    _ = ∑ r ∈ T, ∑ X ∈ G r, w X.card := by
      refine sum_congr rfl fun r _ => ?_
      rw [sum_congr (s₂ := G r) (g := fun _ => w (r+j)) rfl (fun X hx => ?_),
        sum_const,nsmul_eq_mul,mul_comm]
      exact congrArg w (mem_filter.mp (mem_sdiff.mp hx).1).2
    _ = ∑ X ∈ T.biUnion G, w X.card := (sum_biUnion sep).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hw _)

def price (n s p j a r : ℕ) := (p-a).choose (r-a) * (n-p-((s-1)*j+1)).choose j

theorem aggregate (hs : 3 ≤ s) (hP : P ⊆ range n)
    (hf : F ⊆ (range n).powerset)
    (hun : ∀ X : Fin s → Finset ℕ, (∀ i, X i ∈ F) → (univ.biUnion X).card ≤ P.card + s*j)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (M : ℝ)
    (hout : 17*mass w (F \ model n j P) ≤ 8*(M-mass w F))
    (T : Finset ℕ) (a : ℕ → ℕ)
    (good : ∀ r ∈ T, 1 ≤ a r ∧ a r ≤ r ∧ r ≤ P.card ∧ P.card ≤ r+(s-2)*a r)
    (strict : 25*(M-mass w F) < 17*(M-mass w (model n j P)+
        ∑ r ∈ T, w (r+j) * (price n s P.card j (a r) r : ℝ))) :
    ∃ r ∈ T, (layer r j (model n j P) \ F).card < price n s P.card j (a r) r ∧
      F ⊆ model n j P ∧ near n r j P F ∧
      ∀ Q ⊆ range n, Q.card = P.card → F ⊆ model n j Q → P = Q := by
  have ex : ∃ r ∈ T, (layer r j (model n j P) \ F).card < price n s P.card j (a r) r := by
    by_contra! fail
    have le : ∑ r ∈ T, w (r+j) * (price n s P.card j (a r) r : ℝ) ≤
        mass w (model n j P \ F) := by
      apply le_trans _ (layer_budget w hw (model n j P) F T j)
      exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
        ((Nat.cast_le (α := ℝ)).mpr (fail r hr)) (hw _)
    rw [missing_identity] at le
    linarith only [hout,strict,le]
  obtain ⟨r,hr,h⟩ := ex
  obtain ⟨ha,har,hp,hc⟩ := good r hr
  exact ⟨r,hr,h,second hP hs ha har hp hc hf hun h⟩

theorem symmetry (w : ℕ → ℝ) (M : ℝ) (B F : Fam) (best : mass w B ≤ M)
    (out : 17*mass w (F \ B) ≤ 8*(M-mass w F)) :
    17*(mass w (F \ B) + mass w (B \ F)) ≤ 33*(M-mass w F) := by
  rw [missing_identity w B F]
  linarith



abbrev Row := Finset ℕ
def Ok (n s q : ℕ) (F : Fam) :=
  F ⊆ (range n).powerset ∧ ∀ X : Fin s → Row, (∀ i, X i ∈ F) → (univ.biUnion X).card ≤ q
def Down (F : Fam) := ∀ ⦃X⦄, X ∈ F → ∀ ⦃Y : Row⦄,
  (Y.card = X.card ∧ ∀ a, (Y \ range a).card ≤ (X \ range a).card) → Y ∈ F

def sw (u v : ℕ) (X : Row) := X.image (Equiv.swap u v)
variable {u v q : ℕ} {A : Row}

lemma sw_mem {x : ℕ} : x ∈ sw u v A ↔ Equiv.swap u v x ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  exact fun h => mem_image.mpr ⟨_,h,by simp⟩

lemma sw_card (u v : ℕ) (A : Row) : (sw u v A).card = A.card :=
  card_image_of_injective _ (Equiv.swap u v).injective

lemma sw_twice (u v : ℕ) (A : Row) : sw u v (sw u v A) = A := by ext; simp [sw_mem]

lemma sw_out (u v : ℕ) (X P : Row) :
    (sw u v X \ sw u v P).card = (X \ P).card := by
  rw [show sw u v X \ sw u v P = sw u v (X \ P) by ext; simp [sw_mem],sw_card]

lemma sw_range (hu : u ∈ range n) (hv : v ∈ range n) (h : A ⊆ range n) :
    sw u v A ⊆ range n := by
  intro x hx
  by_cases a : x = u
  · exact a ▸ hu
  by_cases b : x = v
  · exact b ▸ hv
  exact h (by simpa [sw_mem,Equiv.swap_apply_of_ne_of_ne a b] using hx)

def slide (u v : ℕ) (F : Fam) (X : Row) :=
  if v ∈ X ∧ u ∉ X ∧ sw u v X ∉ F then sw u v X else X

def shift (u v : ℕ) (F : Fam) := F.image (slide u v F)

lemma move_cases (h : A ∈ shift u v F) :
    A ∈ F ∨ u ∈ A ∧ v ∉ A ∧ sw u v A ∈ F := by
  obtain ⟨B,hb,rfl⟩ := mem_image.mp h
  unfold slide
  split
  · rename_i t
    right
    simp only [sw_mem,Equiv.swap_apply_left,Equiv.swap_apply_right,sw_twice]
    exact ⟨t.1,t.2.1,hb⟩
  exact Or.inl hb

lemma both (h : A ∈ shift u v F) (hv : v ∈ A) : sw u v A ∈ F := by
  obtain ⟨B,hb,rfl⟩ := mem_image.mp h
  by_cases t : v ∈ B ∧ u ∉ B ∧ sw u v B ∉ F
  · rw [slide,ite_eq_left t,sw_twice]
    exact hb
  rw [slide,ite_eq_right t] at hv ⊢
  by_cases hu : u ∈ B
  · have eq : sw u v B = B := by
      ext x
      by_cases a : x = u
      · simp [sw_mem,a,hu,hv]
      by_cases b : x = v
      · simp [sw_mem,b,hu,hv]
      simp [sw_mem,Equiv.swap_apply_of_ne_of_ne a b]
    rwa [eq]
  exact by_contra fun hn => t ⟨hv,hu,hn⟩

lemma shift_ok (h : Ok n s q F) (hu : u ∈ range n) (hv : v ∈ range n) :
    Ok n s q (shift u v F) := by
  constructor
  · intro X hx
    rcases move_cases hx with a|⟨_,_,b⟩
    · exact h.1 a
    have := sw_range hu hv (mem_powerset.mp (h.1 b))
    rw [sw_twice] at this
    exact mem_powerset.mpr this
  intro X hx
  by_cases old : ∀ i, X i ∈ F
  · exact h.2 X old
  push Not at old
  obtain ⟨j,hj⟩ := old
  obtain ⟨uj,nj,gj⟩ := (move_cases (hx j)).resolve_left hj
  let Y i := if sw u v (X i) ∈ F then sw u v (X i) else X i
  have hy (i) : Y i ∈ F := by
    unfold Y
    split
    · assumption
    rename_i hn
    exact (move_cases (hx i)).resolve_right fun t => hn t.2.2
  have inc : sw u v (univ.biUnion X) ⊆ univ.biUnion Y := by
    intro x ex
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ex
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    by_cases e : a = u
    · exact mem_biUnion.mpr ⟨j,mem_univ _,by simp [e,Y,gj,sw_mem,uj]⟩
    refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
    unfold Y
    split
    · exact mem_image_of_mem _ hi
    rename_i hn
    have f : a ≠ v := fun he => hn (both (hx i) (he ▸ hi))
    rwa [Equiv.swap_apply_of_ne_of_ne e f]
  exact (sw_card u v _).symm.le.trans ((card_le_card inc).trans (h.2 Y hy))

lemma slide_inj (F : Fam) (u v : ℕ) : Set.InjOn (slide u v F) ↑F := by
  intro X hX Y hY he
  change X ∈ F at hX
  change Y ∈ F at hY
  unfold slide at he
  split at he <;> split at he
  · simpa only [sw_twice] using congrArg (sw u v) he
  · rename_i hx _
    exact False.elim (hx.2.2 (he.symm ▸ hY))
  · rename_i _ hy
    exact False.elim (hy.2.2 (he ▸ hX))
  exact he

lemma sum_shift {B : Type} [AddCommMonoid B] (u v : ℕ) (F : Fam) (f : ℕ → B) :
    ∑ A ∈ shift u v F, f A.card = ∑ A ∈ F, f A.card := by
  unfold shift
  rw [sum_image (slide_inj F u v)]
  apply sum_congr rfl
  intro X _
  unfold slide
  split <;> simp [sw_card]

def rank (X : Row) : ℕ := ∑ x ∈ X, x

lemma exchange (ha : u ∉ A) (hb : v ∈ A) : sw u v A = insert u (A.erase v) := by
  have ne : u ≠ v := by rintro rfl; contradiction
  ext x
  by_cases a : x = u
  · simp [a,sw_mem,hb]
  by_cases b : x = v
  · simp [b,sw_mem,ha,ne.symm]
  simp [sw_mem,Equiv.swap_apply_of_ne_of_ne a b,a,b]

lemma rank_lt (lt : u < v) (ha : u ∉ A) (hb : v ∈ A) : rank (sw u v A) < rank A := by
  rw [exchange ha hb]
  have hu : u ∉ A.erase v := fun e => ha (mem_of_mem_erase e)
  unfold rank
  rw [sum_insert hu,← add_sum_erase A (fun x => x) hb]
  exact Nat.add_lt_add_right lt _

lemma lower (lt : u < v) (hA : A ∈ F) (ha : u ∉ A) (hb : v ∈ A)
    (miss : sw u v A ∉ F) :
    ∑ X ∈ shift u v F, rank X < ∑ X ∈ F, rank X := by
  unfold shift
  rw [sum_image (slide_inj F u v)]
  apply sum_lt_sum
  · intro X _
    unfold slide
    split
    · rename_i h
      exact (rank_lt lt h.2.1 h.1).le
    exact le_rfl
  exact ⟨A,hA,by rw [slide,ite_eq_left ⟨hb,ha,miss⟩]; exact rank_lt lt ha hb⟩


lemma terminal_down (closed : ∀ X ∈ F, ∀ x y : ℕ, x < y → x ∉ X → y ∈ X → sw x y X ∈ F) :
    Down F := by
  intro X hX Y hy
  induction X using WellFounded.induction (measure rank).wf with
  | h X ih =>
    by_cases he : Y ⊆ X
    · rwa [eq_of_subset_of_card_le he hy.1.ge]
    have non : (Y \ X).Nonempty := sdiff_nonempty.mpr he
    let a := (Y \ X).max' non
    obtain ⟨ha,na⟩ := mem_sdiff.mp (max'_mem _ non)
    have outside : ¬ X \ range a ⊆ Y \ range a := by
      intro sub
      have eq := eq_of_subset_of_card_le sub (hy.2 a)
      have h : a ∈ Y \ range a := mem_sdiff.mpr ⟨ha,by simp⟩
      rw [← eq] at h
      exact na (mem_sdiff.mp h).1
    obtain ⟨b,hb,nb⟩ := not_subset.mp outside
    obtain ⟨hx,ge⟩ := mem_sdiff.mp hb
    have ny : b ∉ Y := fun h => nb (mem_sdiff.mpr ⟨h,ge⟩)
    have lt : a < b := lt_of_le_of_ne (not_lt.mp (fun h => ge (mem_range.mpr h)))
      (fun h => ny (h ▸ ha))
    apply ih (sw a b X) (rank_lt lt na hx) (closed X hX a b lt na hx)
    refine ⟨by rw [sw_card]; exact hy.1,?_⟩
    intro k
    by_cases lo : k ≤ a
    · have e : sw a b X \ range k = sw a b (X \ range k) := by
        ext x
        by_cases u : x = a
        · simp [u,sw_mem,not_lt_of_ge lo,not_lt_of_ge (lo.trans lt.le)]
        by_cases v : x = b
        · simp [v,sw_mem,not_lt_of_ge lo,not_lt_of_ge (lo.trans lt.le)]
        simp [sw_mem,Equiv.swap_apply_of_ne_of_ne u v]
      rw [e,sw_card]
      exact hy.2 k
    apply card_le_card
    intro x h
    obtain ⟨y,g⟩ := mem_sdiff.mp h
    refine mem_sdiff.mpr ⟨?_,g⟩
    have xu : a < x := lt_of_lt_of_le (lt_of_not_ge lo)
      (not_lt.mp (fun e => g (mem_range.mpr e)))
    have xv : x ≠ b := fun e => ny (e ▸ y)
    rw [sw_mem,Equiv.swap_apply_of_ne_of_ne xu.ne' xv]
    by_contra miss
    exact (not_le_of_gt xu) (le_max' (Y \ X) x (mem_sdiff.mpr ⟨y,miss⟩))

lemma induction_down (prop : Fam → Prop)
    (base : ∀ G, Ok n s q G → Down G → prop G)
    (undo : ∀ G u v, Ok n s q G → u ∈ range n → v ∈ range n → u < v →
      prop (shift u v G) → prop G) (h : Ok n s q F) : prop F := by
  induction F using WellFounded.induction (measure (fun G : Fam => ∑ X ∈ G, rank X)).wf with
  | h F ih =>
    by_cases all : ∀ X ∈ F, ∀ x y : ℕ, x < y → x ∉ X → y ∈ X → sw x y X ∈ F
    · exact base F h (terminal_down all)
    push Not at all
    obtain ⟨X,hx,x,y,lt,nx,hy,miss⟩ := all
    have yb := mem_powerset.mp (h.1 hx) hy
    have xb := mem_range.mpr (lt.trans (mem_range.mp yb))
    exact undo F x y h xb yb lt
      (ih (shift x y F) (lower lt hx nx hy miss) (shift_ok h xb yb))



def Full (_n s j r a : ℕ) (P : Row) (F : Fam) :=
  ∀ D E : Row, D ⊆ P → D.card = a → E.card ≤ (s-1)*j+1 →
    ∃ X ∈ F, D ⊆ X ∧ (X ∩ P).card = r ∧ (X \ P).card = j ∧ Disjoint (X \ P) E

lemma full_of_loss (hP : P ⊆ range n) (har : a ≤ r) (hr : r ≤ P.card)
    (hm : (layer r j (model n j P) \ F).card < price n s P.card j a r) :
    Full n s j r a P F := by
  intro D E hD hda he
  obtain ⟨G,g1,g2,g3⟩ := many (E := E) hP hD (hda.le.trans har) hr j
  rw [hda] at g2
  have low : (layer r j (model n j P) \ F).card < G.card :=
    hm.trans_le ((Nat.mul_le_mul_left _ (Nat.choose_le_choose j
      (Nat.sub_le_sub_left he (n-P.card)))).trans g2)
  obtain ⟨X,hX,hY⟩ := exists_mem_notMem_of_card_lt_card low
  exact ⟨X,by by_contra h; exact hY (mem_sdiff.mpr ⟨g1 hX,h⟩),g3 X hX⟩

lemma restore_union {t : ℕ} (U : Row) (hu : u ∈ U) (hv : v ∈ U)
    (X : Fin t → Row) (hx : ∀ i, X i ∈ shift u v F) :
    ∃ Y : Fin t → Row, (∀ i, Y i ∈ F) ∧ U ∪ univ.biUnion X ⊆ U ∪ univ.biUnion Y := by
  have lift (i : Fin t) : ∃ Y ∈ F, X i ⊆ U ∪ Y := by
    rcases move_cases (hx i) with h|⟨_,_,h⟩
    · exact ⟨_,h,subset_union_right⟩
    refine ⟨_,h,?_⟩
    intro w hw
    by_cases a : w = u
    · exact mem_union_left _ (a ▸ hu)
    by_cases b : w = v
    · exact mem_union_left _ (b ▸ hv)
    exact mem_union_right _ (by rwa [sw_mem,Equiv.swap_apply_of_ne_of_ne a b])
  choose Y hy inc using lift
  refine ⟨Y,hy,union_subset subset_union_left ?_⟩
  intro w hw
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hw
  exact (union_subset_union Subset.rfl (subset_biUnion_of_mem Y hi)) (inc i h)

lemma two_bad (hs : 3 ≤ s) (hap : a ≤ P.card) (hp : P.card ≤ r+(s-2)*a)
    (hok : Ok n s (P.card+s*j) F) (rows : Full n s j r a P (shift u v F))
    {X Y : Row} (hx : X ∈ F) (hy : Y ∈ F) (hu : u ∈ X ∪ Y) (hv : v ∈ X ∪ Y)
    (inside : r ≤ ((X ∪ Y) ∩ P).card) (outside : 2*j+1 ≤ ((X ∪ Y) \ P).card) : False := by
  obtain ⟨E,he,ce⟩ := exists_subset_card_eq outside
  have gap : (P \ (X ∪ Y)).card ≤ (s-2)*a := by
    have t := card_sdiff_add_card_inter P (X ∪ Y)
    rw [inter_comm] at t
    omega
  have cnt : E.card + (s-2)*j = s*j+1 := by
    rw [ce,add_right_comm,← Nat.add_mul,show 2+(s-2)=s by omega]
  obtain ⟨Z,hZ,hlo⟩ := occFill hs hap rows (s-2) (X ∪ Y) E he gap cnt.le
  obtain ⟨W,hW,inc⟩ := restore_union (X ∪ Y) hu hv Z hZ
  obtain ⟨D,hD,d⟩ := occCons Y hy W hW
  obtain ⟨C,hC,c⟩ := occCons X hx D hD
  have le : ∀ t : ℕ, t = s → ∀ B : Fin t → Row,
      (∀ i, B i ∈ F) → (univ.biUnion B).card ≤ P.card + s*j := by
    rintro t rfl
    exact hok.2
  have up := le _ (by omega) C hC
  rw [c,d,← union_assoc] at up
  rw [cnt] at hlo
  have mid := card_le_card inc
  omega

lemma swap_diff (hv : v ∈ A) (hu : u ∉ A) :
    (sw u v A \ P).card < (A \ P).card →
    u ∈ P ∧ v ∉ P ∧ (sw u v A \ P) = (A.erase v \ P) ∧
      (A \ P).card = (sw u v A \ P).card + 1 := by
  rw [exchange hu hv]
  have base : A \ P = insert v (A.erase v) \ P := by rw [insert_erase hv]
  have hu' : u ∉ A.erase v \ P := fun h => hu (mem_of_mem_erase (mem_sdiff.mp h).1)
  have hv' : v ∉ A.erase v \ P := fun h => notMem_erase _ _ (mem_sdiff.mp h).1
  rw [base]
  by_cases a : u ∈ P <;> by_cases b : v ∈ P
  all_goals
    simp only [insert_sdiff_of_mem,a,b]
    grind

lemma shift_side (hf : F ⊆ (range n).powerset)
    (sub : shift u v F ⊆ model n j P) (no : ¬ F ⊆ model n j P) :
    u ∈ P ∧ v ∉ P ∧ ∃ X ∈ F, v ∈ X ∧ (X \ P).card = j+1 := by
  obtain ⟨X,hx,hn⟩ := not_subset.mp no
  have out : j < (X \ P).card := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hf hx,h⟩)
  have m := sub (show slide u v F X ∈ shift u v F from mem_image_of_mem _ hx)
  unfold slide at m
  split at m
  · rename_i t
    have le : (sw u v X \ P).card ≤ j := (mem_filter.mp m).2
    obtain ⟨a,b,_,size⟩ := swap_diff t.1 t.2.1 (le.trans_lt out)
    exact ⟨a,b,X,hx,t.1,by omega⟩
  exact False.elim (hn m)

lemma shift_other (hf : F ⊆ (range n).powerset)
    (sub : shift u v F ⊆ model n j P) (no : ¬ F ⊆ model n j (sw u v P)) :
    ∃ Y ∈ F, u ∈ Y ∧ v ∉ Y ∧ (Y \ P).card = j := by
  obtain ⟨Y,hy,hn⟩ := not_subset.mp no
  have out : j < (Y \ sw u v P).card := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hf hy,h⟩)
  rw [← sw_out u v Y (sw u v P),sw_twice] at out
  have m := sub (show slide u v F Y ∈ shift u v F from mem_image_of_mem _ hy)
  unfold slide at m
  split at m
  · exact False.elim (out.not_ge (mem_filter.mp m).2)
  have le : (Y \ P).card ≤ j := (mem_filter.mp m).2
  have a : u ∈ Y ∧ v ∉ Y := by
    by_contra fail
    have hs : Y ∈ shift u v F := by
      have hh : slide u v F Y ∈ shift u v F := mem_image_of_mem _ hy
      unfold slide at hh
      split at hh
      · exact False.elim (out.not_ge (mem_filter.mp (sub hh)).2)
      exact hh
    have h : sw u v Y ∈ shift u v F := by
      by_cases t : v ∈ Y
      · have hb := both hs t
        have occ : slide u v F (sw u v Y) = sw u v Y := by simp [slide,sw_twice,hy]
        rw [← occ]
        exact mem_image_of_mem _ hb
      have tu : u ∉ Y := fun e => fail ⟨e,t⟩
      have eq : sw u v Y = Y := by
        ext x
        by_cases he : x = u
        · simp [sw_mem,he,t,tu]
        by_cases he' : x = v
        · simp [sw_mem,he',t,tu]
        simp [sw_mem,Equiv.swap_apply_of_ne_of_ne he he']
      rwa [eq]
    exact out.not_ge (mem_filter.mp (sub h)).2
  have ay : v ∈ sw u v Y := by simp [sw_mem,a.1]
  have by' : u ∉ sw u v Y := by simp [sw_mem,a.2]
  have lt : (sw u v (sw u v Y) \ P).card < (sw u v Y \ P).card := by
    rw [sw_twice]
    exact le.trans_lt out
  obtain ⟨_,_,_,eq⟩ := swap_diff ay by' lt
  rw [sw_twice] at eq
  exact ⟨Y,hy,a.1,a.2,by omega⟩


lemma one_step (hs : 3 ≤ s) (ha : 1 ≤ a) (hap : a ≤ P.card)
    (hp : P.card ≤ r+(s-2)*a) (hok : Ok n s (P.card+s*j) F)
    (sub : shift u v F ⊆ model n j P) (rows : Full n s j r a P (shift u v F)) :
    F ⊆ model n j P ∨ F ⊆ model n j (sw u v P) := by
  by_contra! fail
  obtain ⟨hu,hv,X,hx,vx,sx⟩ := shift_side hok.1 sub fail.1
  obtain ⟨Y,hy,uy,vy,sy⟩ := shift_other hok.1 sub fail.2
  obtain ⟨D,subD,hD,cD⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hu)
    (show ({u} : Row).card ≤ a by simpa using ha) hap
  let E := X \ P ∪ Y \ P
  have e : E.card ≤ (s-1)*j+1 := by
    have l := card_union_le (X \ P) (Y \ P)
    have t := Nat.mul_le_mul_right j (show 2 ≤ s-1 by omega)
    unfold E
    omega
  obtain ⟨Z,hz,zd,zp,zt,dis⟩ := rows D E hD cD e
  have uz := zd (subD (mem_singleton_self u))
  have vz : v ∉ Z := fun h => disjoint_left.mp dis (mem_sdiff.mpr ⟨h,hv⟩)
    (mem_union_left _ (mem_sdiff.mpr ⟨vx,hv⟩))
  by_cases old : Z ∈ F
  · refine two_bad hs hap hp hok rows hx old (mem_union_right _ uz) (mem_union_left _ vx) ?_ ?_
    · exact zp.ge.trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))
    have dx : Disjoint (X \ P) (Z \ P) := dis.symm.mono_left subset_union_left
    rw [union_sdiff_distrib,card_union_of_disjoint dx,sx,zt]
    omega
  have hsw := ((move_cases hz).resolve_left old).2.2
  have in_v : v ∈ sw u v Z := by simp [sw_mem,uz]
  refine two_bad hs hap hp hok rows hy hsw (mem_union_left _ uy) (mem_union_right _ in_v) ?_ ?_
  · rw [← zp]
    apply card_le_card
    intro w hw
    obtain ⟨hw,hp⟩ := mem_inter.mp hw
    refine mem_inter.mpr ⟨?_,hp⟩
    by_cases h : w = u
    · exact mem_union_left _ (h ▸ uy)
    have t : w ≠ v := fun eq => vz (eq ▸ hw)
    exact mem_union_right _ (by rwa [sw_mem,Equiv.swap_apply_of_ne_of_ne h t])
  have keep : insert v (Z \ P) ⊆ sw u v Z \ P := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · exact mem_sdiff.mpr ⟨in_v,hv⟩
    obtain ⟨hm,hn⟩ := mem_sdiff.mp h
    have a : w ≠ u := fun eq => hn (eq ▸ hu)
    have b : w ≠ v := fun eq => vz (eq ▸ hm)
    exact mem_sdiff.mpr ⟨by rwa [sw_mem,Equiv.swap_apply_of_ne_of_ne a b],hn⟩
  have dy : Disjoint (Y \ P) (insert v (Z \ P)) :=
    disjoint_insert_right.mpr ⟨fun h => vy (mem_sdiff.mp h).1,dis.symm.mono_left subset_union_right⟩
  rw [union_sdiff_distrib]
  apply le_trans _ (card_le_card (union_subset_union (Subset.rfl : Y \ P ⊆ Y \ P) keep))
  rw [card_union_of_disjoint dy,card_insert_of_notMem (fun h => vz (mem_sdiff.mp h).1),sy,zt]
  omega

lemma layer_shift (r j : ℕ) (F : Fam) (u v : ℕ) :
    (layer r j (shift u v F)).card = (layer r j F).card := by
  classical
  simpa only [layer,card_filter] using sum_shift u v F (fun k => if k = r+j then (1:ℕ) else 0)

lemma model_swap (hu : u ∈ range n) (hv : v ∈ range n) (j : ℕ) (P : Row) (w : ℕ → ℝ) :
    mass w (model n j (sw u v P)) = mass w (model n j P) := by
  have incl {S : Row} {A : Row} (h : A ∈ model n j S) : sw u v A ∈ model n j (sw u v S) := by
    obtain ⟨ha,hl⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr (sw_range hu hv (mem_powerset.mp ha)),
      by rwa [sw_out]⟩
  symm
  unfold mass
  refine sum_bij' (fun X _ => sw u v X) (fun Y _ => sw u v Y)
    (fun _ h => incl h) ?_ (fun _ _ => sw_twice _ _ _) (fun _ _ => sw_twice _ _ _) ?_
  · intro X hx
    simpa only [sw_twice] using incl hx
  intro X _
  rw [sw_card]

lemma lift_cert (hs : 3 ≤ s) (hu : u ∈ range n) (hv : v ∈ range n)
    (hok : Ok n s (P.card+s*j) F) (hP : P ⊆ range n)
    (ha : 1 ≤ a) (har : a ≤ r) (hr : r ≤ P.card) (hp : P.card ≤ r+(s-2)*a)
    (sub : shift u v F ⊆ model n j P)
    (loss : (layer r j (model n j P) \ shift u v F).card < price n s P.card j a r)
    (w : ℕ → ℝ) :
    ∃ Q ⊆ range n, Q.card = P.card ∧ mass w (model n j Q) = mass w (model n j P) ∧
      F ⊆ model n j Q ∧ (layer r j (model n j Q) \ F).card < price n s P.card j a r := by
  have rows := full_of_loss hP har hr loss
  have ex : ∃ Q ⊆ range n, Q.card = P.card ∧ mass w (model n j Q) = mass w (model n j P) ∧
      F ⊆ model n j Q := by
    rcases one_step hs ha (har.trans hr) hp hok sub rows with h|h
    · exact ⟨P,hP,rfl,rfl,h⟩
    exact ⟨sw u v P,sw_range hu hv hP,sw_card _ _ _,model_swap hu hv j P w,h⟩
  obtain ⟨Q,hq,cq,mq,good⟩ := ex
  refine ⟨Q,hq,cq,mq,good,?_⟩
  have delta {Z G : Fam} (h : G ⊆ Z) :
      (layer r j Z \ G).card = (layer r j Z).card - (layer r j G).card := by
    have e : layer r j Z \ G = layer r j Z \ layer r j G := by ext; simp [layer]; tauto
    rw [e]; exact card_sdiff_of_subset (show layer r j G ⊆ layer r j Z from filter_subset_filter _ h)
  rw [delta good,← equicard hP hq cq r j,← layer_shift r j F u v,← delta sub]
  exact loss



def Good (n s q j : ℕ) := s*j ≤ q ∧ 1810*s*j ≤ n-q

def Certified (n s q : ℕ) (w : ℕ → ℝ) (M : ℝ) (F : Fam) :=
  ∃ j, Good n s q j ∧ ∃ P ⊆ range n, P.card = q-s*j ∧ mass w (model n j P) ≤ M ∧
    F ⊆ model n j P ∧ ∃ r a, 1 ≤ a ∧ a ≤ r ∧ r ≤ P.card ∧ P.card ≤ r+(s-2)*a ∧
      (layer r j (model n j P) \ F).card < price n s P.card j a r

def Stable (n s q : ℕ) (w : ℕ → ℝ) (M : ℝ) :=
  ∀ G, Ok n s q G → Down G → ∃ j, Good n s q j ∧
    17*mass w (G \ model n j (range (q-s*j))) ≤ 8*(M-mass w G)


def tail (X : Row) (b : ℕ) := (X \ range b).card

lemma tail_anti (X : Row) (h : u ≤ v) : tail X v ≤ tail X u :=
  card_le_card (sdiff_subset_sdiff (Subset.refl X) (range_mono h))

lemma pad {X Y : Row} (down : Down F) (hx : X ∈ F) (h : ∀ a, tail Y a ≤ tail X a) :
    ∃ Z ∈ F, Y ⊆ Z := by
  have aux (d : ℕ) (U : Row) (hd : X.card ≤ U.card + d)
      (ok : ∀ a, tail U a ≤ tail X a) : ∃ Z ∈ F, U ⊆ Z := by
    induction d generalizing U with
    | zero =>
      have h0 := ok 0
      simp [tail] at h0
      exact ⟨U,down hx ⟨by omega,ok⟩,Subset.refl _⟩
    | succ d ih =>
      by_cases eq : X.card ≤ U.card+d
      · exact ih U eq ok
      let T := range X.card \ U
      have ht : T.Nonempty := by
        apply card_pos.mp
        have := card_le_card_sdiff_add_card (s := range X.card) (t := U)
        rw [card_range] at this
        unfold T
        omega
      let t := T.min' ht
      have tm : t ∈ T := min'_mem _ _
      have tx : t < X.card := mem_range.mp (mem_sdiff.mp tm).1
      have nt := (mem_sdiff.mp tm).2
      have cc := card_insert_of_notMem nt
      obtain ⟨Z,hz,hsub⟩ := ih (insert t U) (by omega) (by
        intro a
        by_cases at' : t < a
        · have e : insert t U \ range a = U \ range a := by
            ext x
            simp only [mem_sdiff,mem_insert,mem_range]
            grind
          simpa only [tail,e] using ok a
        have ra : range a ⊆ insert t U := by
          intro x hx'
          have xa := mem_range.mp hx'
          by_cases xu : x ∈ U
          · exact mem_insert_of_mem xu
          have xm : x ∈ T := mem_sdiff.mpr ⟨mem_range.mpr (by omega),xu⟩
          have mt : t ≤ x := min'_le _ _ xm
          omega
        have le := card_le_card_sdiff_add_card (s := X) (t := range a)
        rw [card_range] at le
        rw [tail,card_sdiff_of_subset ra,card_range,tail]
        omega)
      exact ⟨Z,hz,(subset_insert _ _).trans hsub⟩
  exact aux X.card Y (by omega) h

lemma hit (ok : Ok n s q F) (down : Down F) (X : Fin s → Row) (hx : ∀ i, X i ∈ F) :
    ∃ b ≤ q, b + ∑ i, tail (X i) b ≤ q := by
  by_contra! hi
  let cover (b : ℕ) := ∃ Y : Fin s → Row,
    (∀ i, ∀ a, tail (Y i) a ≤ tail (X i) a) ∧
    range (q+1) \ range b ⊆ univ.biUnion Y ∧
    (∀ i, Y i ⊆ range (q+1) \ range b) ∧
    b + ∑ i, (Y i).card = q+1
  have top : cover (q+1) := by
    refine ⟨fun _ => ∅,?_,?_ ,?_,?_⟩ <;> simp [tail]
  have step (b : ℕ) (hb : b ≤ q) (h : cover (b+1)) : cover b := by
    obtain ⟨Y,hy,cov,ub,eq⟩ := h
    have ex : ∃ i, (Y i).card < tail (X i) b := by
      by_contra! bad
      have := sum_le_sum (s := univ) fun i _ => bad i
      have := hi b hb
      omega
    obtain ⟨i,hi'⟩ := ex
    let Z := Function.update Y i (insert b (Y i))
    have lt (k) (x) (h : x ∈ Y k) : b < x := by
      have := (mem_sdiff.mp (ub k h)).2
      simp at this
      omega
    have nt : b ∉ Y i := fun h => (lt i b h).false
    have e : Z i = insert b (Y i) := Function.update_self ..
    have o (k) (h : k ≠ i) : Z k = Y k := Function.update_of_ne h ..
    refine ⟨Z,?_,?_,?_,?_⟩
    · intro k a
      by_cases h : k = i
      · subst k
        rw [e]
        by_cases ba : b < a
        · have t : insert b (Y i) \ range a = Y i \ range a := by
            ext x
            simp only [mem_sdiff,mem_insert,mem_range]
            grind
          simpa only [tail,t] using hy i a
        exact (card_le_card sdiff_subset).trans (by
          rw [card_insert_of_notMem nt]
          exact hi'.trans_le (tail_anti _ (by omega)))
      rw [o k h]
      exact hy k a
    · intro x h
      by_cases xb : x = b
      · exact mem_biUnion.mpr ⟨i,mem_univ _,by rw [e,xb]; simp⟩
      have h' : x ∈ range (q+1) \ range (b+1) := by
        simp only [mem_sdiff,mem_range] at *
        omega
      obtain ⟨k,hk,hx'⟩ := mem_biUnion.mp (cov h')
      refine mem_biUnion.mpr ⟨k,hk,?_⟩
      by_cases h : k = i
      · subst k; rw [e]; exact mem_insert_of_mem hx'
      rwa [o k h]
    · intro k x h
      have sub : Y k ⊆ range (q+1) \ range b :=
        (ub k).trans (sdiff_subset_sdiff (Subset.refl _) (range_mono (by omega)))
      by_cases ki : k = i
      · subst k; rw [e] at h
        rcases mem_insert.mp h with rfl|h'
        · simp [hb]
        exact sub h'
      rw [o k ki] at h
      exact sub h
    · have cz : ∑ k, (Z k).card = ∑ k, ((Y k).card + if k=i then 1 else 0) := by
        refine sum_congr rfl (fun k _ => ?_)
        by_cases h : k = i
        · subst k; rw [e,card_insert_of_notMem nt,ite_eq_left rfl]
        rw [o k h,ite_eq_right h,add_zero]
      rw [cz,sum_add_distrib]
      simp
      omega
  have bottom (m : ℕ) (hm : m ≤ q+1) : cover (q+1-m) := by
    induction m with
    | zero => exact top
    | succ m ih =>
      have h := ih (by omega)
      rw [show q+1-m = q+1-(m+1)+1 by omega] at h
      exact step _ (by omega) h
  have h := bottom (q+1) le_rfl
  rw [Nat.sub_self] at h
  obtain ⟨Y,hy,cov,_⟩ := h
  choose Z hz inc using fun i => pad down (hx i) (hy i)
  simp only [range_zero,sdiff_empty] at cov
  have sub : range (q+1) ⊆ univ.biUnion Z := by
    intro x h
    obtain ⟨k,hk,hx'⟩ := mem_biUnion.mp (cov h)
    exact mem_biUnion.mpr ⟨k,hk,inc k hx'⟩
  have e := (card_le_card sub).trans (ok.2 Z hz)
  rw [card_range] at e
  omega



variable {i b k h : ℕ} {X Y : Row}
def cut (s q i : ℕ) := q-s*i

def First (s q : ℕ) (X : Row) (i : ℕ) :=
  s*i ≤ q ∧ tail X (cut s q i) = i ∧ ∀ b, cut s q i < b → b ≤ q → q < b+s*tail X b

lemma first_exists (ok : Ok n s q F) (down : Down F) (hx : X ∈ F) :
    ∃ i, First s q X i := by
  obtain ⟨a,ha,h⟩ := hit ok down (fun _ => X) (fun _ => hx)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  let T := (range (q+1)).filter (fun b => b+s*tail X b ≤ q)
  have ht : T.Nonempty := ⟨a,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩⟩
  let t := T.max' ht
  have mt : t ∈ T := max'_mem _ _
  have le := (mem_filter.mp mt).2
  have mx (b) (hb : b+s*tail X b ≤ q) : b ≤ t :=
    le_max' T b (mem_filter.mpr ⟨mem_range.mpr (by omega),hb⟩)
  let i := tail X t
  have eq : cut s q i = t := by
    have l : t ≤ cut s q i := by unfold cut i; omega
    have := Nat.mul_le_mul_left s (tail_anti X l)
    exact le_antisymm (mx _ (by unfold cut i at *; omega)) l
  exact ⟨i,by unfold i; omega,by rw [eq],fun b hb _ => lt_of_not_ge fun h' =>
    (not_le.mpr hb) ((mx b h').trans_eq eq.symm)⟩

lemma cut_diff (hj : s*j ≤ q) (hij : i ≤ j) :
    cut s q i = cut s q j+s*(j-i) := by
  have := Nat.mul_le_mul_left s hij
  unfold cut
  rw [Nat.mul_sub]
  omega

lemma before (hy : First s q Y j) (hij : i < j) (hs : 0 < s) :
    i < tail Y (cut s q i) := by
  have si := (Nat.mul_le_mul_left s hij.le).trans hy.1
  have lt : cut s q j < cut s q i := by
    rw [cut_diff hy.1 hij.le]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hs (by omega))
  have le := hy.2.2 _ lt (Nat.sub_le ..)
  by_contra! g
  have := Nat.mul_le_mul_left s g
  unfold cut at *
  omega

lemma hit2 (ok : Ok n s q F) (down : Down F) (hx : X ∈ F) (hy : Y ∈ F) (hd : a ≤ s) :
    ∃ b ≤ q, b+a*tail X b + (s-a)*tail Y b ≤ q := by
  let f (k : ℕ) := if k < a then X else Y
  obtain ⟨b,hb,h⟩ := hit ok down (fun k => f k.val) (fun k => by
    dsimp [f]; split <;> assumption)
  rw [Fin.sum_univ_eq_sum_range (fun k => tail (f k) b),← Nat.add_sub_of_le hd,
    sum_range_add] at h
  have e : ∑ k ∈ range a, tail (f k) b = a*tail X b := by
    calc
      _ = ∑ _ ∈ range a, tail X b :=
        sum_congr rfl fun k hk => by rw [show f k = X from ite_eq_left (mem_range.mp hk)]
      _ = _ := by simp
  have d : ∑ k ∈ range (s-a), tail (f (a+k)) b = (s-a)*tail Y b := by
    simp [f]
  rw [e,d,← Nat.add_assoc] at h
  exact ⟨b,hb,h⟩

def Sparse (s p h : ℕ) (U : Row) :=
  ∃ b ≤ p, b+(s/3)*tail U b+(s-s/3)*h ≤ p

lemma sparse (ok : Ok n s q F) (down : Down F) (hx : X ∈ F)
    (hy : Y ∈ F) (fx : First s q X i) (fy : First s q Y j)
    (ex : i+h ≤ tail Y (cut s q i))
    (ij : i ≤ j) :
    Sparse s (cut s q i) h (X ∩ range (cut s q i)) := by
  let d := s/3
  have hd : d ≤ s := Nat.div_le_self ..
  obtain ⟨b,hb,hb'⟩ := hit2 ok down hx hy hd
  have le : b ≤ cut s q i := by
    by_contra! l
    have h1 := fx.2.2 b l hb
    have g := cut_diff fy.1 ij
    have h2 := fy.2.2 b (by omega) hb
    rcases le_total (tail X b) (tail Y b) with ht|ht
    · have l1 := Nat.mul_le_mul_left (s-d) ht
      have e : d*tail X b+(s-d)*tail X b = s*tail X b := by rw [← Nat.add_mul,Nat.add_sub_of_le hd]
      omega
    have l1 := Nat.mul_le_mul_left d ht
    have e : d*tail Y b+(s-d)*tail Y b = s*tail Y b := by rw [← Nat.add_mul,Nat.add_sub_of_le hd]
    omega
  let P := range (cut s q i)
  have e : tail X b = tail (X ∩ P) b + i := by
    have he : (X \ range b) ∩ P = (X ∩ P) \ range b := by ext; simp; tauto
    have ho : (X \ range b) \ P = X \ P := by
      ext x
      simp only [mem_sdiff,P,mem_range]
      grind
    have := card_sdiff_add_card_inter (X \ range b) P
    rw [he,ho,show (X \ P).card = i from fx.2.1,add_comm] at this
    exact this.symm
  have y := Nat.mul_le_mul_left (s-d) (ex.trans (tail_anti Y le))
  rw [e,Nat.mul_add] at hb'
  rw [Nat.mul_add] at y
  have e' : d*i+(s-d)*i = s*i := by rw [← Nat.add_mul,Nat.add_sub_of_le hd]
  refine ⟨b,le,?_⟩
  change b+d*tail (X ∩ P) b+(s-d)*h ≤ q-s*i
  omega



variable {p i k l h : ℕ} {w : ℕ → ℝ}
noncomputable def total (w : ℕ → ℝ) (p j : ℕ) :=
  ∑ U ∈ (range p).powerset, w (U.card+j)

def Light (s : ℕ) (w : ℕ → ℝ) (p j : ℕ) :=
  ∀ v ≤ p, total w (p-v) j ≤ (1-16/(s : ℝ))^v * total w p j

lemma total_eq (w : ℕ → ℝ) (j : ℕ) (P : Row) :
    (∑ U ∈ P.powerset, w (U.card+j)) =
    ∑ r ∈ range (P.card+1), (P.card.choose r : ℝ) * w (r+j) := by
  rw [sum_powerset]
  exact sum_congr rfl fun r _ => by
    simpa only [nsmul_eq_mul] using sum_powersetCard r P (fun k => w (k+j))

lemma sum_row (w : ℕ → ℝ) (P : Row) (j : ℕ) :
    (∑ U ∈ P.powerset, w (U.card+j)) = total w P.card j := by
  rw [total,total_eq,total_eq,card_range]

lemma total_nn (hw : ∀ k, 0 ≤ w k) (p j : ℕ) : 0 ≤ total w p j :=
  sum_nonneg (fun _ _ => hw _)

lemma light_of_support (hs : 16 ≤ s) (hw : ∀ k, 0 ≤ w k)
    (supp : ∀ k, 0 < w k → 16*q ≤ s*k) (hj : s*j ≤ q) :
    Light s w (q-s*j) j := by
  have pos : (16:ℝ) ≤ s := by exact_mod_cast hs
  have sp : (0:ℝ) < s := by linarith
  have np : 0 ≤ (1-16/(s:ℝ)) := sub_nonneg.mpr ((div_le_one sp).mpr pos)
  have step (a : ℕ) (ha : a+1 ≤ q-s*j) : total w a j ≤ (1-16/(s:ℝ))*total w (a+1) j := by
    simp only [total,total_eq,card_range,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ (a+1))) ?_)
    · refine sum_le_sum (fun r hr => ?_)
      rcases (hw (r+j)).eq_or_lt with z|z
      · rw [← z,mul_zero,mul_zero,mul_zero]
      have g := supp _ z
      rw [Nat.mul_add] at g
      have j16 := Nat.mul_le_mul_right (s*j) (show 1 ≤ 16 by decide)
      have rg : 16*(a+1) ≤ s*r := by omega
      have ar : r ≤ a+1 := (mem_range.mp hr).le
      have cost : (16:ℝ)*(a+1) ≤ s*r := by exact_mod_cast rg
      have e := congrArg Nat.cast (Nat.choose_mul_succ_eq a r) (α := ℕ) (β := ℝ)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ar,Nat.cast_add,Nat.cast_one] at e
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ z.le
      apply le_of_mul_le_mul_right _ (show (0:ℝ)<a+1 by positivity)
      rw [e,mul_assoc,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp
      linarith
    · exact fun r _ _ => mul_nonneg np (mul_nonneg (Nat.cast_nonneg _) (hw _))
  intro v
  induction v with
  | zero => simp
  | succ v ih =>
    intro hv
    have st := step (q-s*j-(v+1)) (by omega)
    rw [show q-s*j-(v+1)+1=q-s*j-v by omega] at st
    rw [pow_succ',mul_assoc]
    exact st.trans (mul_le_mul_of_nonneg_left (ih (by omega)) np)

lemma mgf (G : Fam) (W : Row → ℝ) (D : Row → Row) (S : Row)
    (c r M : ℝ) (hc : 0 ≤ c) (hd : ∀ X ∈ G, D X ⊆ S)
    (bd : ∀ T ⊆ S, (∑ X ∈ G with T ⊆ D X, W X) ≤ r^T.card * M) :
    ∑ X ∈ G, (1+c)^(D X).card * W X ≤ (1+c*r)^S.card * M := by
  have eq (P : Row) (z : ℝ) : (1+z)^P.card = ∑ T ∈ P.powerset, z^T.card := by
    simpa only [prod_const] using prod_one_add (f := fun _ => z) P
  calc
    _ = ∑ X ∈ G, ∑ T ∈ S.powerset, if T ⊆ D X then c^T.card * W X else 0 := by
      refine sum_congr rfl (fun X hx => ?_)
      rw [eq,sum_mul,← sum_filter]
      have e : S.powerset.filter (fun T => T ⊆ D X) = (D X).powerset := by
        ext U
        rw [mem_filter,mem_powerset,mem_powerset]
        exact ⟨And.right,fun h => ⟨h.trans (hd X hx),h⟩⟩
      rw [e]
    _ ≤ _ := by
      rw [sum_comm,eq,sum_mul]
      refine sum_le_sum (fun T ht => ?_)
      rw [← sum_filter,← mul_sum,mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (bd T (mem_powerset.mp ht)) (pow_nonneg hc _)

lemma avoid (hw : ∀ k, 0 ≤ w k) (light : Light s w p j) (S : Row) (hs : S ⊆ range p) :
    ∑ U ∈ (range p).powerset, (1/4:ℝ)^(S ∩ U).card * w (U.card+j) ≤
       (1-12/(s:ℝ))^S.card * total w p j := by
  have mg := mgf (range p).powerset (fun U => w (U.card+j)) (fun U => S \ U) S
    3 (1-16/(s:ℝ)) (total w p j) (by norm_num) (fun _ _ => sdiff_subset) (by
      intro T ht
      have hh := ht.trans hs
      have e : (range p).powerset.filter (fun U => T ⊆ S \ U) = (range p \ T).powerset := by
        ext U
        rw [mem_filter,mem_powerset,mem_powerset]
        constructor
        · rintro ⟨hu,hd⟩ x hx
          exact mem_sdiff.mpr ⟨hu hx,fun tx => (mem_sdiff.mp (hd tx)).2 hx⟩
        intro h
        exact ⟨h.trans sdiff_subset,fun x hx => mem_sdiff.mpr ⟨ht hx,fun xu =>
          (mem_sdiff.mp (h xu)).2 hx⟩⟩
      rw [e,sum_row,card_sdiff_of_subset hh,card_range]
      exact light _ (by simpa using card_le_card hh))
  have e : 1+3*(1-16/(s:ℝ)) = 4*(1-12/(s:ℝ)) := by ring
  rw [e,mul_pow,mul_assoc] at mg
  apply le_of_mul_le_mul_left _ (show 0 < (4:ℝ)^S.card by positivity)
  rw [mul_sum]
  apply le_trans _ mg
  refine sum_le_sum (fun U hu => ?_)
  rw [← mul_assoc,show (1:ℝ)+3=4 by norm_num]
  apply mul_le_mul_of_nonneg_right _ (hw _)
  conv_lhs => lhs; rw [← card_sdiff_add_card_inter S U,pow_add]
  rw [mul_assoc,← mul_pow]
  norm_num



lemma lower_choose (b d : ℕ) : b^d ≤ (b*d).choose d := by
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases z : b = 0
    · simp [z]
    have e : b*(d+1) - 1 + 1 = b*(d+1) := Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))
    have le : b*d ≤ b*(d+1)-1 := by rw [Nat.mul_succ]; omega
    have h := Nat.add_one_mul_choose_eq (b*(d+1)-1) d
    rw [e] at h
    apply le_of_mul_le_mul_right _ (show 0 < d+1 by omega)
    rw [← h,pow_succ,mul_assoc,mul_comm (b^d)]
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.choose_le_choose d le))

lemma binom_incr {t d : ℕ} (hs : 16 ≤ s) (hj : s*j ≤ t) :
    ((t+d).choose j : ℝ) ≤ Real.exp (d*(1/((s:ℝ)-1)))*t.choose j := by
  have sr : (16:ℝ) ≤ s := by exact_mod_cast hs
  have sp : (0:ℝ) < s-1 := by linarith
  induction d with
  | zero => simp
  | succ d ih =>
    have j1 : j ≤ t+d+1 := by
      have h := Nat.mul_le_mul_right j (show 1 ≤ s by omega)
      omega
    have j2 : s*j ≤ t+d+1 := by omega
    have j3 : (s:ℝ)*j ≤ t+d+1 := by exact_mod_cast j2
    have pos : (0:ℝ) < t+d+1-j := by
      have h : j < t+d+1 := by
        have h := Nat.mul_le_mul_right j (show 1 ≤ s by omega)
        omega
      exact sub_pos.mpr (by exact_mod_cast h)
    have e := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_mul_succ_eq (t+d) j)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub j1,Nat.cast_add,Nat.cast_add,Nat.cast_one] at e
    rw [← Nat.add_assoc,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ (1/(_-1)),
      Real.exp_add,mul_assoc]
    refine le_trans ?_ (mul_le_mul (Real.add_one_le_exp _) ih (Nat.cast_nonneg _) (Real.exp_pos _).le)
    apply le_of_mul_le_mul_right _ pos
    rw [← e,mul_assoc,mul_left_comm (1 / _ + 1)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    field_simp
    linarith

lemma bad_step {t : ℕ} (hs : 16 ≤ s) (low : s*i ≤ t) (high : t+s ≤ 1811*s*(i+1)) :
    ((t+s).choose (i+1) : ℝ) ≤ 1811*s*Real.exp (3/2) * t.choose i := by
  have b := binom_incr (d:=s) hs low
  have sr : (16:ℝ) ≤ s := by exact_mod_cast hs
  have er : (s:ℝ)*(1/((s:ℝ)-1)) ≤ 3/2 := by
    have : (0:ℝ) < s-1 := by linarith
    field_simp
    linarith
  have ch : ((t+s-1).choose i:ℝ) ≤ Real.exp (3/2)*t.choose i :=
    le_trans (Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.sub_le ..)))
      (b.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr er) (Nat.cast_nonneg _)))
  have h := Nat.add_one_mul_choose_eq (t+s-1) i
  rw [Nat.sub_add_cancel (by omega)] at h
  have e := congrArg (Nat.cast (R:=ℝ)) h
  push_cast at e
  apply le_of_mul_le_mul_right _ (show 0 < (i:ℝ)+1 by positivity)
  rw [← e]
  calc
    _ ≤ (1811*s*(i+1):ℝ)*(Real.exp (3/2)*t.choose i) :=
      mul_le_mul (by exact_mod_cast high) ch (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

lemma decay (hs : 16 ≤ s) (hv : v ≤ p) (light : Light s w p j)
    (hw : ∀ k, 0 ≤ w k) (d : ℕ) (hd : 15*s*d ≤ 16*v) :
    total w (p-v) j ≤ Real.exp ((d:ℝ)*(-15)) * total w p j := by
  have sr : (16:ℝ) ≤ s := by exact_mod_cast hs
  have sp : (0:ℝ) < s := by linarith
  refine (light v hv).trans (mul_le_mul_of_nonneg_right ?_ (total_nn hw ..))
  have np : 0 ≤ (1-16/(s:ℝ)) := sub_nonneg.mpr ((div_le_one sp).mpr sr)
  have h := Real.add_one_le_exp (-16/(s:ℝ))
  rw [neg_div,add_comm,← sub_eq_add_neg] at h
  refine (pow_le_pow_left₀ np h v).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hr : 15*(s:ℝ)*d ≤ 16*v := by exact_mod_cast hd
  field_simp
  linarith

lemma rate (s : ℕ) (hs : 16 ≤ s) :
    1811*s*Real.exp (3/2)*Real.exp (-15) ≤ (1/10:ℝ)*(↑(s/16:ℕ)) := by
  have h : s ≤ 31 * (s/16) := by omega
  have hh : (s:ℝ) ≤ 31 * (↑(s/16:ℕ):ℝ) := by exact_mod_cast h
  have hr : (561410:ℝ) ≤ Real.exp (27/2) := by
    have he : (2.71:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have l := mul_le_mul (pow_le_pow_left₀ (by norm_num) he 13)
      (Real.add_one_le_exp (1/2)) (by norm_num) (by positivity)
    rw [← Real.exp_nat_mul,← Real.exp_add,show ((13:ℕ):ℝ)*1+1/2=27/2 by norm_num] at l
    exact le_trans (by norm_num) l
  rw [mul_assoc,← Real.exp_add,show (3:ℝ)/2+-15=-(27/2) by norm_num,Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) (s/16))]



noncomputable def block (w : ℕ → ℝ) (n p i : ℕ) :=
  ((n-p).choose i : ℝ)*total w p i

def rect (G H : Fam) := (G ×ˢ H).image (fun z => z.1 ∪ z.2)

lemma rect_mass {G H : Fam} (gg : ∀ U ∈ G, U ⊆ P)
    (hh : ∀ V ∈ H, Disjoint V P ∧ V.card = i) (w : ℕ → ℝ) :
    mass w (rect G H) = H.card * ∑ U ∈ G, w (U.card+i) := by
  have pr (U V) (hu : U ∈ G) (hv : V ∈ H) :
      (U ∪ V) ∩ P = U ∧ (U ∪ V) \ P = V := by
    have := gg U hu
    have := disjoint_left.mp (hh V hv).1
    constructor <;> ext <;> simp only [mem_union,mem_sdiff,mem_inter] <;> grind
  have inj : Set.InjOn (fun z : Row × Row => z.1 ∪ z.2) ↑(G ×ˢ H) := by
    rintro ⟨U,V⟩ h ⟨U',V'⟩ h' e
    obtain ⟨x,y⟩ := pr U V (mem_product.mp h).1 (mem_product.mp h).2
    obtain ⟨x',y'⟩ := pr U' V' (mem_product.mp h').1 (mem_product.mp h').2
    change U ∪ V = U' ∪ V' at e
    rw [e] at x y
    exact Prod.ext (x.symm.trans x') (y.symm.trans y')
  rw [mass,rect,sum_image inj,sum_product,mul_sum]
  refine sum_congr rfl fun U hu => ?_
  calc
    _ = ∑ _V ∈ H, w (U.card+i) := by
      refine sum_congr rfl fun V hv => ?_
      have dj := (hh V hv).1.symm.mono_left (gg U hu)
      dsimp only
      rw [card_union_of_disjoint dj,(hh V hv).2]
    _ = _ := by simp

lemma mass_mono (hw : ∀ k, 0 ≤ w k) {G : Fam} (sub : F ⊆ G) : mass w F ≤ mass w G :=
  sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hw _)

lemma rect_le (hw : ∀ k, 0 ≤ w k) (p n i : ℕ) (hp : p ≤ n) :
    block w n p i ≤ mass w (model n i (range p)) := by
  have sub : range p ⊆ range n := range_mono hp
  let H := (range n \ range p).powersetCard i
  have Hmem (V) (hv : V ∈ H) : Disjoint V (range p) ∧ V.card = i := by
    obtain ⟨h,c⟩ := mem_powersetCard.mp hv
    exact ⟨disjoint_left.mpr fun _ e => (mem_sdiff.mp (h e)).2,c⟩
  have eq := rect_mass (fun U hu => mem_powerset.mp hu) Hmem w
  have cc : H.card = (n-p).choose i := by
    rw [show H = _ from rfl,card_powersetCard,card_sdiff_of_subset sub,card_range,card_range]
  rw [cc] at eq
  unfold block total
  rw [← eq]
  apply mass_mono hw
  intro X hx
  obtain ⟨⟨U,V⟩,e,rfl⟩ := mem_image.mp hx
  obtain ⟨hu,hv⟩ := mem_product.mp e
  have u := mem_powerset.mp hu
  have v := (mem_powersetCard.mp hv).1
  refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (u.trans sub) (v.trans sdiff_subset)),?_⟩
  apply le_trans _ (Hmem V hv).2.le
  exact card_le_card fun _ h => (mem_union.mp (mem_sdiff.mp h).1).resolve_left
    fun a => (mem_sdiff.mp h).2 (u a)

lemma boost (hw : ∀ k, 0 ≤ w k) (p b d j : ℕ) :
    (b:ℝ)^d * total w p (j+d) ≤ total w (p+b*d) j := by
  let H := (range (p+b*d) \ range p).powersetCard d
  have hp : range p ⊆ range (p+b*d) := range_mono (by omega)
  have hv (V) (h : V ∈ H) : Disjoint V (range p) ∧ V.card = d := by
    obtain ⟨h,c⟩ := mem_powersetCard.mp h
    exact ⟨disjoint_left.mpr fun _ e => (mem_sdiff.mp (h e)).2,c⟩
  have eq := rect_mass (fun U hu => mem_powerset.mp hu) hv (fun x => w (x+j))
  have cc : H.card = (b*d).choose d := by
    unfold H
    rw [card_powersetCard,card_sdiff_of_subset hp,card_range,card_range,Nat.add_sub_cancel_left]
  have le : (b:ℝ)^d ≤ H.card := by rw [cc]; exact_mod_cast lower_choose b d
  refine (mul_le_mul_of_nonneg_right le (total_nn hw p (j+d))).trans ?_
  simp only [Nat.add_assoc, Nat.add_comm d j] at eq
  unfold total
  rw [← eq]
  apply mass_mono (w:=fun x => w (x+j)) (fun _ => hw _)
  intro X hx
  obtain ⟨⟨U,V⟩,e,rfl⟩ := mem_image.mp hx
  obtain ⟨hu,hv'⟩ := mem_product.mp e
  exact mem_powerset.mpr (union_subset ((mem_powerset.mp hu).trans hp)
    ((mem_powersetCard.mp hv').1.trans sdiff_subset))



lemma bad_decay {d : ℕ} (hs : 16 ≤ s) (hn : q < n) (hj : s*j ≤ q)
    (hi : s*(j+d) ≤ q) (next : n-q < 1810*s*(j+1))
    (hw : ∀ k, 0 ≤ w k) (light : Light s w (q-s*j) j) :
    block w n (q-s*(j+d)) (j+d) ≤ (1/10:ℝ)^d * block w n (q-s*j) j := by
  have br (k : ℕ) : ((n-q+s*(j+k)).choose (j+k):ℝ) ≤
      (1811*s*Real.exp (3/2))^k * (n-q+s*j).choose j := by
    induction k with
    | zero => simp
    | succ k ih =>
      have g : n-q+s*(j+k)+s ≤ 1811*s*(j+k+1) := by
        rw [show 1811*s*(j+k+1) = 1810*s*(j+1)+1810*s*k+s*(j+k)+s by ring]
        omega
      rw [← Nat.add_assoc,Nat.mul_succ,← Nat.add_assoc,pow_succ',mul_assoc _ (_^_) _]
      exact (bad_step hs (Nat.le_add_left _ _) g).trans
        (mul_le_mul_of_nonneg_left ih (by positivity))
  let b := s/16
  have be : 16*b ≤ s := by unfold b; omega
  let v := s*d-b*d
  have bd := Nat.mul_le_mul_right d be
  rw [Nat.mul_assoc] at bd
  have hv : 15*s*d ≤ 16*v := by rw [Nat.mul_assoc]; unfold v; omega
  have hi' := hi
  rw [Nat.mul_add] at hi'
  have vp : v ≤ q-s*j := by unfold v; omega
  have core := (boost hw (q-s*(j+d)) b d j)
  rw [show q-s*(j+d)+b*d=q-s*j-v by rw [Nat.mul_add]; unfold v; omega] at core
  have co := core.trans (decay hs vp light hw d hv)
  rw [Real.exp_nat_mul] at co
  have bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by unfold b; omega)
  have nn : 0 ≤ total w (q-s*(j+d)) (j+d) := total_nn hw ..
  change ((n-(q-s*(j+d))).choose (j+d):ℝ)*_ ≤ _ * (((n-(q-s*j)).choose j:ℝ)*_)
  rw [show n-(q-s*(j+d))=n-q+s*(j+d) by omega,show n-(q-s*j)=n-q+s*j by omega]
  apply le_of_mul_le_mul_left _ (pow_pos bp d)
  rw [mul_left_comm]
  apply le_trans (mul_le_mul (br d) co (mul_nonneg (pow_nonneg bp.le _) nn) (by positivity))
  have rc := pow_le_pow_left₀ (by positivity) (rate s hs) d
  calc
    _ = (1811*s*Real.exp (3/2)*Real.exp (-15))^d *
        ((n-q+s*j).choose j * total w (q-s*j) j) := by rw [mul_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right rc (mul_nonneg (Nat.cast_nonneg _) (total_nn hw ..))).trans
        (by unfold b; rw [mul_pow]; exact le_of_eq (by ring))



lemma contain_count {U T : Row} (ht : T ⊆ U) (_hj : T.card ≤ j) :
    ((U.powersetCard j).filter (fun R => T ⊆ R)).card ≤ (U.card-T.card).choose (j-T.card) := by
  rw [← card_sdiff_of_subset ht,← card_powersetCard]
  refine card_le_card_of_injOn (fun R => R \ T) ?_ ?_
  · intro R hr
    obtain ⟨r,h⟩ := mem_filter.mp hr
    obtain ⟨hu,he⟩ := mem_powersetCard.mp r
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hu (Subset.refl _),by rw [card_sdiff_of_subset h,he]⟩
  intro R hr V hv e
  have a := (mem_filter.mp hr).2
  have b := (mem_filter.mp hv).2
  exact by simpa only [sdiff_union_of_subset a,sdiff_union_of_subset b] using
    congrArg (fun Z => Z ∪ T) e

lemma remove_chance {t a : ℕ} (ht : t*j ≤ n) (ha : a ≤ j) (hp : 0 < t) :
    ((n-a).choose (j-a):ℝ) ≤ (1/(t:ℝ))^a * n.choose j := by
  have jn : j ≤ n := by
    have := Nat.mul_le_mul_right j hp
    omega
  induction a with
  | zero => simp
  | succ a ih =>
    have e := Nat.add_one_mul_choose_eq (n-(a+1)) (j-(a+1))
    rw [show n-(a+1)+1=n-a by omega,show j-(a+1)+1=j-a by omega] at e
    have g : t*(j-a) ≤ n-a := by
      rw [Nat.mul_sub]
      have := Nat.mul_le_mul_right a hp
      omega
    have z : t*(n-(a+1)).choose (j-(a+1)) ≤ (n-a).choose (j-a) := by
      apply le_of_mul_le_mul_right _ (show 0 < j-a by omega)
      rw [← e,mul_right_comm]
      exact Nat.mul_le_mul_right _ g
    rw [pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
    rw [one_div,inv_mul_eq_div]
    exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact_mod_cast z)

lemma chance (hs : 16 ≤ s) {U S : Row} (sub : S ⊆ U) (low : 1810*s*j ≤ U.card)
    (d : ℕ) (size : S.card ≤ s*d) :
    ((((U.powersetCard j).filter (fun R => d ≤ 2*(S ∩ R).card)).card:ℕ):ℝ) ≤
      (1/12:ℝ)^d * (U.powersetCard j).card := by
  let H := U.powersetCard j
  let E := H.filter (fun R => d ≤ 2*(S ∩ R).card)
  have sp : (0:ℝ) < s := by exact_mod_cast (show 0<s by omega)
  have mg := mgf H (fun _ => 1) (fun R => S ∩ R) S 255 (1/(1810*s:ℝ)) H.card
    (by norm_num) (fun _ _ => inter_subset_left) (by
      intro T ht
      have htu := ht.trans sub
      have eq : H.filter (fun R => T ⊆ S ∩ R) = H.filter (fun R => T ⊆ R) := by
        ext R
        simp only [mem_filter,subset_inter_iff,ht,true_and]
      rw [eq,sum_const,nsmul_eq_mul,mul_one]
      by_cases le : T.card ≤ j
      · have g := remove_chance low le (by positivity)
        rw [Nat.cast_mul,Nat.cast_ofNat] at g
        unfold H
        rw [card_powersetCard]
        exact (Nat.cast_le.mpr (contain_count htu le)).trans g
      have he : H.filter (fun R => T ⊆ R) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro R hr
        obtain ⟨r,h⟩ := mem_filter.mp hr
        have := card_le_card h
        have := (mem_powersetCard.mp r).2
        omega
      rw [he,card_empty,Nat.cast_zero]
      positivity)
  have base : Real.exp (1/4) ≤ 4/3 := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul,show ((4:ℕ):ℝ)*(1/4)=1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  have mn : (1+255*(1/(1810*s:ℝ)))^S.card ≤ (4/3:ℝ)^d := by
    have t := Real.add_one_le_exp (255*(1/(1810*s:ℝ)))
    rw [add_comm] at t
    refine (pow_le_pow_left₀ (by positivity) t S.card).trans ?_
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le base d)
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
    have g : (S.card:ℝ) ≤ s*d := by exact_mod_cast size
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) S.card]
  apply le_of_mul_le_mul_left _ (show 0 < (16:ℝ)^d by positivity)
  rw [← mul_assoc,← mul_pow,show (16:ℝ)*(1/12)=4/3 by norm_num]
  refine le_trans ?_ (mg.trans (mul_le_mul_of_nonneg_right mn (Nat.cast_nonneg _)))
  change 16^d * (E.card:ℝ) ≤ _
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  have eh : E ⊆ H := filter_subset _ _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg eh (fun _ _ _ => by positivity))
  refine sum_le_sum (fun R hr => ?_)
  rw [mul_one,show (1:ℝ)+255=16^2 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (mem_filter.mp hr).2



lemma cover_sum {α β : Type} [Nonempty β] [DecidableEq β] {G : Finset α} {T : Finset β} {W : α → ℝ}
    (hw : ∀ U, 0 ≤ W U) (B : β → Finset α) (cov : ∀ U ∈ G, ∃ v ∈ T, U ∈ B v) :
    ∑ U ∈ G, W U ≤ ∑ v ∈ T, ∑ U ∈ B v, W U := by
  classical
  choose! f hf hB using cov
  rw [← sum_fiberwise_of_maps_to hf W]
  refine sum_le_sum (fun v _ => sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hw _))
  intro U hu
  obtain ⟨h,rfl⟩ := mem_filter.mp hu
  exact hB U h

lemma geometric {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (m : ℕ) :
    ∑ i ∈ range m, r^i ≤ 1/(1-r) := by
  rw [le_div_iff₀ (sub_pos.mpr h1)]
  linarith only [geom_sum_mul r m,pow_nonneg hr m]

lemma geom_pos {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (T : Row) (m : ℕ) (ht : ∀ i ∈ T, m ≤ i) :
    ∑ i ∈ T, r^i ≤ r^m*(1/(1-r)) := by
  let N := T.sup id + 1
  have sub : T ⊆ (range N).image (fun i => m+i) := by
    intro i hi
    have im := ht i hi
    have le : i ≤ T.sup id := le_sup (f:=id) hi
    exact mem_image.mpr ⟨i-m,mem_range.mpr (by unfold N; omega),by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (f:=fun i => r^i)
    (fun _ _ _ => pow_nonneg hr _)).trans ?_
  rw [sum_image (fun i _ j _ e => Nat.add_left_cancel e)]
  simp only [pow_add,← mul_sum]
  exact mul_le_mul_of_nonneg_left (geometric hr h1 _) (pow_nonneg hr _)



def band (s q i j : ℕ) := range (cut s q i) \ range (cut s q j)
def pool (n s q j : ℕ) := range n \ range (cut s q j)

lemma pool_card (hn : q < n) (hj : s*j ≤ q) :
    (pool n s q j).card = n-q+s*j := by
  have g : cut s q j ≤ n := by unfold cut; omega
  rw [pool,card_sdiff_of_subset (range_mono g),card_range,card_range,cut]
  omega

lemma event (hs : 16 ≤ s) (_hn : q < n) (hj : Good n s q j) (V : Row)
    (hV : V ⊆ pool n s q j) (low : 1810*s*j ≤ V.card) (d : ℕ) (hd : d ≤ j) :
    (((V.powersetCard j).filter (fun R => d ≤ 2*(R ∩ range (cut s q (j-d))).card)).card:ℝ) ≤
      (1/12:ℝ)^d * (V.powersetCard j).card := by
  let B := range (cut s q (j-d))
  have sub : V ∩ B ⊆ band s q (j-d) j := by
    intro x h
    obtain ⟨hv,hb⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨hb,(mem_sdiff.mp (hV hv)).2⟩
  have e : cut s q (j-d) = cut s q j+s*d := by
    rw [cut_diff hj.1 (Nat.sub_le _ _),Nat.sub_sub_self hd]
  have le : (V ∩ B).card ≤ s*d := by
    apply (card_le_card sub).trans
    have l : cut s q j ≤ cut s q (j-d) := by omega
    rw [band,card_sdiff_of_subset (range_mono l),card_range,card_range,e]
    omega
  have ee : (V.powersetCard j).filter (fun R => d ≤ 2*(R ∩ B).card) =
      (V.powersetCard j).filter (fun R => d ≤ 2*(V ∩ B ∩ R).card) := by
    ext R
    rw [mem_filter,mem_filter]
    exact and_congr_right fun h => by
      have v := (mem_powersetCard.mp h).1
      have eq : R ∩ B = V ∩ B ∩ R := by ext; simp only [mem_inter]; grind
      rw [eq]
  exact ee.symm ▸ chance hs inter_subset_left low d le

lemma fat_tail (hs : 16 ≤ s) (hn : q < n) (hj : Good n s q j) (hi : i ≤ j) :
    (3/4:ℝ)^(j-i)*((n-cut s q j).choose j:ℝ) ≤ ((pool n s q i).powersetCard j).card := by
  have si := (Nat.mul_le_mul_left s hi).trans hj.1
  have low : 1810*s*j ≤ (pool n s q i).card := by
    rw [pool_card hn si]
    exact hj.2.trans (Nat.le_add_right ..)
  have b := binom_incr (d:=s*(j-i)) (show 16 ≤ 1810*s by omega) low
  have e : (pool n s q i).card+s*(j-i) = n-cut s q j := by
    rw [pool_card hn si,Nat.mul_sub]
    have := hj.1
    have := Nat.mul_le_mul_left s hi
    unfold cut
    omega
  rw [e,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at b
  have et : Real.exp (1/4) ≤ 4/3 := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul,show ((4:ℕ):ℝ)*(1/4)=1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  have sr : (16:ℝ) ≤ s := by exact_mod_cast hs
  have r : (s:ℝ)*↑(j-i)*(1/(1810*s-1)) ≤ ↑(j-i)*(1/4:ℝ) := by
    rw [mul_comm (s:ℝ),mul_assoc]
    gcongr
    have : (0:ℝ) < 1810*s-1 := by linarith
    rw [← mul_div_assoc,div_le_div_iff₀ this (by norm_num)]
    linarith
  have be := Real.exp_le_exp.mpr r
  rw [Real.exp_nat_mul] at be
  have bl := be.trans (pow_le_pow_left₀ (Real.exp_pos _).le et (j-i))
  rw [card_powersetCard]
  apply le_trans (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right bl
    (Nat.cast_nonneg _))) (by positivity))
  rw [← mul_assoc,← mul_pow,show (3:ℝ)/4*(4/3)=1 by norm_num,one_pow,one_mul]

lemma regular (hs : 16 ≤ s) (hn : q < n) (hj : Good n s q j) (hi : i ≤ j) :
    ∃ H ⊆ (pool n s q i).powersetCard j,
    (4/5:ℝ)*(3/4:ℝ)^(j-i)*((n-cut s q j).choose j:ℝ) ≤ H.card ∧
    ∀ R ∈ H, ∀ U ⊆ range (cut s q j), First s q (U ∪ R) j := by
  let V := pool n s q i
  let D := (range (j+1)).erase 0
  let E (d : ℕ) := (V.powersetCard j).filter (fun R => d ≤ 2*(R ∩ range (cut s q (j-d))).card)
  let H := V.powersetCard j \ D.biUnion E
  have si := (Nat.mul_le_mul_left s hi).trans hj.1
  have low : 1810*s*j ≤ V.card := by
    unfold V
    rw [pool_card hn si]
    exact hj.2.trans (Nat.le_add_right ..)
  have cutle : cut s q j ≤ cut s q i := by rw [cut_diff hj.1 hi]; omega
  have sub : V ⊆ pool n s q j :=
    sdiff_subset_sdiff (Subset.refl _) (range_mono cutle)
  refine ⟨H,sdiff_subset,?_,?_⟩
  · have bd : ((D.biUnion E).card:ℝ) ≤ 1/11*(V.powersetCard j).card := by
      have le := geom_pos (r:=(1/12:ℝ)) (by norm_num) (by norm_num) D 1 (fun d hd => by
        have := (mem_erase.mp hd).1; omega)
      norm_num at le
      calc
        _ ≤ ∑ d ∈ D, ((E d).card:ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ d ∈ D, (1/12:ℝ)^d*(V.powersetCard j).card :=
          sum_le_sum fun d hd => event hs hn hj V sub low d
            (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hd).2))
        _ ≤ _ := by rw [← sum_mul]; gcongr
    have add : ((V.powersetCard j).card:ℝ) ≤ H.card + ((D.biUnion E).card:ℝ) := by
      exact_mod_cast (card_le_card_sdiff_add_card (s:=V.powersetCard j) (t:=D.biUnion E))
    have ll : (3/4:ℝ)^(j-i)*((n-cut s q j).choose j:ℝ) ≤ (V.powersetCard j).card :=
      fat_tail hs hn hj hi
    linarith only [bd,add,ll,Nat.cast_nonneg (α:=ℝ) (V.powersetCard j).card]
  intro R hr U hu
  obtain ⟨r,h⟩ := mem_sdiff.mp hr
  obtain ⟨vr,cr⟩ := mem_powersetCard.mp r
  have a : (U ∪ R) \ range (cut s q j) = R := by
    have nx (x) (hx : x ∈ R) := (mem_sdiff.mp (sub (vr hx))).2
    ext x; simp only [mem_union,mem_sdiff]; grind
  refine ⟨hj.1,by rw [tail,a,cr],?_⟩
  intro b hb hq
  by_contra! le
  let k := tail (U ∪ R) b
  have g : s*k < s*j := by
    change b+s*k ≤ q at le
    unfold cut at hb
    omega
  have kj : k < j := lt_of_not_ge fun e => (Nat.mul_le_mul_left s e).not_gt g
  have dk : j-(j-k)=k := Nat.sub_sub_self kj.le
  have e : j-k ∈ D := mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  have l : tail R (cut s q k) ≤ k := by
    have cb : b ≤ cut s q k := by unfold cut k; omega
    exact (tail_anti _ cb).trans (card_le_card (sdiff_subset_sdiff subset_union_right (Subset.refl _)))
  apply h
  refine mem_biUnion.mpr ⟨j-k,e,mem_filter.mpr ⟨r,?_⟩⟩
  rw [dk]
  unfold tail at l
  have := card_sdiff_add_card_inter R (range (cut s q k))
  omega



noncomputable def inner (w : ℕ → ℝ) (j : ℕ) (G : Fam) := ∑ U ∈ G, w (U.card+j)

lemma small (hw : ∀ k, 0 ≤ w k) (light : Light s w p j) (S : Row) (hs : S ⊆ range p) (l : ℕ) :
    inner w j ((range p).powerset.filter fun U => (S ∩ U).card ≤ l) ≤
    4^l * (1-12/(s:ℝ))^S.card * total w p j := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (avoid hw light S hs) (by positivity))
  rw [mul_sum,inner]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset
    (fun U => (S ∩ U).card ≤ l) _) (fun _ _ _ => mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (hw _))))
  refine sum_le_sum (fun U hu => ?_)
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (hw _)
  rw [one_div,inv_pow,← div_eq_mul_inv]
  exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hu).2)

lemma small_point (hw : ∀ k, 0 ≤ w k) (light : Light s w p j)
    (S : Row) (hs : S ⊆ range p) (l x : ℕ) (hx : x ∈ range p)
    (G : Fam) (hg : ∀ U ∈ G, U ⊆ range p ∧ x ∈ U ∧ (S ∩ U).card ≤ l) :
    S.card * inner w j G ≤
    ((l:ℝ)+1)*(4^(l+1)*(1-12/(s:ℝ))^S.card * total w p j) := by
  let H := (range p).powerset.filter fun U => (S ∩ U).card ≤ l+1
  have sub (y) (hy : y ∈ S) : G.image (sw x y) ⊆ H.filter (fun U => y ∈ U) := by
    intro U hu
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨vp,xv,b⟩ := hg V hv
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (sw_range hx (hs hy) vp),?_⟩,by
      simpa [sw_mem] using xv⟩
    have e : S ∩ sw x y V ⊆ insert y (S ∩ V) := by
      intro z hz
      obtain ⟨sz,vz⟩ := mem_inter.mp hz
      by_cases h : z = y
      · simp [h]
      refine mem_insert_of_mem (mem_inter.mpr ⟨sz,?_⟩)
      by_cases g : z = x
      · exact g.symm ▸ xv
      simpa [sw_mem,Equiv.swap_apply_of_ne_of_ne g h] using vz
    exact (card_le_card e).trans ((card_insert_le ..).trans (by omega))
  have le (y) (hy : y ∈ S) : inner w j G ≤ inner w j (H.filter (fun U => y ∈ U)) := by
    have inj : Set.InjOn (sw x y) ↑G := by
      intro U _ V _ e
      simpa only [sw_twice] using congrArg (sw x y) e
    have eq : inner w j (G.image (sw x y)) = inner w j G := by
      simp only [inner,sum_image inj,sw_card]
    rw [← eq]
    exact sum_le_sum_of_subset_of_nonneg (sub y hy) (fun _ _ _ => hw _)
  calc
    _ = ∑ _y ∈ S, inner w j G := by simp
    _ ≤ ∑ y ∈ S, inner w j (H.filter (fun U => y ∈ U)) := sum_le_sum le
    _ ≤ ((l:ℝ)+1)*inner w j H := by
      simp only [inner,sum_filter]
      rw [sum_comm,mul_sum]
      refine sum_le_sum (fun U hu => ?_)
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hw _)
      rw [show S.filter (fun y => y ∈ U) = S ∩ U by ext; simp]
      exact_mod_cast (show (S ∩ U).card ≤ l+1 from (mem_filter.mp hu).2)
    _ ≤ _ := mul_le_mul_of_nonneg_left (small hw light S hs _) (by positivity)

def fee (s h l : ℕ) := (s/3)*l + (s-s/3)*h
def lastPart (p v : ℕ) := range p \ range (p-v)

lemma est (hs : 16 ≤ s) (h l : ℕ) :
    (4:ℝ)^l * (1-12/(s:ℝ))^(fee s h l) ≤ (1/5:ℝ)^l * (1/2800:ℝ)^h := by
  have sr : (16:ℝ) ≤ s := by exact_mod_cast hs
  have sp : (0:ℝ) < s := by linarith
  have ee := Real.add_one_le_exp (-12/(s:ℝ))
  rw [neg_div,add_comm,← sub_eq_add_neg] at ee
  have nh : 0 ≤ 1-12/(s:ℝ) := sub_nonneg.mpr ((div_le_one sp).mpr (by linarith))
  have e := pow_le_pow_left₀ nh ee (fee s h l)
  rw [← Real.exp_nat_mul] at e
  have a : 3*s*l + 8*s*h ≤ 12*fee s h l := by
    have a := Nat.mul_le_mul_right l (show 3*s ≤ 12*(s/3) by omega)
    have b := Nat.mul_le_mul_right h (show 8*s ≤ 12*(s-s/3) by omega)
    unfold fee
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc 12 _ h]
    omega
  have b : 3*(s:ℝ)*l+8*s*h ≤ 12*fee s h l := by exact_mod_cast a
  have eq : (fee s h l:ℝ)*(-12/(s:ℝ)) ≤ l*(-3:ℝ)+h*(-8:ℝ) := by
    field_simp
    linarith
  rw [neg_div] at eq
  have z := e.trans (Real.exp_le_exp.mpr eq)
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul] at z
  apply (mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ 4^l by positivity)).trans
  rw [← mul_assoc,← mul_pow]
  have e1 : (2.718:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have e3 : 20 ≤ Real.exp 3 := by
    have le := pow_le_pow_left₀ (by norm_num) e1 3
    rw [← Real.exp_nat_mul] at le
    norm_num at le
    linarith
  have e8 : 2800 ≤ Real.exp 8 := by
    have le := pow_le_pow_left₀ (by norm_num) e1 8
    rw [← Real.exp_nat_mul] at le
    norm_num at le
    linarith
  have h1 : 4*Real.exp (-3) ≤ 1/5 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h2 : Real.exp (-8) ≤ 1/2800 := by
    rw [Real.exp_neg,← one_div]
    gcongr
  gcongr



lemma fee_cover (G : Fam) (g : ∀ U ∈ G, U ⊆ range p ∧ Sparse s p h U) :
    ∀ U ∈ G, ∃ l ∈ (range (p+1)).filter (fun l => fee s h l ≤ p),
      U ∈ G.filter fun U => (lastPart p (fee s h l) ∩ U).card ≤ l := by
  intro U hu
  obtain ⟨hp,b,hb,e⟩ := g U hu
  let l := tail U b
  have le : b + fee s h l ≤ p := by rw [fee,← Nat.add_assoc]; exact e
  have lp : l ≤ p := (card_le_card sdiff_subset).trans
    ((card_le_card hp).trans_eq (card_range _))
  refine ⟨l,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,mem_filter.mpr ⟨hu,?_⟩⟩
  refine card_le_card (fun x hx => ?_)
  obtain ⟨h1,h2⟩ := mem_inter.mp hx
  have := (mem_sdiff.mp h1).2
  exact mem_sdiff.mpr ⟨h2,fun e => this (range_mono (by omega) e)⟩

lemma sparse_bound (hs : 16 ≤ s) (hw : ∀ k, 0 ≤ w k) (light : Light s w p j)
    (G : Fam) (g : ∀ U ∈ G, U ⊆ range p ∧ Sparse s p h U) :
    inner w j G ≤ 2*(1/2800:ℝ)^h*total w p j := by
  let T := (range (p+1)).filter fun l => fee s h l ≤ p
  let B (l : ℕ) := G.filter fun U => (lastPart p (fee s h l) ∩ U).card ≤ l
  have le := cover_sum (W:=fun U => w (U.card+j)) (fun U => hw _) B (fee_cover G g)
  have nn := total_nn hw p j
  calc
    inner w j G ≤ ∑ l ∈ T, inner w j (B l) := le
    _ ≤ ∑ l ∈ T, ((1/5:ℝ)^l * (1/2800)^h * total w p j) := by
      refine sum_le_sum fun l hl => ?_
      let S := lastPart p (fee s h l)
      have cs : S.card = fee s h l := by
        unfold S lastPart
        rw [card_sdiff_of_subset (range_mono (Nat.sub_le ..)),card_range,card_range,
          Nat.sub_sub_self (mem_filter.mp hl).2]
      have a := small hw light S sdiff_subset l
      rw [cs] at a
      apply le_trans _ (a.trans (mul_le_mul_of_nonneg_right (est hs h l) nn))
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hw _)
      intro U hu
      obtain ⟨hU,b⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_powerset.mpr (g U hU).1,b⟩
    _ ≤ _ := by
      rw [← sum_mul,← sum_mul]
      have b := geom_pos (r:=(1/5:ℝ)) (by norm_num) (by norm_num) T 0 (fun _ _ => Nat.zero_le _)
      have : ∑ i ∈ T, (1/5:ℝ)^i ≤ 2 := b.trans (by norm_num)
      gcongr

lemma sparse_single (hs : 16 ≤ s) (hp : 1 ≤ h) (hw : ∀ k, 0 ≤ w k) (light : Light s w p j)
    (x : ℕ) (hx : x ∈ range p) (G : Fam)
    (g : ∀ U ∈ G, U ⊆ range p ∧ Sparse s p h U ∧ x ∈ U) :
    (s:ℝ) * inner w j G ≤ 10*(1/2800:ℝ)^h*total w p j := by
  let T := (range (p+1)).filter fun l => fee s h l ≤ p
  let B (l : ℕ) := G.filter fun U => (lastPart p (fee s h l) ∩ U).card ≤ l
  have le := cover_sum (W:=fun U => w (U.card+j)) (fun U => hw _) B
    (fee_cover G (fun U hu => ⟨(g U hu).1,(g U hu).2.1⟩))
  have nn := total_nn hw p j
  calc
    _ ≤ s * ∑ l ∈ T, inner w j (B l) := mul_le_mul_of_nonneg_left le (by positivity)
    _ ≤ ∑ l ∈ T, (6*(2/5:ℝ)^l * (1/2800)^h * total w p j) := by
      rw [mul_sum]
      refine sum_le_sum fun l hl => ?_
      let S := lastPart p (fee s h l)
      have cs : S.card = fee s h l := by
        unfold S lastPart
        rw [card_sdiff_of_subset (range_mono (Nat.sub_le ..)),card_range,card_range,
          Nat.sub_sub_self (mem_filter.mp hl).2]
      have ff : 2*s ≤ 3*S.card := by
        rw [cs,fee]
        have := Nat.mul_le_mul_left (s-s/3) hp
        omega
      have a := small_point hw light S sdiff_subset l x hx (B l) (fun U hu => by
        obtain ⟨hh,bb⟩ := mem_filter.mp hu
        exact ⟨(g U hh).1,(g U hh).2.2,bb⟩)
      have ss : (s:ℝ) ≤ (3/2:ℝ)*S.card := by
        have f : 2*(s:ℝ) ≤ 3*S.card := by exact_mod_cast ff
        linarith
      have b : (l:ℝ)+1 ≤ 2^l := by
        simpa only [mul_one,add_comm (1:ℝ),one_add_one_eq_two] using one_add_mul_le_pow
          (show (-2:ℝ) ≤ 1 by norm_num) l
      have en : 0 ≤ 4^l * (1-12/(s:ℝ))^S.card := by
        have sr : (16:ℝ) ≤ s := by exact_mod_cast hs
        have np : 0 ≤ 1-12/(s:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
        positivity
      have est' := est hs h l
      rw [← cs] at est'
      have alt := mul_le_mul b est' en (by positivity)
      calc
        _ ≤ (3/2:ℝ)*S.card * inner w j (B l) := mul_le_mul_of_nonneg_right ss
          (sum_nonneg fun _ _ => hw _)
        _ ≤ (3/2:ℝ)*(((l:ℝ)+1)*(4^(l+1)*(1-12/(s:ℝ))^S.card * total w p j)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a (by norm_num)
        _ = 6*((l+1:ℝ)*(4^l * (1-12/(s:ℝ))^S.card))*total w p j := by rw [pow_succ]; ring
        _ ≤ 6*(2^l*((1/5:ℝ)^l*(1/2800)^h))*total w p j := by gcongr
        _ = _ := by rw [show (2/5:ℝ)=2*(1/5) by norm_num,mul_pow]; ring
    _ ≤ _ := by
      rw [← sum_mul,← sum_mul,← mul_sum]
      have b := geom_pos (r:=(2/5:ℝ)) (by norm_num) (by norm_num) T 0 (fun _ _ => Nat.zero_le _)
      have : 6*∑ i ∈ T, (2/5:ℝ)^i ≤ 10 := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) nn



lemma pointed (hs : 16 ≤ s) (hp : 1 ≤ h) (hw : ∀ k, 0 ≤ w k) (light : Light s w p j)
    (D : Row) (G : Fam)
    (g : ∀ U ∈ G, U ⊆ range p ∧ Sparse s p h U ∧ ∃ x ∈ D, x ∈ U) :
    (s:ℝ) * inner w j G ≤ D.card * (10*(1/2800:ℝ)^h*total w p j) := by
  let B (x : ℕ) := G.filter fun U => x ∈ U
  have le := cover_sum (W:=fun U => w (U.card+j)) (fun U => hw _) B
    (T:=D ∩ range p) (G:=G) (by
      intro U hu
      obtain ⟨hu',_,x,hx,h'⟩ := g U hu
      exact ⟨x,mem_inter.mpr ⟨hx,hu' h'⟩,mem_filter.mpr ⟨hu,h'⟩⟩)
  apply (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) s)).trans
  rw [mul_sum]
  have nn := total_nn hw p j
  refine le_trans (b:=∑ _x ∈ D ∩ range p, 10*(1/2800:ℝ)^h*total w p j) ?_ ?_
  · refine sum_le_sum fun x hx => sparse_single hs hp hw light x (mem_inter.mp hx).2 (B x) ?_
    intro U hu
    obtain ⟨u,v⟩ := mem_filter.mp hu
    exact ⟨(g U u).1,(g U u).2.1,v⟩
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_left)) (by positivity)

def Rich (s p k : ℕ) (U : Row) :=
  ∀ b ≤ p, p < b+(s-k)*tail U b+k

lemma rich_low (hs : 16 ≤ s) (hk : 2*k ≤ s) (hw : ∀ k, 0 ≤ w k)
    (light : Light s w p j) :
    ∃ G : Fam, (∀ U ∈ G, U ⊆ range p ∧ Rich s p k U) ∧
      (k:ℝ)*total w p j ≤ (s:ℝ)*inner w j G := by
  classical
  let G := (range p).powerset.filter (Rich s p k)
  refine ⟨G,fun U hu => ⟨mem_powerset.mp (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩,?_⟩
  have nn := total_nn hw p j
  have kr : 2*(k:ℝ) ≤ s := by exact_mod_cast hk
  by_cases kp : p < k
  · have e : G = (range p).powerset := filter_true_of_mem (by intro U hu b hb; omega)
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) nn
  have kp' : k ≤ p := by omega
  let B := (range (p-k)).powerset
  let D := lastPart p k
  let E := (range p).powerset.filter (fun U => Sparse s p 1 U ∧ ∃ x ∈ D, x ∈ U)
  have de : D.card = k := by
    unfold D lastPart
    rw [card_sdiff_of_subset (range_mono (Nat.sub_le ..)),card_range,card_range,Nat.sub_sub_self kp']
  have le := pointed hs (le_refl 1) hw light D E (fun U hu =>
    ⟨mem_powerset.mp (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩)
  rw [de,pow_one] at le
  have cov : (range p).powerset ⊆ G ∪ B ∪ E := by
    intro U hu
    by_cases r : Rich s p k U
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hu,r⟩))
    by_cases u : U ⊆ range (p-k)
    · exact mem_union_left _ (mem_union_right _ (mem_powerset.mpr u))
    obtain ⟨x,xu,xn⟩ := not_subset.mp u
    have xd : x ∈ D := mem_sdiff.mpr ⟨mem_powerset.mp hu xu,xn⟩
    refine mem_union_right _ (mem_filter.mpr ⟨hu,?_,x,xd,xu⟩)
    unfold Rich at r
    push Not at r
    obtain ⟨b,hb,g⟩ := r
    have v : b ≤ p-k := by omega
    have t : 1 ≤ tail U b := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨xu,fun e => xn (range_mono v e)⟩⟩
    have m := Nat.mul_le_mul_left (s-k-s/3) t
    rw [Nat.mul_one,Nat.sub_mul, Nat.sub_mul] at m
    have l := Nat.mul_le_mul_right (tail U b) (show s/3 ≤ s-k by omega)
    rw [Nat.sub_mul] at l g
    refine ⟨b,hb,?_⟩
    omega
  have un (A B : Fam) : inner w j (A ∪ B) ≤ inner w j A+inner w j B := by
    have su : inner w j (A ∪ B) + inner w j (A ∩ B) = inner w j A+inner w j B := sum_union_inter
    have h : 0 ≤ inner w j (A ∩ B) := sum_nonneg (fun _ _ => hw _)
    unfold inner at *
    linarith only [su,h]
  have bnd : total w p j ≤ inner w j G+inner w j B+inner w j E :=
    (sum_le_sum_of_subset_of_nonneg cov (fun _ _ _ => hw _)).trans
      ((un _ _).trans (add_le_add_left (un _ _) _))
  have sr : (16:ℝ) ≤ s := by exact_mod_cast hs
  have sp : (0:ℝ) < s := by linarith
  have z : 0 ≤ 1-16/(s:ℝ) := sub_nonneg.mpr ((div_le_one sp).mpr sr)
  have e : (1+16/(s:ℝ))*(1-16/(s:ℝ)) ≤ 1 := by nlinarith [sq_nonneg (16/(s:ℝ))]
  have z1 := one_add_mul_le_pow (show (-2:ℝ) ≤ 16/(s:ℝ) by
    linarith [show (0:ℝ) ≤ 16/(s:ℝ) by positivity]) k
  have z2 : (1+k*(16/(s:ℝ)))*(1-16/s)^k ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right z1 (pow_nonneg z k)).trans
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) e
  have z3 : (1-16/(s:ℝ))^k ≤ 1-3/2*(k:ℝ)/s := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1+k*(16/(s:ℝ)) by positivity)
    apply z2.trans
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left kr (Nat.cast_nonneg (α:=ℝ) k)]
  have z4 : inner w j B ≤ (1-3/2*(k:ℝ)/s)*total w p j :=
    (light k kp').trans (mul_le_mul_of_nonneg_right z3 nn)
  have z5 := mul_le_mul_of_nonneg_left z4 sp.le
  rw [← mul_assoc, mul_sub,mul_one,mul_div_cancel₀ _ sp.ne'] at z5
  linarith only [le,z5,mul_le_mul_of_nonneg_left bnd sp.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) nn]



def Fit (s q i j k : ℕ) (Y : Row) :=
  ∀ b, cut s q j < b → b ≤ cut s q i → q < b+(s-k)*j+k*tail Y b

def window (s q i j k : ℕ) :=
  range (cut s q j + 2*k*(j-i)) \ range (cut s q j)

lemma fit_exists (hs : 16 ≤ s) (hj : s*j ≤ q) (G : Fam) (hg : G.Nonempty)
    (h : ∀ Y ∈ G, First s q Y i ∧ j < tail Y (cut s q j)) :
    ∃ k, 1 ≤ k ∧ 2*k ≤ s ∧ (∃ Y ∈ G, Fit s q i j k Y) ∧
    (s ≤ 3*k ∨ ∀ Y ∈ G, ∃ x ∈ window s q i j k, x ∈ Y ∩ range (cut s q i)) := by
  classical
  have hc : cut s q j + s*j = q := Nat.sub_add_cancel hj
  let T := (range (s+1)).filter (fun k => 2*k ≤ s ∧ ∃ Y ∈ G, Fit s q i j k Y)
  have one : 1 ∈ T := by
    obtain ⟨Y,hy⟩ := hg
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,Y,hy,?_⟩
    intro b hb _
    have le : tail Y (cut s q j) ≤ tail Y b + (b-cut s q j) := by
      have sub : Y \ range (cut s q j) ⊆ (Y \ range b) ∪ (range b \ range (cut s q j)) := by
        intro x hx
        simp only [mem_sdiff,mem_union] at *
        tauto
      have g := (card_le_card sub).trans (card_union_le _ _)
      rw [card_sdiff_of_subset (range_mono hb.le),card_range,card_range] at g
      exact g
    have e : (s-1)*j+j = s*j := by rw [← Nat.succ_mul,show (s-1).succ=s by omega]
    have := (h Y hy).2
    omega
  let k := T.max' ⟨1,one⟩
  have mk : k ∈ T := max'_mem _ _
  have kp : 1 ≤ k := le_max' _ _ one
  obtain ⟨_,le,ex⟩ := mem_filter.mp mk
  refine ⟨k,kp,le,ex,?_⟩
  by_cases sk : s ≤ 3*k
  · exact Or.inl sk
  right
  intro Y hy
  have nk : ¬ Fit s q i j (k+1) Y := by
    intro x
    have a : k+1 ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,Y,hy,x⟩
    have b : k+1 ≤ k := le_max' _ _ a
    omega
  unfold Fit at nk
  push Not at nk
  obtain ⟨b,hb,bi,l⟩ := nk
  obtain ⟨f,t⟩ := h Y hy
  have it := tail_anti Y bi
  rw [f.2.1] at it
  have eq : (s-(k+1))*j+(k+1)*j = s*j := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have ab : tail Y b < j := by
    by_contra! g
    have := Nat.mul_le_mul_left (k+1) g
    omega
  have v : b ≤ cut s q j + 2*k*(j-i) := by
    have g := Nat.mul_le_mul_left (k+1) it
    have m := Nat.mul_le_mul_right (j-i) (show k+1 ≤ 2*k by omega)
    rw [Nat.mul_sub] at m
    omega
  have g : ¬ Y \ range (cut s q j) ⊆ Y \ range b := by
    intro z
    have e : tail Y (cut s q j) ≤ tail Y b := card_le_card z
    omega
  obtain ⟨x,hx,nx⟩ := not_subset.mp g
  obtain ⟨xy,xj⟩ := mem_sdiff.mp hx
  have xb : x ∈ range b := by by_contra z; exact nx (mem_sdiff.mpr ⟨xy,z⟩)
  exact ⟨x,mem_sdiff.mpr ⟨range_mono v xb,xj⟩,mem_inter.mpr ⟨xy,range_mono bi xb⟩⟩

lemma excluded (ok : Ok n s q F) (down : Down F) (ks : k ≤ s)
    (hy : Y ∈ F) (fy : First s q Y i) (out : j < tail Y (cut s q j)) (fit : Fit s q i j k Y)
    {U R : Row} (hu : U ⊆ range (cut s q j)) (rich : Rich s (cut s q j) k U)
    (hr : R ⊆ range n \ range (cut s q i)) (cr : R.card = j)
    (fx : First s q (U ∪ R) j) (le : cut s q j ≤ cut s q i) : U ∪ R ∉ F := by
  intro z
  obtain ⟨b,hb,g⟩ := hit2 ok down z hy (Nat.sub_le s k)
  rw [Nat.sub_sub_self ks] at g
  have eq : (s-k)*j+k*j=s*j := by rw [← Nat.add_mul,Nat.sub_add_cancel ks]
  have e : cut s q j+s*j=q := Nat.sub_add_cancel fx.1
  by_cases t : b ≤ cut s q j
  · have dj : Disjoint (U \ range b) R := disjoint_left.mpr fun x hx xr =>
      (mem_sdiff.mp (hr xr)).2 (range_mono le (hu (mem_sdiff.mp hx).1))
    have eg : tail (U ∪ R) b = tail U b + j := by
      have sub : (U ∪ R) \ range b = (U \ range b) ∪ R := by
        have y (x) (xr : x ∈ R) : x ∉ range b := fun h =>
          (mem_sdiff.mp (hr xr)).2 (range_mono (t.trans le) h)
        ext; simp only [mem_union,mem_sdiff]; grind
      rw [tail,sub,card_union_of_disjoint dj,cr,tail]
    rw [eg,Nat.mul_add] at g
    have h := Nat.mul_le_mul_left k (out.trans_le (tail_anti _ t) : j+1 ≤ tail Y b)
    rw [Nat.mul_succ] at h
    have := rich b t
    omega
  by_cases v : b ≤ cut s q i
  · have h : j ≤ tail (U ∪ R) b := by
      rw [← cr]
      exact card_le_card fun x hx => mem_sdiff.mpr ⟨mem_union_right _ hx,fun h =>
        (mem_sdiff.mp (hr hx)).2 (range_mono v h)⟩
    have := Nat.mul_le_mul_left (s-k) h
    have := fit b (by omega) v
    omega
  have h1 := fx.2.2 b (by omega) hb
  have h2 := fy.2.2 b (by omega) hb
  rcases le_total (tail (U ∪ R) b) (tail Y b) with h|h
  · have h3 := Nat.mul_le_mul_left k h
    have he : (s-k)*tail (U ∪ R) b+k*tail (U ∪ R) b = s*tail (U ∪ R) b := by
      rw [← Nat.add_mul,Nat.sub_add_cancel ks]
    omega
  have h3 := Nat.mul_le_mul_left (s-k) h
  have he : (s-k)*tail Y b+k*tail Y b = s*tail Y b := by rw [← Nat.add_mul,Nat.sub_add_cancel ks]
  omega



def home (n s q j : ℕ) := model n j (range (cut s q j))
def cores (s q i : ℕ) (G : Fam) := G.image fun X => X ∩ range (cut s q i)

lemma mn (hw : ∀ k, 0 ≤ w k) (G : Fam) : 0 ≤ mass w G := sum_nonneg fun _ _ => hw _

lemma rect_up {G H : Fam} {p : ℕ} (hw : ∀ k, 0 ≤ w k) (_hg : G ⊆ (range n).powerset)
    (_ht : ∀ X ∈ G, tail X p = j)
    (hh : H ⊆ (range n \ range p).powersetCard j)
    (hm : ∀ X ∈ G, X \ range p ∈ H) :
    mass w G ≤ H.card * inner w j (G.image fun X => X ∩ range p) := by
  have eq := rect_mass (G:=G.image fun X => X ∩ range p) (P:=range p) (i:=j) (H:=H)
    (by intro U hu; obtain ⟨X,_,rfl⟩ := mem_image.mp hu; exact inter_subset_right)
    (by
      intro R hr
      obtain ⟨h,e⟩ := mem_powersetCard.mp (hh hr)
      exact ⟨disjoint_left.mpr fun _ hx => (mem_sdiff.mp (h hx)).2,e⟩) w
  unfold inner
  rw [← eq]
  refine mass_mono hw (fun X hx => mem_image.mpr
    ⟨(X ∩ range p,X \ range p),mem_product.mpr ⟨mem_image_of_mem _ hx,hm X hx⟩,?_⟩)
  dsimp
  rw [union_comm,sdiff_union_inter]

lemma core_total (hw : ∀ k, 0 ≤ w k) (G : Fam) (j s q : ℕ) :
    inner w j (cores s q j G) ≤ total w (cut s q j) j := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hw _)
  intro U hu
  obtain ⟨X,_,rfl⟩ := mem_image.mp hu
  exact mem_powerset.mpr inter_subset_right

lemma fac {G : Fam} (hw : ∀ k, 0 ≤ w k) (hn : q < n) (hg : G ⊆ (range n).powerset)
    (fg : ∀ X ∈ G, First s q X i) :
    mass w G ≤ ((n-cut s q i).choose i:ℝ)*inner w i (cores s q i G) := by
  let p := cut s q i
  have ps : range p ⊆ range n := range_mono (by unfold p cut; omega)
  have le := rect_up hw hg (fun X hx => (fg X hx).2.1) (Subset.refl _) (by
    intro X hx
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (mem_powerset.mp (hg hx)) (Subset.refl _),
      (fg X hx).2.1⟩)
  rw [card_powersetCard,card_sdiff_of_subset ps,card_range,card_range] at le
  exact le

lemma home_mass {G : Fam} (hw : ∀ k, 0 ≤ w k) (hn : q < n) (hg : G ⊆ (range n).powerset)
    (fg : ∀ X ∈ G, First s q X i) :
    mass w G ≤ block w n (cut s q i) i := (fac hw hn hg fg).trans
      (mul_le_mul_of_nonneg_left (core_total hw ..) (Nat.cast_nonneg _))

lemma rare_class {G : Fam} (hs : 16 ≤ s) (hn : q < n) (hw : ∀ k, 0 ≤ w k)
    (hj : Good n s q j) (hi : i ≤ j) (hg : G ⊆ (range n).powerset) (fg : ∀ X ∈ G, First s q X j)
    (thin : ∀ X ∈ G, 2*tail X (cut s q i)+(j-i) ≤ 2*j) :
    mass w G ≤ (1/12:ℝ)^(j-i) * block w n (cut s q j) j := by
  let V := pool n s q j
  have lo : 1810*s*j ≤ V.card := by
    unfold V
    rw [pool_card hn hj.1]
    exact hj.2.trans (Nat.le_add_right ..)
  have e := event hs hn hj V (Subset.refl _) lo (j-i) (Nat.sub_le ..)
  rw [Nat.sub_sub_self hi] at e
  have cs : (V.powersetCard j).card = (n-cut s q j).choose j := by
    unfold V pool
    rw [card_powersetCard,card_sdiff_of_subset (range_mono (show cut s q j ≤ n by unfold cut; omega)),
      card_range,card_range]
  rw [cs] at e
  unfold block
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul e (core_total hw G j s q) (sum_nonneg fun _ _ => hw _) (by positivity))
  refine rect_up hw hg (fun X hx => (fg X hx).2.1) (filter_subset _ _) ?_
  intro X hx
  have t := (fg X hx).2.1
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset_sdiff
    (mem_powerset.mp (hg hx)) (Subset.refl _),t⟩,?_⟩
  have eq : (X \ range (cut s q j)) \ range (cut s q i) = X \ range (cut s q i) := by
    have le : cut s q j ≤ cut s q i := by rw [cut_diff hj.1 hi]; omega
    ext; simp only [mem_sdiff,mem_range]; grind
  have a := card_sdiff_add_card_inter (X \ range (cut s q j)) (range (cut s q i))
  rw [eq] at a
  have := thin X hx
  unfold tail at *
  omega

lemma miss (hs : 16 ≤ s) (hn : q < n) (hw : ∀ k, 0 ≤ w k)
    (hj : Good n s q j) (hi : i ≤ j) (hk : 2*k ≤ s)
    (light : Light s w (cut s q j) j)
    (ok : Ok n s q F) (down : Down F)
    (hy : Y ∈ F) (fy : First s q Y i) (out : j < tail Y (cut s q j)) (fit : Fit s q i j k Y) :
    (k:ℝ)*(4/5)*(3/4:ℝ)^(j-i)*block w n (cut s q j) j ≤ s*mass w (home n s q j \ F) := by
  obtain ⟨G,gu,low⟩ := rich_low hs hk hw light
  obtain ⟨H,hh,fat,fst⟩ := regular hs hn hj hi
  have le : cut s q j ≤ cut s q i := by rw [cut_diff hj.1 hi]; omega
  have dj (V) (hv : V ∈ H) : Disjoint V (range (cut s q j)) ∧ V.card = j := by
    obtain ⟨r,c⟩ := mem_powersetCard.mp (hh hv)
    exact ⟨disjoint_left.mpr (fun _ e z => (mem_sdiff.mp (r e)).2 (range_mono le z)),c⟩
  have sub : rect G H ⊆ home n s q j \ F := by
    intro X hx
    obtain ⟨⟨U,R⟩,e,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hr⟩ := mem_product.mp e
    obtain ⟨u,a⟩ := gu U hu
    obtain ⟨r,c⟩ := mem_powersetCard.mp (hh hr)
    have f := fst R hr U u
    have u' := u.trans (range_mono (show cut s q j ≤ n by unfold cut; omega))
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset u' (r.trans sdiff_subset)),f.2.1.le⟩,excluded ok down (by omega)
        hy fy out fit u a r c f le⟩
  have h := mass_mono hw sub
  rw [rect_mass (fun U hu => (gu U hu).1) dj] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  unfold block
  have nn := total_nn hw (cut s q j) j
  have a := mul_le_mul fat low (mul_nonneg (Nat.cast_nonneg _) nn) (Nat.cast_nonneg _)
  unfold inner at a
  convert a using 1 <;> ring



variable {M : ℝ} {G H : Fam}
def Pre (n s q : ℕ) (w : ℕ → ℝ) (M : ℝ) :=
  16 ≤ s ∧ q < n ∧ (∀ k, 0 ≤ w k) ∧ (∀ i, Good n s q i → Light s w (cut s q i) i) ∧
  (∀ i, s*i ≤ q → block w n (cut s q i) i ≤ M) ∧ 0 ≤ M

def Slice (s q : ℕ) (F : Fam) (i : ℕ) (G : Fam) :=
  ∀ X ∈ G, X ∈ F ∧ First s q X i

lemma Slice.sub (g : Slice s q F i G) (ok : Ok n s q F) : G ⊆ (range n).powerset :=
  fun X hx => ok.1 (g X hx).1

lemma Slice.fst (g : Slice s q F i G) : ∀ X ∈ G, First s q X i := fun X hx => (g X hx).2

def Narrow (s q i h : ℕ) (G : Fam) :=
  ∀ U ∈ cores s q i G, U ⊆ range (cut s q i) ∧ Sparse s (cut s q i) h U

lemma narrow_of (ok : Ok n s q F) (down : Down F) (g : Slice s q F i G)
    (hy : Y ∈ F) (fy : First s q Y j) (ex : i+h ≤ tail Y (cut s q i)) (ij : i ≤ j) :
    Narrow s q i h G := by
  intro U hu
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hu
  exact ⟨inter_subset_right,sparse ok down (g X hx).1 hy (g X hx).2 fy ex ij⟩

lemma narrow_mass (pre : Pre n s q w M) (ok : Ok n s q F) (g : Slice s q F i G)
    (gi : Good n s q i) (ng : Narrow s q i h G) :
    mass w G ≤ 2*(1/2800:ℝ)^h*M := by
  obtain ⟨hs,hn,hw,lt,up,_⟩ := pre
  have a := sparse_bound hs hw (lt i gi) _ ng
  refine (fac hw hn (g.sub ok) g.fst).trans ((mul_le_mul_of_nonneg_left a (by positivity)).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (up i gi.1) (by positivity)

def halfUp (d : ℕ) := (d+1)/2

lemma pair (pre : Pre n s q w M) (ok : Ok n s q F) (down : Down F)
    (g : Slice s q F i G) (f : Slice s q F j H) (gj : Good n s q j) (ij : i < j)
    (heavy : (1/12:ℝ)^(j-i)*M < mass w H) :
    Narrow s q i (halfUp (j-i)) G := by
  obtain ⟨hs,hn,hw,_,up,_⟩ := pre
  by_contra no
  apply heavy.not_ge
  refine le_trans (rare_class hs hn hw gj ij.le (f.sub ok) f.fst ?_)
    (mul_le_mul_of_nonneg_left (up j gj.1) (by positivity))
  intro Y hy
  by_contra! z
  have v : i+halfUp (j-i) ≤ tail Y (cut s q i) := by unfold halfUp; omega
  exact no (narrow_of ok down g (f Y hy).1 (f Y hy).2 v ij.le)

lemma half_bound (d : ℕ) (_hd : 1 ≤ d) : (1/2800:ℝ)^halfUp d ≤ (1/50:ℝ)^d := by
  have h : d ≤ 2*halfUp d := by unfold halfUp; omega
  apply le_trans _ (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma narrow_decay (pre : Pre n s q w M) (ok : Ok n s q F) (g : Slice s q F i G)
    (gi : Good n s q i) (ij : i < j) (ng : Narrow s q i (halfUp (j-i)) G) :
    mass w G ≤ (1/25:ℝ)^(j-i)*M := by
  apply (narrow_mass pre ok g gi ng).trans
  have hp : 1 ≤ j-i := by omega
  apply mul_le_mul_of_nonneg_right _ pre.2.2.2.2.2
  rw [show (1/25:ℝ) = 2*(1/50) by norm_num,mul_pow]
  exact mul_le_mul (by simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hp)
    (half_bound _ hp) (by positivity) (by positivity)

lemma scaled (pre : Pre n s q w M) (ok : Ok n s q F) (g : Slice s q F i G)
    (gi : Good n s q i) (ij : i < j) (ng : Narrow s q i (halfUp (j-i)) G)
    (kp : 1 ≤ k) (bound : s ≤ 3*k ∨ ∀ Y ∈ G, ∃ x ∈ window s q i j k, x ∈ Y ∩ range (cut s q i)) :
    s*mass w G ≤ 20*k*(↑(j-i):ℝ)*(1/2800:ℝ)^halfUp (j-i)*M := by
  have b := narrow_mass pre ok g gi ng
  obtain ⟨hs,hn,hw,lt,up,pm⟩ := pre
  have dp : (1:ℝ) ≤ ↑(j-i) := by exact_mod_cast (show 1 ≤ j-i by omega)
  rcases bound with le|le
  · apply (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) s)).trans
    rw [← mul_assoc,← mul_assoc]
    have ss : (s:ℝ) ≤ 3*k := by exact_mod_cast le
    have a : (s:ℝ)*2 ≤ 20*k*↑(j-i) := by
      nlinarith [mul_le_mul_of_nonneg_left dp (Nat.cast_nonneg (α:=ℝ) k)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity)) pm
  have ds : (window s q i j k).card = 2*k*(j-i) := by
    rw [window,card_sdiff_of_subset (range_mono (Nat.le_add_right ..)),card_range,card_range]
    omega
  have h := pointed hs (show 1 ≤ halfUp (j-i) by unfold halfUp; omega) hw (lt i gi)
    (window s q i j k) (cores s q i G) (by
      intro U hu
      obtain ⟨a,c⟩ := ng U hu
      refine ⟨a,c,?_⟩
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hu
      exact le Y hy)
  rw [ds,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h
  have a := fac hw hn (g.sub ok) g.fst
  apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) s)).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (up i gi.1) (by positivity))
  unfold block
  exact le_of_eq (by ring)



noncomputable def toll (d : ℕ) : ℝ := if d = 1 then 1/12 else 75*(4/75)^d

lemma toll_nn (d : ℕ) : 0 ≤ toll d := by unfold toll; split <;> positivity

lemma toll_sum (T : Row) (h : ∀ i ∈ T, 1 ≤ i) : ∑ i ∈ T, toll i ≤ 8/25 := by
  have a : ∑ i ∈ T.erase 1, toll i ≤ 16/71 := by
    have b := geom_pos (r:=(4/75:ℝ)) (by norm_num) (by norm_num) (T.erase 1) 2 (by
      intro i hi
      obtain ⟨ne,t⟩ := mem_erase.mp hi
      have := h i t
      omega)
    calc
      _ = ∑ i ∈ T.erase 1, 75*(4/75:ℝ)^i :=
        sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
      _ ≤ _ := by rw [← mul_sum]; linarith
  by_cases e : 1 ∈ T
  · rw [← add_sum_erase _ _ e,show toll 1=1/12 by simp [toll]]
    linarith
  rw [erase_eq_of_notMem e] at a
  linarith

lemma toll_le (d : ℕ) (hd : 1 ≤ d) :
    120*(d:ℝ)*(1/2800:ℝ)^halfUp d ≤ toll d*(4/5)*(3/4)^d := by
  by_cases h : d = 1
  · subst d; norm_num [toll,halfUp]
  have e : 2*(d:ℝ) ≤ 2^d := by
    have a := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) (d-1)
    rw [Nat.cast_sub hd,Nat.cast_one,mul_one,one_add_one_eq_two] at a
    conv_rhs => rw [← Nat.sub_add_cancel hd,pow_succ]
    linarith
  rw [toll,ite_eq_right h]
  calc
    _ ≤ 60*2^d*(1/50:ℝ)^d := mul_le_mul (by linarith) (half_bound _ hd) (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc,← mul_pow,show (2:ℝ)*(1/50)=4/75*(3/4) by norm_num,mul_pow]; ring

lemma charge (pre : Pre n s q w M) (ok : Ok n s q F) (down : Down F)
    (g : Slice s q F i G) (gi : Good n s q i) (gj : Good n s q j) (ij : i < j)
    (ng : Narrow s q i (halfUp (j-i)) G) (big : M ≤ 6*block w n (cut s q j) j) :
    mass w (G \ home n s q j) ≤ toll (j-i)*mass w (home n s q j \ F) := by
  let A := G \ home n s q j
  by_cases z : A.Nonempty
  case neg =>
    have e : G \ home n s q j = ∅ := not_nonempty_iff_eq_empty.mp z
    rw [e,show mass w ∅=0 by simp [mass]]
    exact mul_nonneg (toll_nn _) (mn pre.2.2.1 _)
  have ga : Slice s q F i A := fun X hx => g X (mem_sdiff.mp hx).1
  have out (X) (hx : X ∈ A) : First s q X i ∧ j < tail X (cut s q j) :=
    ⟨(ga X hx).2,lt_of_not_ge fun e => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨ga.sub ok hx,e⟩)⟩
  obtain ⟨k,kp,ks,⟨Y,hy,ft⟩,bn⟩ := fit_exists pre.1 gj.1 A z out
  have nar : Narrow s q i (halfUp (j-i)) A := fun U hu => ng U (image_mono _ (show A ⊆ G from sdiff_subset) hu)
  have sc := scaled pre ok ga gi ij nar kp bn
  obtain ⟨hs,hn,hw,lt,_,pm⟩ := pre
  have mi := miss hs hn hw gj ij.le ks (lt _ gj) ok down (ga Y hy).1 (out Y hy).1 (out Y hy).2 ft
  have nn : 0 ≤ block w n (cut s q j) j := mul_nonneg (Nat.cast_nonneg _) (total_nn hw ..)
  have b := mul_le_mul_of_nonneg_right (toll_le (j-i) (by omega))
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) nn)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < s by exact_mod_cast (show 0 < s by omega))
  apply sc.trans
  apply (mul_le_mul_of_nonneg_left big (by positivity)).trans
  rw [mul_left_comm (s:ℝ)]
  apply le_trans _ (mul_le_mul_of_nonneg_left mi (toll_nn _))
  linarith only [b]



lemma sum_cost {T : Row} {a : ℕ → ℝ} {C : ℝ} (hM : 0 ≤ M) (d : ℕ → ℕ)
    (hd : ∀ i ∈ T, 1 ≤ d i) (inj : Set.InjOn d ↑T)
    (f : ℕ → ℝ) (b : ∀ i ∈ T, a i ≤ f (d i)*M)
    (bd : ∀ B : Row, (∀ i ∈ B, 1 ≤ i) → ∑ i ∈ B, f i ≤ C) :
    ∑ i ∈ T, a i ≤ C*M := by
  have e := bd (T.image d) (by
    intro y hy
    obtain ⟨i,h,rfl⟩ := mem_image.mp hy
    exact hd i h)
  rw [sum_image inj] at e
  apply (sum_le_sum b).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right e hM

lemma sum_geometric {T : Row} {a : ℕ → ℝ} {r C : ℝ} (hM : 0 ≤ M) (d : ℕ → ℕ)
    (hd : ∀ i ∈ T, 1 ≤ d i) (inj : Set.InjOn d ↑T) (hr : 0 ≤ r) (h1 : r < 1)
    (cr : r*(1/(1-r)) ≤ C) (b : ∀ i ∈ T, a i ≤ r^(d i)*M) :
    ∑ i ∈ T, a i ≤ C*M :=
  sum_cost hM d hd inj (fun n => r^n) b (fun B hb =>
    (geom_pos hr h1 B 1 hb).trans (by rwa [pow_one]))

lemma bad_all (pre : Pre n s q w M) (ok : Ok n s q F) (B : ℕ → Fam)
    (g : ∀ i, Slice s q F i (B i)) (D : Row) (dh : ∀ i ∈ D, s*i ≤ q ∧ ¬Good n s q i) :
    ∑ i ∈ D, mass w (B i) ≤ (1/9)*M := by
  classical
  obtain ⟨hs,hn,hw,lt,up,pm⟩ := pre
  let t := (n-q)/(1810*s)
  have p : 0 < 1810*s := by omega
  have st (i) (hi : i ∈ D) : t < i := by
    obtain ⟨l,h⟩ := dh i hi
    apply (Nat.div_lt_iff_lt_mul p).mpr
    rw [Nat.mul_comm]
    exact lt_of_not_ge (fun e => h ⟨l,e⟩)
  refine sum_geometric pm (fun i => i-t) (by intro i hi; have := st i hi; omega)
    (by intro i hi j hj e; have := st i hi; have := st j hj; dsimp at e; omega)
    (r:=1/10) (by norm_num) (by norm_num) (by norm_num) ?_
  intro i hi
  have k := st i hi
  have si := (dh i hi).1
  have ts := (Nat.mul_le_mul_left s k.le).trans si
  have low : 1810*s*t ≤ n-q := Nat.mul_div_le ..
  have ne : n-q < 1810*s*(t+1) := by
    rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  have e : t+(i-t)=i := Nat.add_sub_of_le k.le
  have a := bad_decay (d:=i-t) hs hn ts (by rwa [e]) ne hw (lt _ ⟨ts,low⟩)
  rw [e] at a
  exact (home_mass hw hn ((g i).sub ok) (g i).fst).trans
    (a.trans (mul_le_mul_of_nonneg_left (up t ts) (by positivity)))

lemma peak_pair (pre : Pre n s q w M) (ok : Ok n s q F) (down : Down F)
    (g : Slice s q F i G) (f : Slice s q F j H) (gi : Good n s q i) (gj : Good n s q j) (ij : i < j) :
    mass w G ≤ (1/12:ℝ)^(j-i)*M ∨ mass w H ≤ (1/12:ℝ)^(j-i)*M := by
  by_cases y : mass w H ≤ (1/12:ℝ)^(j-i)*M
  · exact Or.inr y
  left
  exact (narrow_decay pre ok g gi ij (pair pre ok down g f gj ij (lt_of_not_ge y))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) pre.2.2.2.2.2)

lemma peak (pre : Pre n s q w M) (ok : Ok n s q F) (down : Down F)
    (B : ℕ → Fam) (g : ∀ i, Slice s q F i (B i)) (T : Row)
    (gu : ∀ i ∈ T, Good n s q i) (hj : j ∈ T) (maxi : ∀ i ∈ T, mass w (B i) ≤ mass w (B j))
    (many : 8*M/25 < ∑ i ∈ T, mass w (B i) + (1/9)*M) :
    M < 6 * mass w (B j) ∧
    ∀ i ∈ T, i < j → Narrow s q i (halfUp (j-i)) (B i) := by
  obtain ⟨hs,hn,hw,lt,up,pm⟩ := pre
  let L := (T.erase j).filter fun i => i < j
  let R := (T.erase j).filter fun i => ¬ i < j
  have l (i) (hi : i ∈ L) : i ∈ T ∧ i < j :=
    ⟨(mem_erase.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩
  have r (i) (hi : i ∈ R) : i ∈ T ∧ j < i := by
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨c,d⟩ := mem_erase.mp a
    exact ⟨d,by omega⟩
  have add : 8*M/25 < mass w (B j) + ((∑ i ∈ L, mass w (B i)) +
      ∑ i ∈ R, mass w (B i)) + (1/9)*M := by
    unfold L R
    rw [sum_filter_add_sum_filter_not,add_sum_erase T (fun i => mass w (B i)) hj]
    exact many
  have al : ∑ i ∈ L, mass w (B i) ≤ (1/11)*M := by
    refine sum_geometric pm (fun i => j-i) (by intro i hi; have := l i hi; omega)
      (by intro i hi k hk e; have := l i hi; have := l k hk; dsimp at e; omega)
      (r:=1/12) (by norm_num) (by norm_num) (by norm_num) ?_
    intro i hi
    obtain ⟨a,b⟩ := l i hi
    exact (peak_pair ⟨hs,hn,hw,lt,up,pm⟩ ok down (g i) (g j) (gu i a) (gu j hj) b).elim
      id (fun e => (maxi i a).trans e)
  have ar : ∑ i ∈ R, mass w (B i) ≤ (1/11)*M := by
    refine sum_geometric pm (fun i => i-j) (by intro i hi; have := r i hi; omega)
      (by intro i hi k hk e; have := r i hi; have := r k hk; dsimp at e; omega)
      (r:=1/12) (by norm_num) (by norm_num) (by norm_num) ?_
    intro i hi
    obtain ⟨a,b⟩ := r i hi
    exact (peak_pair ⟨hs,hn,hw,lt,up,pm⟩ ok down (g j) (g i) (gu j hj) (gu i a) b).elim
      (fun e => (maxi i a).trans e) id
  have heavy : (1/100)*M < mass w (B j) := by linarith only [al,ar,add,pm]
  have pp : Pre n s q w M := ⟨hs,hn,hw,lt,up,pm⟩
  have zero (i) (hi : i ∈ T) (ji : j < i) : B i = ∅ := by
    by_contra ne
    obtain ⟨Y,h⟩ := nonempty_iff_ne_empty.mpr ne
    have fy := (g i Y h).2
    have ng := narrow_of (h:=1) ok down (g j) (g i Y h).1 fy (before fy ji (by omega) : j+1 ≤ _) ji.le
    have le := narrow_mass pp ok (g j) (gu j hj) ng
    linarith only [le,heavy,pm]
  have z : ∑ i ∈ R, mass w (B i) = 0 := sum_eq_zero fun i hi => by
    rw [zero i (r i hi).1 (r i hi).2]; simp [mass]
  have nar (i) (hi : i ∈ T) (ij : i < j) : Narrow s q i (halfUp (j-i)) (B i) := by
    by_cases d : j-i = 1
    · have ex : (B j).Nonempty := by
        by_contra ne
        rw [not_nonempty_iff_eq_empty.mp ne,show mass w ∅=0 by simp [mass]] at heavy
        linarith
      obtain ⟨Y,hy⟩ := ex
      have fy := (g j Y hy).2
      rw [d,show halfUp 1=1 by decide]
      exact narrow_of ok down (g i) (g j Y hy).1 fy (before fy ij (by omega)) ij.le
    apply pair pp ok down (g i) (g j) (gu j hj) ij
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ pm) heavy
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 2 ≤ j-i by omega)).trans (by norm_num)
  have better : ∑ i ∈ L, mass w (B i) ≤ (1/24)*M := by
    refine sum_geometric pm (fun i => j-i) (by intro i hi; have := l i hi; omega)
      (by intro i hi k hk e; have := l i hi; have := l k hk; dsimp at e; omega)
      (r:=1/25) (by norm_num) (by norm_num) (by norm_num) ?_
    exact fun i hi => narrow_decay pp ok (g i) (gu i (l i hi).1) (l i hi).2 (nar i (l i hi).1 (l i hi).2)
  exact ⟨by linarith only [add,z,better,pm],nar⟩



lemma make_pre (hs : 16 ≤ s) (hn : q < n) (hw : ∀ k, 0 ≤ w k)
    (light : ∀ i, Good n s q i → Light s w (cut s q i) i)
    (best : ∀ i, s*i ≤ q → mass w (home n s q i) ≤ M) : Pre n s q w M := by
  refine ⟨hs,hn,hw,light,fun i hi => ?_,(mn hw _).trans (best 0 (by simp))⟩
  exact (rect_le hw (cut s q i) n i (by unfold cut; omega)).trans (best i hi)

lemma shifted (pre : Pre n s q w M)
    (best : ∀ i, s*i ≤ q → mass w (home n s q i) ≤ M) : Stable n s q w M := by
  classical
  intro F ok down
  have hs := pre.1
  have hn := pre.2.1
  have hw := pre.2.2.1
  have z : Good n s q 0 := by simp [Good]
  by_cases low : mass w F ≤ 8*M/25
  · refine ⟨0,z,?_⟩
    have a := mass_mono hw (show F \ home n s q 0 ⊆ F from sdiff_subset)
    change 17*mass w (F \ home n s q 0) ≤ _
    linarith
  let I := (range (q+1)).filter fun i => s*i ≤ q
  let T := I.filter (Good n s q)
  let D := I.filter fun i => ¬Good n s q i
  let B (i : ℕ) := F.filter fun X => First s q X i
  have g (i) : Slice s q F i (B i) := fun _ h => mem_filter.mp h
  have gt (i) (hi : i ∈ T) := (mem_filter.mp hi).2
  have cl (X) (hx : X ∈ F) : ∃ i ∈ I, X ∈ B i := by
    obtain ⟨i,h⟩ := first_exists ok down hx
    have e := Nat.mul_le_mul_right i (show 1 ≤ s by omega)
    have := h.1
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),h.1⟩,mem_filter.mpr ⟨hx,h⟩⟩
  have sum : mass w F ≤ ∑ i ∈ I, mass w (B i) := cover_sum (W:=fun X : Row => w X.card) (fun X => hw X.card) B cl
  have bad := bad_all pre ok B g D (fun i hi =>
    ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩)
  have many : 8*M/25 < (∑ i ∈ T, mass w (B i)) + (1/9)*M := by
    have add : (∑ i ∈ T, mass w (B i)) + ∑ i ∈ D, mass w (B i) = ∑ i ∈ I, mass w (B i) :=
      sum_filter_add_sum_filter_not ..
    linarith only [low,sum,bad,add]
  have nz : T.Nonempty := ⟨0,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),z.1⟩,z⟩⟩
  obtain ⟨j,hj,maxi⟩ := exists_max_image T (fun i => mass w (B i)) nz
  obtain ⟨big,nar⟩ := peak pre ok down B g T gt hj maxi many
  have bj := big.le.trans (mul_le_mul_of_nonneg_left (home_mass hw hn ((g j).sub ok) (g j).fst)
    (show (0:ℝ) ≤ 6 by norm_num))
  have gz : ∀ i ∈ I, j < i → B i = ∅ := by
    intro i _hi ji
    by_contra ne
    obtain ⟨Y,hy⟩ := nonempty_iff_ne_empty.mpr ne
    have fy := (g i Y hy).2
    have tr := narrow_of (h:=1) ok down (g j) (g i Y hy).1 fy (before fy ji (by omega)) ji.le
    have le := narrow_mass pre ok (g j) (gt j hj) tr
    linarith only [big,le,pre.2.2.2.2.2]
  let C := home n s q j
  let L := T.filter fun i => i < j
  have cov : mass w (F \ C) ≤ ∑ i ∈ L, mass w (B i \ C) := by
    apply cover_sum (W:=fun X : Row => w X.card) (fun X => hw X.card) (fun i => B i \ C)
    intro X hx
    obtain ⟨xf,xc⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi,hh⟩ := cl X xf
    have ij : i < j := by
      rcases lt_trichotomy i j with t|rfl|t
      · exact t
      · exact False.elim (xc (mem_filter.mpr ⟨ok.1 xf,(g i X hh).2.2.1.le⟩))
      rw [gz i hi t] at hh
      simp at hh
    have gi : Good n s q i := ⟨(g i X hh).2.1,
      (Nat.mul_le_mul_left _ ij.le).trans (gt j hj).2⟩
    exact ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,gi⟩,ij⟩,mem_sdiff.mpr ⟨hh,xc⟩⟩
  have l (i) (hi : i ∈ L) := (mem_filter.mp hi).2
  have fin : mass w (F \ C) ≤ 8/25*mass w (C \ F) := by
    refine cov.trans (sum_cost (mn hw (C \ F)) (fun i => j-i)
      (by intro i hi; have := l i hi; omega)
      (by intro i hi k hk e; have := l i hi; have := l k hk; dsimp at e; omega)
      toll ?_ toll_sum)
    intro i hi
    obtain ⟨ti,ij⟩ := mem_filter.mp hi
    exact charge pre ok down (g i) (gt i ti) (gt j hj) ij (nar i ti ij) bj
  rw [missing_identity w C F] at fin
  have bd : mass w C ≤ M := best j (gt j hj).1
  refine ⟨j,gt j hj,?_⟩
  change 17*mass w (F \ C) ≤ _
  linarith only [fin,bd]


lemma recover (hs : 3 ≤ s) (hn : q < n) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (M : ℝ)
    (best : ∀ j, s*j ≤ q → mass w (model n j (range (q-s*j))) ≤ M)
    (stable : Stable n s q w M) (F : Fam) (hf : Ok n s q F)
    (test : ∀ j, Good n s q j → let p := q-s*j
      ∃ (T : Finset ℕ) (a : ℕ → ℕ), (∀ r ∈ T, 1 ≤ a r ∧ a r ≤ r ∧ r ≤ p ∧ p ≤ r+(s-2)*a r) ∧
      25*(M-mass w F) < 17*(M - mass w (model n j (range p)) + ∑ r ∈ T,
        w (r+j) * (price n s p j (a r) r : ℝ))) :
    Certified n s q w M F := by
  let tests (G : Fam) := ∀ j, Good n s q j → let p := q-s*j
      ∃ (T : Finset ℕ) (a : ℕ → ℕ), (∀ r ∈ T, 1 ≤ a r ∧ a r ≤ r ∧ r ≤ p ∧ p ≤ r+(s-2)*a r) ∧
      25*(M-mass w G) < 17*(M - mass w (model n j (range p)) + ∑ r ∈ T,
        w (r+j) * (price n s p j (a r) r : ℝ))
  refine induction_down (fun G => tests G → Certified n s q w M G) ?_ ?_ hf test
  · intro G hg down tg
    obtain ⟨j,hj,le⟩ := stable G hg down
    let P := range (q-s*j)
    have len : P.card = q-s*j := card_range _
    have sub : P ⊆ range n := range_mono (by omega)
    have eq : P.card+s*j=q := by rw [len,Nat.sub_add_cancel hj.1]
    have h : Ok n s (P.card+s*j) G := eq.symm ▸ hg
    obtain ⟨T,a,bnd,strict⟩ := tg j hj
    obtain ⟨r,hr,size,contain,_,_⟩ := aggregate hs sub h.1 h.2 w hw M le T a
      (by rw [len]; exact bnd) (by rw [len]; exact strict)
    have b : 1 ≤ a r ∧ a r ≤ r ∧ r ≤ P.card ∧ P.card ≤ r+(s-2)*a r := by
      rw [len]; exact bnd r hr
    exact ⟨j,hj,P,sub,len,best j hj.1,contain,r,a r,b.1,b.2.1,b.2.2.1,b.2.2.2,size⟩
  intro G u v hg hu hv _ ih tg
  have eq : mass w (shift u v G) = mass w G := sum_shift u v G w
  have htg : tests (shift u v G) := by unfold tests; rw [eq]; exact tg
  obtain ⟨j,hj,P,sub,len,bd,inc,r,a,ha,har,hr,hp,loss⟩ := ih htg
  have h : Ok n s (P.card+s*j) G := by rw [len,Nat.sub_add_cancel hj.1]; exact hg
  obtain ⟨Q,hq,cq,mq,good,cnt⟩ := lift_cert hs hu hv h sub ha har hr hp inc loss w
  refine ⟨j,hj,Q,hq,cq.trans len,mq.le.trans bd,good,r,a,ha,har,?_,?_,?_⟩ <;> rwa [cq]

lemma package_result (hs : 3 ≤ s) (hn : q < n) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (M : ℝ)
    (best : ∀ j, s*j ≤ q → mass w (model n j (range (q-s*j))) ≤ M)
    (stable : Stable n s q w M) (F : Fam) (hf : Ok n s q F) :
    (Down F → ∃ j, Good n s q j ∧ 17*mass w (F \ model n j (range (q-s*j))) ≤ 8*(M-mass w F) ∧
      17*(mass w (F \ model n j (range (q-s*j))) + mass w (model n j (range (q-s*j)) \ F))
        ≤ 33*(M-mass w F)) ∧
    ((∀ j, Good n s q j → let p := q-s*j
      ∃ (T : Finset ℕ) (a : ℕ → ℕ), (∀ r ∈ T, 1 ≤ a r ∧ a r ≤ r ∧ r ≤ p ∧ p ≤ r+(s-2)*a r) ∧
      25*(M-mass w F) < 17*(M - mass w (model n j (range p)) + ∑ r ∈ T,
        w (r+j) * (price n s p j (a r) r : ℝ))) →
      ∃ j, Good n s q j ∧ ∃! Q, Q ⊆ range n ∧ Q.card = q-s*j ∧ F ⊆ model n j Q ∧
        mass w (model n j Q \ F) ≤ M-mass w F) := by
  constructor
  · intro down
    obtain ⟨j,hj,out⟩ := stable F hf down
    exact ⟨j,hj,out,symmetry w M _ F (best j hj.1) out⟩
  intro test
  obtain ⟨j,hj,P,sub,len,bd,inc,r,a,ha,har,hr,hp,loss⟩ :=
    recover hs hn w hw M best stable F hf test
  have h : Ok n s (P.card+s*j) F := by rw [len,Nat.sub_add_cancel hj.1]; exact hf
  have unique := (second sub hs ha har hr hp h.1 h.2 loss).2.2
  refine ⟨j,hj,P,⟨sub,len,inc,?_⟩,?_⟩
  · rw [missing_identity,sdiff_eq_empty_iff_subset.mpr inc]
    have zero : mass w ∅ = 0 := by simp [mass]
    rw [zero,add_zero]
    linarith only [bd]
  intro Q hQ
  exact (unique Q hQ.1 (hQ.2.1.trans len.symm) hQ.2.2.1).symm

end BlendedCore



open BlendedCore Finset

theorem Conjectures.ArxivProblems.BlendedCoreThreshold : (by
  classical
  exact ∀ (n s q : ℕ), 16 ≤ s → q < n →
    let pick := fun (F : Finset (Finset ℕ)) (D : Finset ℕ → Prop) => F.filter D
    let U := (Finset.range n).powerset
    let ok := fun F : Finset (Finset ℕ) => F ⊆ U ∧
      ∀ X : Fin s → Finset ℕ, (∀ i, X i ∈ F) → (Finset.univ.biUnion X).card ≤ q
    let B := fun (P : Finset ℕ) (j : ℕ) => pick U (fun X => (X \ P).card ≤ j)
    let C := fun j : ℕ => B (Finset.range (q-s*j)) j
    let down := fun F : Finset (Finset ℕ) => ∀ ⦃X⦄, X ∈ F → ∀ ⦃Y : Finset ℕ⦄,
      (Y.card = X.card ∧ ∀ a, (Y \ Finset.range a).card ≤ (X \ Finset.range a).card) → Y ∈ F
    ∀ w : ℕ → ℝ, (∀ a, 0 ≤ w a) →
    let u := fun (p j : ℕ) => ∑ X ∈ (Finset.range p).powerset, w (X.card+j)
    ((∀ k, 0 < w k → 16*q ≤ s*k) ∨
      (∀ j, s*j ≤ q → 1810*s*j ≤ n-q →
        ∀ v ≤ q-s*j, u (q-s*j-v) j ≤ (1-16/(s : ℝ))^v * u (q-s*j) j)) →
    let m := fun F : Finset (Finset ℕ) => ∑ X ∈ F, w X.card
    ∀ F, ok F → ∀ M : ℝ, (∃ t, s*t ≤ q ∧ m (C t) = M) →
    (∀ t, s*t ≤ q → m (C t) ≤ M) →
    let good := fun j => s*j ≤ q ∧ 1810*s*j ≤ n-q
    let gap := M - m F
    (down F → ∃ j, good j ∧ 17*m (F \ C j) ≤ 8*gap ∧
      17*(m (F \ C j) + m (C j \ F)) ≤ 33*gap) ∧
    ((∀ j, good j → let p := q-s*j
      ∃ (T : Finset ℕ) (a : ℕ → ℕ), (∀ r ∈ T, 1 ≤ a r ∧ a r ≤ r ∧ r ≤ p ∧ p ≤ r+(s-2)*a r) ∧
      25*gap < 17*(M - m (C j) + ∑ r ∈ T, w (r+j) *
        (((p-a r).choose (r-a r) * (n-p-((s-1)*j+1)).choose j : ℕ) : ℝ))) →
      ∃ j, good j ∧ ∃! Q, Q ⊆ Finset.range n ∧ Q.card = q-s*j ∧ F ⊆ B Q j ∧
        m (B Q j \ F) ≤ gap)) := by
  classical
  intro n s q hs hn pick U ok B C down w hw u h m F hf M _ best good gap
  have light : ∀ i, Good n s q i → Light s w (cut s q i) i := by
    intro i hi
    rcases h with h|h
    · exact light_of_support hs hw h hi.1
    · exact h i hi.1 hi.2
  have eqB (P : Finset ℕ) (j : ℕ) : B P j = model n j P := by
    ext X
    simp only [B,pick,U,model,mem_filter]
  simp only [C,eqB] at best ⊢
  have pre := make_pre hs hn hw light (M:=M) best
  exact package_result (by omega) hn w hw M best (shifted pre best) F hf
