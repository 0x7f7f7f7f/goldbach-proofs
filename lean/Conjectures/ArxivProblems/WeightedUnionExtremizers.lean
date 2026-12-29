import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
abbrev Row := Finset ℕ
abbrev Fam := Finset Row
def space (n : ℕ) := (range n).powerset
def Good (n s q : ℕ) (F : Fam) :=
  F ⊆ space n ∧ ∀ X : Fin s → Row, (∀ i, X i ∈ F) → (univ.biUnion X).card ≤ q
def ball (n : ℕ) (P : Row) (j : ℕ) := (space n).filter fun X => (X \ P).card ≤ j
def model (n s q j : ℕ) := ball n (range (q-s*j)) j
def layer (F : Fam) (k : ℕ) := F.filter fun X => X.card = k
def tail (X : Row) (a : ℕ) := (X \ range a).card
def closedLeft (F : Fam) := ∀ X ∈ F, ∀ a b : ℕ, a < b → b ∈ X → a ∉ X →
  insert a (X.erase b) ∈ F
def join (H : Fam) : Row := H.biUnion id

variable {n s q a b j k : ℕ} {X Y P : Row} {F H : Fam}

theorem mem_ball : X ∈ ball n P j ↔ X ⊆ range n ∧ (X \ P).card ≤ j := by
  simp [ball,space]

theorem mem_layer : X ∈ layer F k ↔ X ∈ F ∧ X.card = k := mem_filter

theorem mem_join : a ∈ join H ↔ ∃ X ∈ H, a ∈ X := by simp [join]

theorem good_ball (hp : P.card + s*j ≤ q) : Good n s q (ball n P j) := by
  refine ⟨filter_subset _ _,fun X hx => ?_⟩
  have hu : univ.biUnion X ⊆ P ∪ univ.biUnion (fun i => X i \ P) := by
    intro a ha
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
    by_cases hv : a ∈ P
    · exact mem_union_left _ hv
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨h,hv⟩⟩)
  apply (card_le_card hu).trans
  refine (card_union_le _ _).trans ((Nat.add_le_add_left ?_ _).trans hp)
  refine card_biUnion_le.trans ?_
  simpa using (sum_le_sum (s := univ) fun i _ => (mem_ball.mp (hx i)).2)

theorem good_model (hj : s*j ≤ q) : Good n s q (model n s q j) :=
  good_ball (by rw [card_range];omega)

theorem Good.row (hf : Good n s q F) (hx : X ∈ F) : X ⊆ range n :=
  mem_powerset.mp (hf.1 hx)

theorem Good.cover (hf : Good n s q F) (hh : H ⊆ F) (hs : H.card ≤ s) :
    (join H).card ≤ q := by
  by_cases h : H.Nonempty
  · obtain ⟨x,hx⟩ := h
    let e := Fintype.equivFin (↥H)
    let f := fun i : Fin s => if hi : i.val < Fintype.card (↥H) then
        (e.symm ⟨i.val,hi⟩).val else x
    have hmem (i) : f i ∈ H := by unfold f; split; exact Subtype.property _; exact hx
    apply le_trans _ (hf.2 f fun i => hh (hmem i))
    apply card_le_card
    intro a ha
    obtain ⟨Y,hY,h⟩ := mem_join.mp ha
    let u := e ⟨Y,hY⟩
    have hle : Fintype.card (↥H) ≤ s := by simpa using hs
    refine mem_biUnion.mpr ⟨⟨u.val,u.isLt.trans_le hle⟩,mem_univ _,?_⟩
    have he : f ⟨u.val,u.isLt.trans_le hle⟩ = Y := by
      unfold f
      rw [dite_eq_left u.isLt]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨Y,hY⟩)
    rwa [he]
  · simp [join,not_nonempty_iff_eq_empty.mp h]

theorem union_bound {A B : Row} (h : B.card ≤ j) : (A ∪ B).card ≤ A.card + j :=
  (card_union_le _ _).trans (by omega)

theorem tail_add (X : Row) (a : ℕ) :
    tail X a + (X ∩ range a).card = X.card := card_sdiff_add_card_inter _ _

theorem subset_of_tail (h : ∀ t, tail Y t ≤ tail X t) (ha : a ∈ Y) (hn : a ∉ X) :
    ∃ b ∈ X, a < b ∧ b ∉ Y := by
  by_contra! hh
  have hs : X \ range a ⊆ (Y \ range a).erase a := by
    intro b hb
    obtain ⟨hx,ht⟩ := mem_sdiff.mp hb
    have hne : b ≠ a := by rintro rfl; contradiction
    exact mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hh _ hx (lt_of_le_of_ne
      (le_of_not_gt (mt mem_range.mpr ht)) hne.symm),ht⟩⟩
  have hl := (card_le_card hs).trans_lt (card_erase_lt_of_mem (mem_sdiff.mpr
    ⟨ha,by simp⟩))
  exact hl.not_ge (h a)

theorem extend_left (hf : closedLeft F) (hx : X ∈ F) (h : ∀ t, tail Y t ≤ tail X t) :
    ∃ Z ∈ F, Y ⊆ Z ∧ Z.card = X.card := by
  induction hm : (Y \ X).card using Nat.strong_induction_on generalizing X with
  | ind m ih =>
    by_cases hy : Y ⊆ X
    · exact ⟨X,hx,hy,rfl⟩
    obtain ⟨a,ha,hmax⟩ := exists_max_image (Y \ X) id (sdiff_nonempty.mpr hy)
    obtain ⟨hay,hax⟩ := mem_sdiff.mp ha
    obtain ⟨b,hb,hab,hby⟩ := subset_of_tail h hay hax
    let Z := insert a (X.erase b)
    have hz : Z.card = X.card := by
      unfold Z
      rw [card_insert_of_notMem (by simp [hax]),card_erase_add_one hb]
    have hlt : (Y \ Z).card < m := by
      rw [← hm]
      apply lt_of_le_of_lt _ (card_erase_lt_of_mem ha)
      apply card_le_card
      intro c hc
      obtain ⟨hc,hn⟩ := mem_sdiff.mp hc
      have hne : c ≠ b := by rintro rfl;contradiction
      simp [Z,hne] at hn
      exact mem_erase.mpr ⟨hn.1,mem_sdiff.mpr ⟨hc,hn.2⟩⟩
    have hd (t) : tail Y t ≤ tail Z t := by
      by_cases ht : a < t
      · apply card_le_card
        intro c hc
        obtain ⟨hc,hn⟩ := mem_sdiff.mp hc
        have he : c ∈ X := by
          by_contra h'
          have hv : c ≤ a := hmax c (mem_sdiff.mpr ⟨hc,h'⟩)
          exact hn (mem_range.mpr (hv.trans_lt ht))
        exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr
          ⟨by rintro rfl;contradiction,he⟩),hn⟩
      · have hle : (Z ∩ range t).card ≤ (X ∩ range t).card := by
          apply card_le_card
          intro c hc
          obtain ⟨hc,hct⟩ := mem_inter.mp hc
          rcases mem_insert.mp hc with rfl|h'
          · exact False.elim (ht (mem_range.mp hct))
          exact mem_inter.mpr ⟨(mem_erase.mp h').2,hct⟩
        have h1 := tail_add X t
        have h2 := tail_add Z t
        have h3 := h t
        omega
    obtain ⟨W,hw,hs,he⟩ := ih _ hlt (hf X hx a b hab hb hax) hd rfl
    exact ⟨W,hw,hs,he.trans hz⟩

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H : Fam}


theorem tail_mono (X : Row) (hab : a ≤ b) : tail X b ≤ tail X a := by
  apply card_le_card
  exact sdiff_subset_sdiff Subset.rfl (range_mono hab)

theorem boundary (hf : Good n s q F) (hs : 0 < s) (hl : closedLeft F) (hx : X ∈ F) :
    ∃ i, s*i ≤ q ∧ tail X (q-s*i) ≤ i := by
  by_contra! hn
  let Y := fun i : Fin s => (range (q+1)).filter fun b => (q-b) % s = i.val
  have h (i : Fin s) (t) : tail (Y i) t ≤ tail X t := by
    rw [← card_range (tail X t)]
    apply card_le_card_of_injOn (fun b => (q-b)/s)
    · intro b hb
      obtain ⟨hb,ht⟩ := mem_sdiff.mp hb
      have hbq := mem_range.mp (mem_filter.mp hb).1
      have htb := le_of_not_gt (mt mem_range.mpr ht)
      apply mem_range.mpr
      have hle := Nat.mul_div_le (q-b) s
      have h1 := hn ((q-b)/s) (by omega)
      exact h1.trans_le (tail_mono X (by omega))
    · intro b hb c hc he
      obtain ⟨hb,hb'⟩ := mem_filter.mp (mem_sdiff.mp hb).1
      obtain ⟨hc,hc'⟩ := mem_filter.mp (mem_sdiff.mp hc).1
      have bv := mem_range.mp hb
      have cv := mem_range.mp hc
      have h1 := Nat.mod_add_div (q-b) s
      change (q-b)/s = (q-c)/s at he
      rw [he,hb',← hc',Nat.mod_add_div] at h1
      omega
  choose Z hz hsub _ using fun i => extend_left hl hx (h i)
  have hq : range (q+1) ⊆ univ.biUnion Z := by
    intro b hb
    let i : Fin s := ⟨(q-b) % s,Nat.mod_lt _ hs⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,hsub i (mem_filter.mpr ⟨hb,rfl⟩)⟩
  have := (card_le_card hq).trans (hf.2 Z hz)
  simp at this

theorem exact_boundary (hf : Good n s q F) (hs : 0 < s) (hl : closedLeft F)
    (hx : X ∈ F) : ∃ i, s*i ≤ q ∧ tail X (q-s*i) = i := by
  let Z := fun i => s*i ≤ q ∧ tail X (q-s*i) ≤ i
  have he : ∃ i, Z i := boundary hf hs hl hx
  let i := Nat.find he
  obtain ⟨hi,hv⟩ := Nat.find_spec he
  refine ⟨i,hi,le_antisymm hv ?_⟩
  by_contra! h
  have hm := Nat.mul_le_mul_left s (Nat.sub_le i 1)
  exact (Nat.find_min he (show i-1 < i by omega)) ⟨hm.trans hi,
    (tail_mono X (Nat.sub_le_sub_left hm _)).trans (Nat.le_sub_one_of_lt h)⟩

theorem last_params (hs : 3 ≤ s) (hk : k ≤ q) (hq : q < s*k)
    (hj : j = (q-k)/(s-1)) (hp : p = q-s*j) :
    s*j ≤ q ∧ j < k ∧ 1 ≤ k-j ∧ k-j ≤ p ∧ p ≤ (k-j)+(s-2) ∧ p+s*j = q := by
  have h1 : (s-1)*j ≤ q-k := by rw [hj];exact Nat.mul_div_le _ _
  have h2 : q-k < (j+1)*(s-1) := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
  have h3 : j < k := by
    by_contra! h
    have h4 := Nat.mul_le_mul_left (s-1) h
    rw [Nat.sub_mul,one_mul] at h4
    omega
  have h4 : (s-1)*j = s*j-j := by rw [Nat.sub_mul,one_mul]
  rw [Nat.mul_sub,show (j+1)*s = s*j+s by ring,mul_one] at h2
  omega

theorem boundary_le (hs : 3 ≤ s) (hi : s*a ≤ q) (hx : X.card = k)
    (ht : tail X (q-s*a) = a) : a ≤ (q-k)/(s-1) := by
  have h1 := tail_add X (q-s*a)
  have h2 := card_le_card (inter_subset_right (s₁ := X) (s₂ := range (q-s*a)))
  rw [card_range] at h2
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [Nat.mul_sub,mul_comm a s,mul_one]
  omega

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H : Fam}


def slab (n : ℕ) (P : Row) (k i : ℕ) :=
  (layer (space n) k).filter (fun X => (X \ P).card = i)

theorem mem_slab : X ∈ slab n P k j ↔ (X ⊆ range n ∧ X.card = k) ∧ (X \ P).card = j := by
  simp [slab,mem_layer,space]

theorem split_core {A B : Row} (ha : A ⊆ P) (hb : B ⊆ range n \ P) :
    (A ∪ B) \ P = B ∧ (A ∪ B) ∩ P = A ∧ Disjoint A B := by
  refine ⟨?_,?_,disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hb hy)).2 (ha hx)⟩
  · ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun hh => h.2 (ha hh)),
      fun h => ⟨.inr h,(mem_sdiff.mp (hb h)).2⟩⟩
  · ext x
    simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun hh => (mem_sdiff.mp (hb hh)).2 h.2),
      fun h => ⟨.inl h,ha h⟩⟩

theorem slab_count (hP : P ⊆ range n) (hj : j ≤ k) :
    (slab n P k j).card = P.card.choose (k-j) * (n-P.card).choose j := by
  let T := powersetCard (k-j) P ×ˢ powersetCard j (range n \ P)
  have h (z : Row × Row) (hz : z ∈ T) :
      (z.1 ∪ z.2) \ P = z.2 ∧ (z.1 ∪ z.2) ∩ P = z.1 ∧ Disjoint z.1 z.2 :=
    split_core (mem_powersetCard.mp (mem_product.mp hz).1).1
      (mem_powersetCard.mp (mem_product.mp hz).2).1
  have ht : T.card = P.card.choose (k-j) * (n-P.card).choose j := by
    unfold T
    rw [card_product,card_powersetCard,card_powersetCard,
      card_sdiff_of_subset hP,card_range]
  rw [← ht]
  symm
  refine card_bij (fun z _ => z.1 ∪ z.2) ?_ ?_ ?_
  · intro z hz
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp (mem_product.mp hz).1
    obtain ⟨h3,h4⟩ := mem_powersetCard.mp (mem_product.mp hz).2
    rw [mem_slab, (h z hz).1,card_union_of_disjoint (h z hz).2.2,h2,h4,Nat.sub_add_cancel hj]
    exact ⟨⟨union_subset (h1.trans hP) (h3.trans sdiff_subset),rfl⟩,rfl⟩
  · intro z hz y hy he
    apply Prod.ext
    · rw [← (h z hz).2.1,he,(h y hy).2.1]
    rw [← (h z hz).1,he,(h y hy).1]
  · intro X hx
    obtain ⟨⟨hX,hk⟩,hi⟩ := mem_slab.mp hx
    have ht := card_sdiff_add_card_inter X P
    refine ⟨(X ∩ P,X \ P),mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,?_⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff hX Subset.rfl,hi⟩⟩,?_⟩
    · dsimp; omega
    · exact (union_comm _ _).trans (sdiff_union_inter X P)

def mass (n p j k : ℕ) := ∑ i ∈ range (j+1), p.choose (k-i) * (n-p).choose i
def early (n s q j k : ℕ) := ∑ i ∈ range j, (n-(q-s*i)).choose i * (q-s*i).choose (k-i)
def reserve (n s p j k : ℕ) := (p-1).choose (k-j-1) * (n-p-((s-1)*j+1)).choose j
def missing (n : ℕ) (P : Row) (j k : ℕ) (F : Fam) := layer (ball n P j) k \ layer F k

theorem mass_eq (hP : P ⊆ range n) (hj : j ≤ k) :
    (layer (ball n P j) k).card = mass n P.card j k := by
  have h : Set.MapsTo (fun X => (X \ P).card) (↑(layer (ball n P j) k) : Set Row)
      (↑(range (j+1)) : Set ℕ) :=
    fun _ hx => mem_range.mpr (Nat.lt_succ_of_le (mem_ball.mp (mem_layer.mp hx).1).2)
  rw [card_eq_sum_card_fiberwise h]
  refine sum_congr rfl ?_
  intro i hi
  have hl := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [← slab_count hP (hl.trans hj)]
  congr 1
  ext X
  simp only [mem_filter,mem_layer,mem_ball,mem_slab]
  constructor <;> rintro h <;> grind

theorem early_bound (hf : Good n s q F) (hs : 3 ≤ s) (hq : q < n) (hl : closedLeft F)
    (hj : j = (q-k)/(s-1)) (hj' : j ≤ k) :
    (layer F k \ layer (model n s q j) k).card ≤ early n s q j k := by
  let S := fun i => slab n (range (q-s*i)) k i
  have h : layer F k \ layer (model n s q j) k ⊆ (range j).biUnion S := by
    intro X hX
    obtain ⟨hx,hout⟩ := mem_sdiff.mp hX
    obtain ⟨hx,hk⟩ := mem_layer.mp hx
    obtain ⟨i,hi,he⟩ := exact_boundary hf (by omega) hl hx
    have hle := boundary_le hs hi hk he
    have hne : i ≠ j := by
      rintro rfl
      exact hout (mem_layer.mpr ⟨mem_ball.mpr ⟨hf.row hx,he.le⟩,hk⟩)
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_slab.mpr ⟨⟨hf.row hx,hk⟩,he⟩⟩
  apply (card_le_card h).trans
  refine card_biUnion_le.trans (le_of_eq (sum_congr rfl ?_))
  intro i hi
  have hi' := mem_range.mp hi
  dsimp only [S]
  rw [slab_count (range_mono (show q-s*i ≤ n by omega)) (by omega),card_range,mul_comm]

theorem compare_missing (A B : Fam) :
    (A \ B).card + B.card = (B \ A).card + A.card := by
  have ha := card_sdiff_add_card_inter A B
  have hb := card_sdiff_add_card_inter B A
  rw [inter_comm] at ha
  omega

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H : Fam}


def Rich (s j r d : ℕ) (P : Row) (F : Fam) :=
  ∀ A ⊆ P, A.card ≤ d → ∀ T : Row, T.card ≤ (s-1)*j+1 →
    ∃ Y ∈ F, A ⊆ Y ∧ r ≤ (Y ∩ P).card ∧ (Y \ P).card = j ∧ Disjoint (Y \ P) T

theorem fresh_bound (hP : P ⊆ range n) (hp : P.card = p)
    (hr : 1 ≤ k-j) (hk : k-j ≤ p)
    (hD : (missing n P j k F).card < reserve n s p j k) : Rich s j (k-j) 1 P F := by
  intro A ha h1 T ht
  obtain ⟨C,hac,hc,hc1⟩ := exists_subsuperset_card_eq ha h1 (by omega)
  let W := (range n \ P) \ T
  have hW : n-p-((s-1)*j+1) ≤ W.card := by
    have h := card_sdiff_add_card_inter (range n \ P) T
    rw [card_sdiff_of_subset hP,card_range,hp] at h
    have hle : ((range n \ P) ∩ T).card ≤ T.card := card_le_card inter_subset_right
    unfold W
    omega
  let R := powersetCard (k-j-1) (P \ C) ×ˢ powersetCard j W
  have hR : reserve n s p j k ≤ R.card := by
    unfold R reserve
    rw [card_product,card_powersetCard,card_powersetCard,card_sdiff_of_subset hc,hc1,hp]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hW)
  let f := fun z : Row × Row => (C ∪ z.1) ∪ z.2
  have row (z : Row × Row) (hz : z ∈ R) :
      f z ∈ layer (ball n P j) k ∧ C ⊆ f z ∧ k-j = (f z ∩ P).card ∧
        f z \ P = z.2 ∧ (f z ∩ P) \ C = z.1 ∧ z.2.card = j ∧ Disjoint z.2 T := by
    obtain ⟨hB,hb⟩ := mem_powersetCard.mp (mem_product.mp hz).1
    obtain ⟨hY,hy⟩ := mem_powersetCard.mp (mem_product.mp hz).2
    have hCP : C ∪ z.1 ⊆ P := union_subset hc (hB.trans sdiff_subset)
    have hYP : z.2 ⊆ range n \ P := hY.trans sdiff_subset
    obtain ⟨he,hf,hd⟩ := split_core hCP hYP
    have hdis : Disjoint C z.1 := disjoint_left.mpr fun i h h' => (mem_sdiff.mp (hB h')).2 h
    have hsz : (C ∪ z.1).card = k-j := by rw [card_union_of_disjoint hdis,hc1,hb];omega
    unfold f
    refine ⟨mem_layer.mpr ⟨mem_ball.mpr ⟨union_subset (hCP.trans hP) (hYP.trans sdiff_subset),
      by rw [he,hy]⟩,?_⟩,?_,by rw [hf,hsz],he,by rw [hf,union_sdiff_cancel_left hdis],hy,?_⟩
    · rw [card_union_of_disjoint hd,hsz,hy];omega
    · exact subset_union_left.trans subset_union_left
    · exact disjoint_left.mpr fun i hi h => (mem_sdiff.mp (hY hi)).2 h
  by_contra hbad
  have hin : Set.MapsTo f (↑R : Set (Row × Row)) (↑(missing n P j k F) : Set Row) := by
    intro z hz
    obtain ⟨hL,hC,he,hy,_,hj,hd⟩ := row z hz
    apply mem_sdiff.mpr
    exact ⟨hL,fun h => hbad ⟨f z,(mem_layer.mp h).1,hac.trans hC,he.le,by rw [hy,hj],by rw [hy];exact hd⟩⟩
  have hinj : Set.InjOn f (↑R : Set (Row × Row)) := by
    intro z hz y hy he
    obtain ⟨_,_,_,h2,h1,_⟩ := row z hz
    obtain ⟨_,_,_,g2,g1,_⟩ := row y hy
    exact Prod.ext (by rw [← h1,he,g1]) (by rw [← h2,he,g2])
  exact hD.not_ge (hR.trans (card_le_card_of_injOn f hin hinj))

variable {d m : ℕ} {G : Fam}

theorem fill_cover (hf : Good n s q F) (hq : P.card + s*j = q)
    (hr : Rich s j r d P G) (hh : H ⊆ F) (hsize : H.card + m ≤ s)
    (hlift : ∀ Y ∈ G, ∃ Z ∈ F, Y ⊆ Z ∪ join H)
    (hin : (P \ join H).card ≤ m*d) (hout : (s-m)*j+1 ≤ (join H \ P).card) : False := by
  induction m generalizing H with
  | zero =>
    have hcov := hf.cover hh (by simpa using hsize)
    have h1 := card_sdiff_add_card_inter P (join H)
    have h2 := card_sdiff_add_card_inter (join H) P
    rw [inter_comm] at h1
    simp only [zero_mul,Nat.sub_zero] at hin hout
    omega
  | succ m ih =>
    let B := P \ join H
    obtain ⟨A,ha,hA⟩ := exists_subset_card_eq (min_le_left B.card d)
    have hle : (s-(m+1))*j+1 ≤ (s-1)*j+1 := by gcongr;omega
    obtain ⟨T,hT,hT'⟩ := exists_subset_card_eq hout
    obtain ⟨Y,hy,hyA,_,hyj,hd⟩ := hr A (ha.trans sdiff_subset) (hA.trans_le (min_le_right _ _))
      T (hT'.trans_le hle)
    obtain ⟨Z,hz,hzy⟩ := hlift _ hy
    have hu : join (insert Z H) = Z ∪ join H := by simp [join]
    apply ih (H := insert Z H) (insert_subset hz hh) (by have := card_insert_le Z H; omega)
    · intro W hw
      obtain ⟨V,hv,he⟩ := hlift W hw
      rw [hu]
      exact ⟨V,hv,he.trans (union_subset_union Subset.rfl subset_union_right)⟩
    · have h : P \ join (insert Z H) ⊆ B \ A := by
        rw [hu]
        intro a h
        obtain ⟨h1,h2⟩ := mem_sdiff.mp h
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h1,fun h' => h2 (mem_union_right _ h')⟩,
          fun h' => h2 (hzy (hyA h'))⟩
      apply (card_le_card h).trans
      rw [card_sdiff_of_subset ha,hA]
      rw [Nat.succ_mul] at hin
      change B.card ≤ _ at hin
      omega
    · have h : (Y \ P) ∪ T ⊆ join (insert Z H) \ P := by
        rw [hu]
        apply union_subset
        · exact sdiff_subset_sdiff hzy Subset.rfl
        · exact hT.trans (sdiff_subset_sdiff subset_union_right Subset.rfl)
      apply le_trans _ (card_le_card h)
      rw [card_union_of_disjoint hd,hyj,hT',show s-m = (s-(m+1))+1 by omega,Nat.succ_mul]
      omega

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H : Fam}


def replacePt (a b : ℕ) (X : Row) := insert a (X.erase b)
def changes (F : Fam) (a b : ℕ) (X : Row) := b ∈ X ∧ a ∉ X ∧ replacePt a b X ∉ F
def shiftRow (F : Fam) (a b : ℕ) (X : Row) := if changes F a b X then replacePt a b X else X
def push (F : Fam) (a b : ℕ) := F.image (shiftRow F a b)

theorem shifted_lift (hz : X ∈ push F a b) :
    ∃ Y ∈ F, X ⊆ insert a Y ∧ Y ⊆ insert b X := by
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hz
  refine ⟨Y,hy,?_⟩
  unfold shiftRow
  split
  · unfold replacePt; grind
  exact ⟨subset_insert _ _,subset_insert _ _⟩

theorem shifted_inj : Set.InjOn (shiftRow F a b) (↑F : Set Row) := by
  intro X hx Y hy he
  change X ∈ F at hx
  change Y ∈ F at hy
  unfold shiftRow at he
  split at he <;> split at he
  · rename_i h1 h2
    have hh {Z : Row} (h : changes F a b Z) : replacePt b a (replacePt a b Z) = Z := by
      obtain ⟨h,h',_⟩ := h
      unfold replacePt
      grind
    exact (hh h1).symm.trans ((congrArg (replacePt b a) he).trans (hh h2))
  · rename_i h1 _
    exact False.elim (h1.2.2 (he.symm ▸ hy))
  · rename_i _ h2
    exact False.elim (h2.2.2 (he ▸ hx))
  · exact he

theorem shift_card (F : Fam) (a b : ℕ) (X : Row) : (shiftRow F a b X).card = X.card := by
  unfold shiftRow
  split
  · rename_i h
    rw [replacePt,card_insert_of_notMem (fun h' => h.2.1 (mem_erase.mp h').2),
      card_erase_add_one h.1]
  rfl

theorem shift_layer (F : Fam) (a b k : ℕ) :
    layer (push F a b) k = (layer F k).image (shiftRow F a b) := by
  ext X
  simp only [mem_layer,push,mem_image]
  constructor
  · rintro ⟨⟨Y,hY,rfl⟩,he⟩
    exact ⟨Y,⟨hY,(shift_card _ _ _ _).symm.trans he⟩,rfl⟩
  rintro ⟨Y,⟨hy,hc⟩,rfl⟩
  exact ⟨⟨Y,hy,rfl⟩,(shift_card _ _ _ _).trans hc⟩

theorem shift_count (F : Fam) (a b k : ℕ) :
    (layer (push F a b) k).card = (layer F k).card := by
  rw [shift_layer]
  exact card_image_iff.mpr (shifted_inj.mono (show (↑(layer F k) : Set Row) ⊆ ↑F from
    fun _ h => (mem_layer.mp h).1))

def energy (F : Fam) := ∑ X ∈ F, ∑ i ∈ X, i

theorem shift_decrease (hab : a < b) (hx : X ∈ F) (h : changes F a b X) :
    energy (push F a b) < energy F := by
  have hv (Y : Row) (hY : changes F a b Y) :
      ∑ i ∈ shiftRow F a b Y, i < ∑ i ∈ Y, i := by
    rw [shiftRow,ite_eq_left hY,replacePt,sum_insert (fun h' => hY.2.1 (mem_erase.mp h').2)]
    exact (Nat.add_lt_add_right hab _).trans_eq (add_sum_erase _ (fun i => i) hY.1)
  rw [energy,push,sum_image shifted_inj,energy]
  refine sum_lt_sum (fun Y _ => ?_) ⟨X,hx,hv X h⟩
  by_cases hY : changes F a b Y
  · exact (hv Y hY).le
  simp [shiftRow,hY]

theorem push_good (hf : Good n s q F) (hab : a < b) : Good n s q (push F a b) := by
  have he (X : Row) (t : ℕ) (ht : t ∈ shiftRow F a b X) (hne : t ≠ a) : t ∈ X := by
    unfold shiftRow at ht
    split at ht
    · exact (mem_erase.mp ((mem_insert.mp ht).resolve_left hne)).2
    exact ht
  constructor
  · intro Z hZ
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hZ
    apply mem_powerset.mpr
    intro t ht
    by_cases h : t = a
    · subst t
      by_cases ha : a ∈ X
      · exact hf.row hx ha
      unfold shiftRow at ht
      split at ht
      · rename_i hh
        exact mem_range.mpr (hab.trans (mem_range.mp (hf.row hx hh.1)))
      contradiction
    exact hf.row hx (he _ _ ht h)
  intro Y hY
  choose X hx h using fun i => mem_image.mp (hY i : Y i ∈ F.image (shiftRow F a b))
  let W := univ.biUnion Y
  let V := univ.biUnion X
  have hv : V.card ≤ q := hf.2 X hx
  have hsub : W.erase a ⊆ V := by
    intro t ht
    obtain ⟨ht,h'⟩ := mem_erase.mp ht
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h'
    rw [← h] at hit
    exact mem_biUnion.mpr ⟨i,hi,he _ _ hit ht⟩
  change W.card ≤ q
  by_cases hWV : W ⊆ V
  · exact (card_le_card hWV).trans hv
  have ha : a ∈ W ∧ a ∉ V := by grind
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha.1
  have no (j : Fin s) : a ∉ X j := fun h => ha.2 (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)
  have hc : changes F a b (X i) := by
    by_contra hn
    rw [← h,shiftRow,ite_eq_right hn] at hi
    exact no i hi
  by_cases hb : b ∈ W
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
    have hb' : b ∈ X j := he _ _ ((h j).symm ▸ hj) hab.ne'
    have hj' : ¬ changes F a b (X j) := by
      intro hh
      rw [← h,shiftRow,ite_eq_left hh] at hj
      simp [replacePt,hab.ne'] at hj
    have hn : i ≠ j := by rintro rfl;contradiction
    have hf' : replacePt a b (X j) ∈ F := by_contra fun hh => hj' ⟨hb',no j,hh⟩
    let Z := fun l => if l = j then replacePt a b (X j) else X l
    have hz : ∀ l, Z l ∈ F := by intro l;unfold Z;split;exact hf';exact hx _
    apply le_trans _ (hf.2 Z hz)
    apply card_le_card
    intro t ht
    by_cases hta : t = a
    · exact mem_biUnion.mpr ⟨j,mem_univ _,by simp [Z,replacePt,hta]⟩
    by_cases htb : t = b
    · exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa [Z,hn,htb] using hc.1⟩
    obtain ⟨l,hl,ht'⟩ := mem_biUnion.mp (hsub (mem_erase.mpr ⟨hta,ht⟩))
    refine mem_biUnion.mpr ⟨l,hl,?_⟩
    by_cases heq : l = j
    · subst l; simp [Z,replacePt,htb,ht']
    simpa [Z,heq] using ht'
  · have hbb : b ∈ V := mem_biUnion.mpr ⟨i,mem_univ _,hc.1⟩
    have hle : W.erase a ⊆ V.erase b := fun t ht =>
      mem_erase.mpr ⟨by rintro rfl;exact hb (mem_erase.mp ht).2,hsub ht⟩
    have h1 := card_le_card hle
    have h2 := card_erase_add_one ha.1
    have h3 := card_erase_add_one hbb
    omega

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H : Fam}


variable {G : Fam} {d : ℕ}

theorem clash (hf : Good n s q F) (hs : 3 ≤ s)
    (hq : P.card + s*j = q) (hcap : P.card ≤ r+(s-2)*d) (hr : Rich s j r d P G)
    (hx : X ∈ F) (hy : Y ∈ F)
    (hlift : ∀ V ∈ G, ∃ W ∈ F, V ⊆ W ∪ (X ∪ Y))
    {Z T : Row} (hz : Z ⊆ X ∪ Y) (hcore : r ≤ (Z ∩ P).card) (he : (Z \ P).card = j)
    (ht : T ⊆ (X ∪ Y) \ P) (hc : T.card = j+1) (hd : Disjoint (Z \ P) T) : False := by
  have heq : join {X,Y} = X ∪ Y := by simp [join]
  apply fill_cover (H := {X,Y}) (m := s-2) hf hq hr
    (insert_subset hx (singleton_subset_iff.mpr hy))
  · have hle : (insert X {Y} : Fam).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    omega
  · rwa [heq]
  · rw [heq]
    have hle := hcore.trans (card_le_card (inter_subset_inter hz Subset.rfl))
    have hh := card_sdiff_add_card_inter P (X ∪ Y)
    rw [inter_comm] at hh
    omega
  · rw [heq]
    have hv := card_le_card (union_subset (sdiff_subset_sdiff hz (show P ⊆ P from Subset.rfl)) ht)
    rw [card_union_of_disjoint hd,he,hc] at hv
    rw [show s-(s-2) = 2 by omega,two_mul]
    omega

theorem force_all (hf : Good n s q F) (hs : 3 ≤ s)
    (hq : P.card + s*j = q) (hcap : P.card ≤ r+(s-2)*d) (hr : Rich s j r d P F) :
    F ⊆ ball n P j := by
  intro X hx
  apply mem_ball.mpr
  refine ⟨hf.row hx,?_⟩
  by_contra! h
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq h
  have hle : T.card ≤ (s-1)*j+1 := by
    have h1 := Nat.mul_le_mul_right j (show 1 ≤ s-1 by omega)
    rw [one_mul] at h1
    omega
  obtain ⟨Y,hy,_,hcore,he,hd⟩ := hr ∅ (empty_subset _) (by simp) T hle
  exact clash hf hs hq hcap hr hx hy (fun W hw => ⟨W,hw,subset_union_left⟩)
    subset_union_right hcore he (ht.trans (sdiff_subset_sdiff subset_union_left Subset.rfl)) hc hd

theorem alternate_case (hf : Good n s q F) (ha : a ∈ P) (hb : b ∉ P)
    (hg : push F a b ⊆ ball n P j) (hy : Y ∈ F) (hn : Y ∉ ball n (replacePt b a P) j) :
    a ∈ Y ∧ b ∉ Y ∧ (Y \ P).card = j := by
  have h : j < (Y \ replacePt b a P).card := lt_of_not_ge
    (fun h => hn (mem_ball.mpr ⟨hf.row hy,h⟩))
  have h0 := (mem_ball.mp (hg (mem_image_of_mem (shiftRow F a b) hy))).2
  have h1 : a ∈ Y := by
    by_contra h'
    apply h.not_ge
    refine (card_le_card ?_).trans h0
    unfold shiftRow replacePt
    split <;> grind
  rw [shiftRow,ite_eq_right (show ¬ changes F a b Y from fun h => h.2.1 h1)] at h0
  have he : Y \ replacePt b a P ⊆ insert a ((Y \ P).erase b) := by unfold replacePt; grind
  have h2 := h.trans_le ((card_le_card he).trans (card_insert_le _ _))
  have h3 : b ∉ Y := by
    intro h'
    have h4 := card_erase_add_one (mem_sdiff.mpr ⟨h',hb⟩)
    omega
  have hle := card_le_card (erase_subset b (Y \ P))
  exact ⟨h1,h3,by omega⟩

theorem reverse_push (hf : Good n s q F) (hs : 3 ≤ s)
    (hq : P.card + s*j = q) (hcap : P.card ≤ r+(s-2)*d)
    (hd : 1 ≤ d) (hg : push F a b ⊆ ball n P j) (hr : Rich s j r d P (push F a b)) :
    F ⊆ ball n P j ∨ (a ∈ P ∧ b ∉ P ∧ F ⊆ ball n (replacePt b a P) j) := by
  by_cases h : F ⊆ ball n P j
  · exact .inl h
  obtain ⟨X,hx,hout⟩ := not_subset.mp h
  have hv : j < (X \ P).card :=
    lt_of_not_ge (fun he => hout (mem_ball.mpr ⟨hf.row hx,he⟩))
  have hrow := (mem_ball.mp (hg (mem_image_of_mem (shiftRow F a b) hx))).2
  have hc : changes F a b X := by
    by_contra h'
    rw [shiftRow,ite_eq_right h'] at hrow
    exact hv.not_ge hrow
  rw [shiftRow,ite_eq_left hc] at hrow
  have hb : b ∉ P := by
    intro h'
    exact hv.not_ge ((card_le_card (show X \ P ⊆ replacePt a b X \ P by
      unfold replacePt; grind)).trans hrow)
  have ha : a ∈ P := by
    by_contra ha
    have h1 : X \ P ⊆ insert b ((replacePt a b X \ P).erase a) := by
      have := hc.2.1
      unfold replacePt
      grind
    have h2 := (card_le_card h1).trans (card_insert_le _ _)
    have h3 := card_erase_add_one (mem_sdiff.mpr ⟨show a ∈ replacePt a b X from
      mem_insert_self _ _,ha⟩)
    omega
  refine .inr ⟨ha,hb,?_⟩
  intro Y hy
  by_contra hn
  obtain ⟨hay,hby,hyj⟩ := alternate_case hf ha hb hg hy hn
  obtain ⟨T,hbt,ht,hct⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hc.1,hb⟩)) (by simp) hv
  have ht0 : T.card = j+1 := hct
  have hle : (T ∪ (Y \ P)).card ≤ (s-1)*j+1 := by
    have h2 := Nat.mul_le_mul_right j (show 2 ≤ s-1 by omega)
    rw [two_mul] at h2
    have := card_union_le T (Y \ P)
    omega
  obtain ⟨Z,hz,haz0,hzr,hzj,hdis⟩ := hr {a} (singleton_subset_iff.mpr ha)
    (by simpa using hd) _ hle
  have lift (U V : Row) (hu : a ∈ U ∪ V) :
      ∀ B ∈ push F a b, ∃ W ∈ F, B ⊆ W ∪ (U ∪ V) := by
    intro B hB
    obtain ⟨W,hw,hsub,_⟩ := shifted_lift hB
    exact ⟨W,hw,hsub.trans (insert_subset (mem_union_right _ hu) subset_union_left)⟩
  obtain ⟨W,hw,hwz⟩ := mem_image.mp hz
  by_cases hm : changes F a b W
  · have hzw : Z ⊆ Y ∪ W := by
      rw [← hwz,shiftRow,ite_eq_left hm,replacePt]
      exact insert_subset (mem_union_left _ hay) (erase_subset _ _ |>.trans subset_union_right)
    have hT : insert b (Y \ P) ⊆ (Y ∪ W) \ P := insert_subset
      (mem_sdiff.mpr ⟨mem_union_right _ hm.1,hb⟩) (sdiff_subset_sdiff subset_union_left Subset.rfl)
    refine clash hf hs hq hcap hr hy hw (lift Y W (mem_union_left _ hay)) hzw hzr hzj hT ?_ ?_
    · rw [card_insert_of_notMem (by simp [hby]),hyj]
    · exact Disjoint.mono_right (insert_subset (mem_union_left _ (singleton_subset_iff.mp hbt))
        subset_union_right) hdis
  · have hZ : Z ∈ F := by rw [← hwz,shiftRow,ite_eq_right hm];exact hw
    have haz : a ∈ Z := singleton_subset_iff.mp haz0
    exact clash hf hs hq hcap hr hx hZ (lift X Z (mem_union_right _ haz)) subset_union_right hzr hzj
      (ht.trans (sdiff_subset_sdiff subset_union_left Subset.rfl)) ht0
      (Disjoint.mono_right subset_union_left hdis)

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

theorem packing (L : Fin s → Row)
    (hh : ∀ a ≤ q, q-a < ∑ i, tail (L i) a)
    (t : ℕ) (ht : t ≤ q+1) :
    ∃ V : Fin s → Row, (∀ i, ∀ a, tail (V i) a ≤ tail (L i) a) ∧
      range (q+1) \ range t ⊆ univ.biUnion V ∧
      ∑ i, (V i).card ≤ q+1-t ∧ (∀ i, V i ⊆ range (q+1) \ range t) := by
  induction hm : q+1-t using Nat.strong_induction_on generalizing t with
  | ind r ih =>
    by_cases h : t = q+1
    · exact ⟨fun _ => ∅,by simp [h,tail]⟩
    obtain ⟨V,hV,hsub,hc,hv⟩ := ih _ (show q+1-(t+1) < r by omega) _ (by omega) rfl
    have hi : ∃ i, (V i).card < tail (L i) t := by
      by_contra! hn
      have := (sum_le_sum (s := univ) fun i _ => hn i).trans hc
      have := hh t (by omega)
      omega
    obtain ⟨i,hi⟩ := hi
    let Z := fun j => if j = i then insert t (V j) else V j
    have hn : t ∉ V i := fun h => (mem_sdiff.mp (hv i h)).2 (mem_range.mpr (by omega))
    have hZ (j) : V j ⊆ Z j := by unfold Z;split;exact subset_insert _ _;exact Subset.rfl
    refine ⟨Z,?_,?_,?_,?_⟩
    · intro j a
      by_cases he : j = i
      · subst j
        simp only [Z,ite_true]
        by_cases ha : a ≤ t
        · exact (card_le_card (sdiff_subset (t := range a))).trans
            ((card_insert_le _ _).trans (hi.trans_le (tail_mono _ ha)))
        have hle : insert t (V i) \ range a ⊆ V i \ range a := by
          have : t ∈ range a := mem_range.mpr (by omega)
          grind
        exact (card_le_card hle).trans (hV i a)
      simpa [Z,he] using hV j a
    · intro a ha
      by_cases he : a = t
      · exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [Z,he]⟩
      obtain ⟨h1,h2⟩ := mem_sdiff.mp ha
      have ht' := mt mem_range.mpr h2
      obtain ⟨j,hj,haj⟩ := mem_biUnion.mp (hsub (mem_sdiff.mpr ⟨h1,
        mt mem_range.mp (by omega)⟩))
      exact mem_biUnion.mpr ⟨j,hj,hZ j haj⟩
    · have he (j) : (Z j).card = (V j).card + if j = i then 1 else 0 := by
        unfold Z
        split
        · subst j;rw [card_insert_of_notMem hn]
        simp
      simp_rw [he]
      rw [sum_add_distrib]
      simp
      omega
    · intro j
      have hle := (hv j).trans (sdiff_subset_sdiff Subset.rfl
        (range_mono (Nat.le_succ t)))
      unfold Z
      split
      · exact insert_subset (mem_sdiff.mpr ⟨mem_range.mpr (by omega),by simp⟩) hle
      exact hle

theorem collision (hf : Good n s q F) (hl : closedLeft F)
    (hx : X ∈ F) (hy : Y ∈ F) (hm : m+l = s) :
    ∃ a ≤ q, a + m*tail X a + l*tail Y a ≤ q := by
  subst s
  by_contra! h
  let L (i : Fin (m+l)) := if i.val < m then X else Y
  have hu (a) (ha : a ≤ q) : q-a < ∑ i, tail (L i) a := by
    have he (i : Fin (m+l)) : tail (L i) a = if i.val < m then tail X a else tail Y a := by
      unfold L;split <;> rfl
    simp_rw [he]
    rw [Fin.sum_univ_add]
    simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.isLt,ite_true,show ∀ z : ℕ, ¬ m + z < m by intro z;omega,ite_false,
      sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    have := h a ha
    omega
  obtain ⟨V,hV,hsub,_⟩ := packing L hu 0 (by omega)
  have hL (i) : L i ∈ F := by unfold L;split;exact hx;exact hy
  choose Z hz hZ _ using fun i => extend_left hl (hL i) (hV i)
  have hq : range (q+1) ⊆ univ.biUnion Z := by
    intro a ha
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp (hsub (mem_sdiff.mpr ⟨ha,by simp⟩))
    exact mem_biUnion.mpr ⟨i,hi,hZ i hi'⟩
  have := (card_le_card hq).trans (hf.2 Z hz)
  simp at this

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

def fits (s p j d : ℕ) (X : Row) :=
  tail X p = j ∧
  (∀ k, s/2*k ≤ p → j+k ≤ tail X (p-s/2*k)+d) ∧
  (∀ a, p + 8*s*j ≤ max a p + 8*s*(tail X a+d))

theorem step_tail (hs : 16 ≤ s) (hx : fits s p j d X) (ha : a ≤ p) :
    p + s/2*j < a + s/2*(tail X a+d+1) := by
  let m := s/2
  have h1 := Nat.mul_div_le (p-a) m
  have h2 : p-a < ((p-a)/m+1)*m :=
    (Nat.div_lt_iff_lt_mul (by unfold m;omega)).mp (Nat.lt_succ_self _)
  have ht : j + (p-a)/m ≤ tail X a + d :=
    (hx.2.1 _ (h1.trans (Nat.sub_le p a))).trans (Nat.add_le_add_right
      (tail_mono _ (show a ≤ p-m*((p-a)/m) by omega)) _)
  have h3 := Nat.mul_le_mul_left m ht
  rw [mul_add] at h3
  rw [Nat.succ_mul,mul_comm _ m] at h2
  change p + m*j < a + m*(_+1)
  rw [Nat.mul_succ]
  omega

theorem right_tail (hx : fits s p j d X) (hl : l ≤ 8*s) (a : ℕ) :
    p + l*j ≤ max a p + l*(tail X a+d) := by
  by_cases h : j ≤ tail X a+d
  · exact Nat.add_le_add (le_max_right _ _) (Nat.mul_le_mul_left _ h)
  have h1 := Nat.mul_le_mul_left (8*s-l) (show tail X a+d ≤ j by omega)
  rw [Nat.sub_mul,Nat.sub_mul] at h1
  have h2 := Nat.mul_le_mul_right j hl
  have h3 := Nat.mul_le_mul_right (tail X a+d) hl
  have := hx.2.2 a
  omega

theorem left_tail (hs : 16 ≤ s) (hx : fits s p j d X) (hl : s/2+l = s) (a : ℕ) :
    p + max a p + 2*(l*j) < 2*(a+l*tail X a+l*d+s/2) := by
  by_cases ha : a ≤ p
  · rw [max_eq_right ha]
    have hv := step_tail hs hx ha
    have ht := hx.1.ge.trans (tail_mono _ ha)
    have h1 := Nat.mul_le_mul_left (l-s/2) ht
    rw [Nat.sub_mul,Nat.sub_mul] at h1
    have hle : s/2 ≤ l := by omega
    have h2 := Nat.mul_le_mul_right j hle
    have h3 := Nat.mul_le_mul_right (tail X a) hle
    have h4 := Nat.mul_le_mul_right d hle
    rw [Nat.mul_succ,mul_add] at hv
    omega
  have hv := right_tail hx (show 2*l ≤ 8*s by omega) a
  rw [mul_assoc,mul_assoc,mul_add l] at hv
  omega

theorem close_indices (hf : Good n s q F) (hl : closedLeft F)
    (hs : 16 ≤ s) (hi : s*i ≤ q) (hj : s*j ≤ q)
    (hx : X ∈ F) (hy : Y ∈ F)
    (hX : fits s (q-s*i) i d X) (hY : fits s (q-s*j) j d Y) (hd : 1 ≤ d) :
    j ≤ i+5*d := by
  by_contra! h
  let m := s/2
  let l := s-m
  have e : m+l = s := by unfold l m;omega
  obtain ⟨a,ha,hc⟩ := collision hf hl hy hx e
  have he := left_tail hs hX e a
  have hr := right_tail hY (show 8*m ≤ 8*s by omega) a
  rw [mul_assoc,mul_assoc,mul_add m] at hr
  have h1 := Nat.mul_le_mul_left s (show i ≤ j by omega)
  have h2 := Nat.mul_le_mul_left (8*m-s) (show i+5*d+1 ≤ j by omega)
  have hm : 8*m ≥ s := by unfold m;omega
  have h3 := Nat.mul_le_mul_right i hm
  have h4 := Nat.mul_le_mul_right j hm
  have h5 := Nat.mul_le_mul_right d hm
  have h6 := Nat.mul_le_mul_right d (show 3*s ≤ 8*m by unfold m;omega)
  have h7 := Nat.mul_le_mul_left s hd
  rw [mul_one] at h7
  rw [Nat.mul_succ,mul_add,mul_left_comm _ 5,Nat.sub_mul,Nat.sub_mul,Nat.sub_mul,
    mul_assoc,mul_assoc,mul_assoc] at h2
  rw [mul_assoc] at h3 h4 h5
  rw [mul_assoc,mul_assoc] at h6
  have ei : s*i = m*i+l*i := by rw [← e,add_mul]
  have ed : s*d = m*d+l*d := by rw [← e,add_mul]
  change _ < 2*(_+m) at he
  omega

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

def ready (s p j m : ℕ) (X : Row) :=
  fits s p j 0 X ∧ (m ≤ p → j < tail X (p-m))

def width (s m d : ℕ) := min (8*(m*d)/7) (8*(s*d)/15)

theorem width_mono (s m : ℕ) (hd : i ≤ d) : width s m i ≤ width s m d := by
  unfold width
  gcongr

theorem advance (hs : 16 ≤ s) (h : ready s p j m X) (hm : m ≤ s/2)
    (ha : a ≤ p) (hy : j < tail Y p) :
    p+s*j < a + m*tail Y a + (s-m)*tail X a := by
  have ht := hy.trans_le (tail_mono _ ha)
  have he : s*j = m*j + (s-m)*j := by rw [← add_mul, Nat.add_sub_of_le (by omega)]
  have hv := Nat.mul_le_mul_left m (show j+1 ≤ tail Y a by omega)
  rw [Nat.mul_succ] at hv
  by_cases ht' : p-a < m
  · have h1 := h.1.1.ge.trans (tail_mono _ ha)
    have := Nat.mul_le_mul_left (s-m) h1
    omega
  have hx := (h.2 (by omega)).trans_le (tail_mono _ (show a ≤ p-m by omega))
  have hb := step_tail hs h.1 ha
  simp only [Nat.add_zero,Nat.mul_succ] at hb
  have hle : s/2 ≤ s-m := by omega
  have h1 := Nat.mul_le_mul_left (s-m-s/2) (show j+1 ≤ tail X a by omega)
  rw [Nat.mul_succ,Nat.sub_mul (s-m) (s/2),Nat.sub_mul (s-m) (s/2)] at h1
  have h2 := Nat.mul_le_mul_right j hle
  have h3 := Nat.mul_le_mul_right (tail X a) hle
  omega

theorem cross_width (hs : 16 ≤ s) (hm : m ≤ s/2) (hm' : 0 < m)
    (h : ready s p j m X) (ha : p < a)
    (hc : a+m*tail Y a+(s-m)*tail X a ≤ p+s*j) :
    tail Y a < j ∧ a-p ≤ width s m (j-tail Y a) := by
  have he : s*j = m*j + (s-m)*j := by rw [← add_mul, Nat.add_sub_of_le (by omega)]
  have h1 := right_tail h.1 (show 8*(s-m) ≤ 8*s by omega) a
  rw [max_eq_left ha.le,Nat.add_zero,mul_assoc,mul_assoc] at h1
  have ht : tail Y a < j := by
    by_contra! hh
    have := Nat.mul_le_mul_left m hh
    omega
  have h2 := h.1.2.2 a
  rw [max_eq_left ha.le,Nat.add_zero,mul_assoc,mul_assoc] at h2
  have h3 : s*tail X a = m*tail X a + (s-m)*tail X a := by
    rw [← add_mul,Nat.add_sub_of_le (by omega)]
  have h4 := Nat.mul_le_mul_right (j-tail Y a) (show 2*m ≤ s by omega)
  rw [mul_assoc,Nat.mul_sub m,Nat.mul_sub s] at h4
  have h5 := Nat.mul_le_mul_left m ht.le
  have h6 := Nat.mul_le_mul_left s ht.le
  have h7 := Nat.mul_le_mul_left m (show tail X a ≤ j from (tail_mono _ ha.le).trans h.1.1.le)
  have hv : 15*(a-p) ≤ 8*(s*j-s*tail Y a) := by
    have hxy : tail Y a ≤ tail X a := by
      by_contra! hh
      have := Nat.mul_le_mul_left m hh.le
      omega
    have h8 := Nat.mul_le_mul_left (s-2*m) hxy
    rw [Nat.sub_mul,Nat.sub_mul,mul_assoc,mul_assoc] at h8
    have h9 := Nat.mul_le_mul_right (tail Y a) (show 2*m ≤ s by omega)
    have h10 := Nat.mul_le_mul_right (tail X a) (show 2*m ≤ s by omega)
    rw [mul_assoc] at h9 h10
    omega
  refine ⟨ht,?_⟩
  · unfold width
    rw [le_min_iff,Nat.le_div_iff_mul_le (by decide),Nat.le_div_iff_mul_le (by decide),
      Nat.mul_sub m,Nat.mul_sub s,mul_comm _ 7,mul_comm _ 15]
    omega

def witness (s p j m b : ℕ) (X : Row) :=
  ready s p j m X ∧ tail X (p+2*b) = j

theorem lose (h : witness s p j m b X) (hm : m = 1 ∨ b = 0)
    (ha : p < a) (hv : a-p ≤ width s m (j-tail Y a)) (ht : tail Y a < j)
    (hy' : j < tail Y p) (hc : a+m*tail Y a+(s-m)*tail X a ≤ p+s*j) :
    b < j-tail Y a := by
  rcases hm with rfl|rfl
  · by_contra! hh
    unfold width at hv
    rw [one_mul] at hv
    have h1 : tail X a = j := le_antisymm ((tail_mono X ha.le).trans h.1.1.1.le)
      (h.2.ge.trans (tail_mono X (by omega)))
    have h2 : tail Y p ≤ (a-p)+tail Y a := by
      have hh : Y \ range p ⊆ (range a \ range p) ∪ (Y \ range a) := by grind
      apply (card_le_card hh).trans
      have hu := card_union_le (range a \ range p) (Y \ range a)
      rw [card_sdiff_of_subset (range_mono ha.le),card_range,card_range] at hu
      exact hu
    rw [one_mul,h1,Nat.sub_mul,one_mul] at hc
    omega
  omega

theorem outside (hf : Good n s q F) (hl : closedLeft F)
    (hs : 16 ≤ s) (hj : s*j ≤ q) (hp : p = q-s*j)
    (hm : m ≤ s/2) (hm' : 0 < m) (hx : X ∈ F) (h : witness s p j m b X) (hb : m = 1 ∨ b = 0)
    (hy : Y ∈ F) (hy' : j < tail Y p) :
    ∃ d, b < d ∧ d ≤ j ∧ tail Y (p+width s m d) = j-d := by
  obtain ⟨a,ha,hc⟩ := collision hf hl hy hx (Nat.add_sub_of_le (show m ≤ s by omega))
  rw [show q = p + s*j by omega] at hc
  have ha' : p < a := lt_of_not_ge fun hh => (advance hs h.1 hm hh hy').not_ge hc
  obtain ⟨ht,hv⟩ := cross_width hs hm hm' h.1 ha' hc
  have he := lose h hb ha' hv ht hy' hc
  have step (i : ℕ) (hi : b < j-i) (hyi : tail Y (p+width s m (j-i)) ≤ i) :
      ∃ d, b < d ∧ d ≤ j ∧ tail Y (p+width s m d) = j-d := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases h0 : tail Y (p+width s m (j-i)) = i
      · exact ⟨j-i,by omega,by omega,by omega⟩
      apply ih _ (show tail Y (p+width s m (j-i)) < i by omega) (by omega)
      exact tail_mono _ (Nat.add_le_add_left (width_mono s m (by omega)) _)
  exact step _ he (tail_mono _ (by omega))

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

def wt (w : ℕ → ℝ) (F : Fam) := ∑ X ∈ F, w X.card
def u (w : ℕ → ℝ) (p j : ℕ) := ∑ X ∈ (range p).powerset, w (X.card+j)
def face (n p j : ℕ) := (space n).filter fun X => tail X p = j
def wide (n s q j : ℕ) := s*j ≤ q ∧ 1810*s*j ≤ n-q
def decay (w : ℕ → ℝ) (s p j : ℕ) := ∀ v ≤ p,
  u w (p-v) j ≤ (1-16/(s : ℝ))^v * u w p j

structure Setup (w : ℕ → ℝ) (n s q : ℕ) (M : ℝ) : Prop where
  hs : 16 ≤ s
  hn : q < n
  hw : ∀ k, 0 ≤ w k
  dec : ∀ i, wide n s q i → decay w s (q-s*i) i
  bound : ∀ i, s*i ≤ q → wt w (model n s q i) ≤ M

theorem wn (hw : ∀ k, 0 ≤ w k) (F : Fam) : 0 ≤ wt w F := sum_nonneg fun _ _ => hw _
theorem un (hw : ∀ k, 0 ≤ w k) (p j : ℕ) : 0 ≤ u w p j := sum_nonneg fun _ _ => hw _
theorem wm (hw : ∀ k, 0 ≤ w k) (h : F ⊆ G) : wt w F ≤ wt w G :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => hw _

theorem ws (w : ℕ → ℝ) (h : F ⊆ G) : wt w (G \ F) + wt w F = wt w G := sum_sdiff h
theorem wc (w : ℕ → ℝ) (F G : Fam) : wt w (F \ G) + wt w G = wt w (G \ F) + wt w F := by
  have add (A B : Fam) : wt w (A \ B) + wt w B = wt w (A ∪ B) := by
    have h := ws w (show B ⊆ A ∪ B from subset_union_right)
    rwa [show (A ∪ B) \ B = A \ B by ext; simp] at h
  rw [add,add,union_comm]

theorem wcover {ι : Type} (hw : ∀ k, 0 ≤ w k) {I : Finset ι} {A : ι → Fam}
    (h : ∀ X ∈ F, ∃ i ∈ I, X ∈ A i) :
    wt w F ≤ ∑ i ∈ I, wt w (A i) := by
  calc
    _ ≤ ∑ X ∈ F, ∑ i ∈ I, if X ∈ A i then w X.card else 0 := by
      apply sum_le_sum
      intro X hx
      obtain ⟨i,hi,hi'⟩ := h X hx
      exact (ite_eq_left hi' : (if X ∈ A i then w X.card else 0) = _).ge.trans
        (single_le_sum (f := fun i => if X ∈ A i then w X.card else 0)
          (fun a _ => by split;apply hw;exact le_rfl) hi)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      exact wm hw fun _ hx => (mem_filter.mp hx).2

theorem wadd (hw : ∀ k, 0 ≤ w k) (h : ∀ X ∈ F, X ∈ G ∨ X ∈ H) :
    wt w F ≤ wt w G + wt w H := by
  have hv : F \ G ⊆ H := fun X hx =>
    (h X (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2
  linarith [wc w F G,wn hw (G \ F),wm hw hv]

theorem mem_face : X ∈ face n p j ↔ X ⊆ range n ∧ tail X p = j := by
  simp [face,space]

theorem face_sub : face n p j ⊆ ball n (range p) j :=
  fun _ hx => mem_ball.mpr ⟨(mem_face.mp hx).1,(mem_face.mp hx).2.le⟩

theorem Setup.top (h : Setup w n s q M) (hi : s*i ≤ q) :
    wt w (face n (q-s*i) i) ≤ M :=
  (wm h.hw face_sub).trans (h.bound i hi)

theorem Setup.nonneg (h : Setup w n s q M) : 0 ≤ M :=
  (wn h.hw _).trans (h.bound 0 (by simp))

theorem layers (w : ℕ → ℝ) (F : Fam) (hF : F ⊆ space n) :
    wt w F = ∑ i ∈ range (n+1), ((layer F i).card : ℝ) * w i := by
  have h (X : Row) (hx : X ∈ F) : X.card ∈ range (n+1) := by
    have := card_le_card (mem_powerset.mp (hF hx))
    rw [card_range] at this
    exact mem_range.mpr (by omega)
  unfold wt
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun i _ => ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun X hx => by rw [(mem_filter.mp hx).2]

theorem u_count (hp : P.card = p) (w : ℕ → ℝ) (j : ℕ) :
    ∑ X ∈ P.powerset, w (X.card+j) =
      ∑ i ∈ range (p+1), (p.choose i : ℝ)*w (i+j) := by
  rw [sum_powerset,hp]
  refine sum_congr rfl fun i _ => ?_
  rw [← hp,← card_powersetCard,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun X hx => by rw [(mem_powersetCard.mp hx).2]

theorem u_any (w : ℕ → ℝ) (P : Row) (j : ℕ) :
    ∑ X ∈ P.powerset, w (X.card+j) = u w P.card j := by
  rw [u_count rfl,u,u_count (card_range _)]

theorem u_step (w : ℕ → ℝ) (p j : ℕ) :
    u w (p+1) j = u w p j + u w p (j+1) := by
  unfold u
  rw [range_add_one,sum_powerset_insert (by simp)]
  congr 1
  refine sum_congr rfl fun X hx => ?_
  rw [card_insert_of_notMem (fun h => (Nat.lt_irrefl p) (mem_range.mp (mem_powerset.mp hx h))),
    show X.card+1+j = X.card+(j+1) by omega]

theorem u_mono (hw : ∀ k, 0 ≤ w k) (j : ℕ) (hp : p ≤ r) : u w p j ≤ u w r j :=
  sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (range_mono hp)) (fun _ _ _ => hw _)

theorem face_bij {P : Row} (hp : P ⊆ range n) (w : ℕ → ℝ) (j : ℕ)
    (D E : Row → Prop) :
    wt w (((space n).filter fun X => (X \ P).card = j).filter
      fun X => D (X ∩ P) ∧ E (X \ P)) =
    (((powersetCard j (range n \ P)).filter E).card : ℝ) *
      ∑ X ∈ P.powerset with D X, w (X.card+j) := by
  let S := ((powersetCard j (range n \ P)).filter E) ×ˢ (P.powerset.filter D)
  have props (z : Row × Row) (hz : z ∈ S) :
      z.2 ⊆ P ∧ D z.2 ∧ z.1 ⊆ range n \ P ∧ z.1.card = j ∧ E z.1 := by
    simp [S] at hz
    exact ⟨hz.2.1,hz.2.2,hz.1.1.1,hz.1.1.2,hz.1.2⟩
  have he (z : Row × Row) (hz : z ∈ S) := split_core (props z hz).1 (props z hz).2.2.1
  rw [← nsmul_eq_mul,← sum_const,← sum_product _ _ (fun z : Row × Row => w (z.2.card+j))]
  symm
  refine sum_bij (fun z _ => z.2 ∪ z.1) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨ha,hD,hb,hj,hE⟩ := props z hz
    rw [mem_filter,mem_filter,space,mem_powerset,(he z hz).1,(he z hz).2.1]
    exact ⟨⟨union_subset (ha.trans hp) (hb.trans sdiff_subset),hj⟩,hD,hE⟩
  · intro z hz y hy heq
    exact Prod.ext (by rw [← (he z hz).1,heq,(he y hy).1])
      (by rw [← (he z hz).2.1,heq,(he y hy).2.1])
  · intro X hx
    obtain ⟨⟨hX,hj⟩,hD,hE⟩ := (show (X ⊆ range n ∧ (X \ P).card = j) ∧ D (X ∩ P) ∧ E (X \ P)
      from by simpa only [mem_filter,space,mem_powerset] using hx)
    exact ⟨(X \ P,X ∩ P),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset_sdiff hX Subset.rfl,hj⟩,hE⟩,
      mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,hD⟩⟩,
      (union_comm _ _).trans (sdiff_union_inter X P)⟩
  · intro z hz
    rw [card_union_of_disjoint (he z hz).2.2,(props z hz).2.2.2.1]

theorem face_wt (w : ℕ → ℝ) (hp : p ≤ n) (j : ℕ) :
    wt w (face n p j) = ((n-p).choose j : ℝ) * u w p j := by
  have e := face_bij (range_mono hp) w j (fun _ => True) (fun _ => True)
  simp [card_sdiff_of_subset (range_mono hp)] at e
  rw [← show _ = u w p j from (rfl : (∑ X ∈ (range p).powerset, w (X.card+j)) = u w p j),← e]
  unfold face tail
  congr

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

open Real

theorem epow {x : ℝ} (hx : 0 ≤ 1+x) (k : ℕ) :
    (1+x)^k ≤ exp (k*x) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ hx (by rw [add_comm];apply Real.add_one_le_exp) _

theorem exp_cut {x c : ℝ} (r d : ℕ) (hx : x ≤ -(r:ℝ)*d)
    (hc : c = 1/((2.71:ℝ)^r) ∨ 1/((2.71:ℝ)^r) ≤ c) : exp x ≤ c^d := by
  have he : (2.71:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hr : (2.71:ℝ)^r ≤ exp r := by
    simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) he r
  apply (exp_le_exp.mpr hx).trans
  rw [mul_comm,exp_nat_mul,exp_neg]
  apply pow_le_pow_left₀ (by positivity)
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by positivity) hr).trans (hc.elim Eq.ge id)

theorem geo_bound {f : ℕ → ℝ} {A c : ℝ} (hc : 0 ≤ c) (h1 : c < 1) (ha : 0 ≤ A)
    (N : ℕ) (hf : ∀ i ∈ range N, f i ≤ A*c^i) : (1-c) * ∑ i ∈ range N, f i ≤ A := by
  have h := sum_le_sum hf
  rw [← mul_sum] at h
  have he : (1-c)*(∑ i ∈ range N, c^i) = 1-c^N := by
    clear h hf
    induction N with
    | zero => simp
    | succ k ih => rw [sum_range_succ,mul_add,ih,pow_succ];ring
  apply (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1.le)).trans
  rw [mul_left_comm,he]
  exact mul_le_of_le_one_right ha (sub_le_self _ (pow_nonneg hc _))

theorem grow_choose {x : ℝ} (hx : 0 ≤ x) (hj : j ≤ N)
    (h : (j:ℝ) ≤ x*(N+1-(j:ℝ))) (v : ℕ) :
    ((N+v).choose j : ℝ) ≤ exp (v*x) * (N.choose j : ℝ) := by
  induction v with
  | zero => simp
  | succ v ih =>
    let a := N+v
    have e : ((a+1).choose j : ℝ)*(a+1-(j:ℝ)) = (a.choose j : ℝ)*(a+1) := by
      have hv := congrArg (fun b : ℕ => (b:ℝ)) (Nat.choose_mul_succ_eq a j)
      push_cast [Nat.cast_sub (show j ≤ a+1 by unfold a;omega)] at hv
      exact hv.symm
    have hp : (0:ℝ) < a+1-(j:ℝ) := sub_pos.mpr (by exact_mod_cast (show j < a+1 by unfold a;omega))
    have hh : (j:ℝ) ≤ x*(a+1-(j:ℝ)) := h.trans (by unfold a;gcongr;omega)
    have h1 : ((a+1).choose j : ℝ) ≤ (1+x)*(a.choose j : ℝ) := by
      apply (mul_le_mul_iff_left₀ hp).mp
      rw [e,mul_right_comm,mul_comm _ (a.choose j : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    apply h1.trans
    rw [Nat.cast_succ,add_mul (v:ℝ),one_mul,exp_add,mul_comm (exp _),mul_assoc]
    exact mul_le_mul (by rw [add_comm];apply add_one_le_exp) ih (by positivity) (by positivity)

theorem inc_small (hs : 16 ≤ s) (hj : 1810*s*j ≤ N) (hv : v ≤ s*d) :
    ((N+v).choose j : ℝ) ≤ exp (d/100) * (N.choose j : ℝ) := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hle := Nat.mul_le_mul_right j (show 1+100*s ≤ 1810*s by omega)
  rw [add_mul,one_mul] at hle
  have h1 : (j:ℝ)+100*s*j ≤ N := by exact_mod_cast hle.trans hj
  apply (grow_choose (x := 1/(100*s)) (by positivity) (by omega) ?_ v).trans
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [exp_le_exp,mul_one_div,div_le_iff₀ (by positivity)]
    have h2 : (v:ℝ) ≤ s*d := by exact_mod_cast hv
    linarith
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  linarith

theorem inc_large (hs : 16 ≤ s) (hj : s*j ≤ N)
    (hb : N+s ≤ 1811*s*(j+1)) :
    ((N+s).choose (j+1) : ℝ) ≤ (1811*s*exp 2) * (N.choose j : ℝ) := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h1 := Nat.mul_le_mul_right j hs
  have he : (N+s).choose (j+1)*(j+1) ≤ 1811*s*(j+1)*(N+s).choose j := by
    have hh := Nat.add_one_mul_choose_eq (N+s-1) j
    rw [Nat.sub_add_cancel (by omega)] at hh
    rw [← hh]
    exact Nat.mul_le_mul hb (Nat.choose_le_choose _ (Nat.sub_le _ _))
  have hv : ((N+s).choose (j+1) : ℝ) ≤ 1811*s*((N+s).choose j : ℝ) := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < (j+1:ℕ) by positivity)).mp
    rw [mul_right_comm (1811*(s:ℝ))]
    exact_mod_cast he
  rw [mul_assoc]
  apply hv.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : (j:ℝ) ≤ (2/s)*(N+1-(j:ℝ)) := by
    have h2 : (s:ℝ)*j ≤ N := by exact_mod_cast hj
    have h3 : (16:ℝ)*j ≤ s*j := by exact_mod_cast h1
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith
  simpa [mul_div_cancel₀ _ hp.ne'] using grow_choose (by positivity) (by omega) h s

theorem avoid_factor (hs : 16 ≤ s) (h : 100*16*v ≥ 601*s*d) :
    exp (d/100) * (1-16/(s:ℝ))^v ≤ (1/390:ℝ)^d := by
  have hs' : (16:ℝ) ≤ s := by exact_mod_cast hs
  have hp : (0:ℝ) < s := by linarith
  have h0 : 0 ≤ 1+ -(16/(s:ℝ)) := by rw [← sub_eq_add_neg];exact sub_nonneg.mpr ((div_le_one hp).mpr hs')
  rw [sub_eq_add_neg]
  apply (mul_le_mul_of_nonneg_left (epow h0 v) (exp_pos _).le).trans
  rw [← exp_add]
  apply exp_cut 6 d _ (Or.inr (by norm_num))
  have hv : (601:ℝ)*s*d ≤ 100*16*v := by exact_mod_cast h
  norm_num
  field_simp
  linarith

theorem avoid_big (hs : 16 ≤ s) (h : 16*v ≥ 15*s*d) :
    exp (2*d) * (1-16/(s:ℝ))^v ≤ (1/420000:ℝ)^d := by
  have hs' : (16:ℝ) ≤ s := by exact_mod_cast hs
  have hp : (0:ℝ) < s := by linarith
  have h0 : 0 ≤ 1+ -(16/(s:ℝ)) := by rw [← sub_eq_add_neg];exact sub_nonneg.mpr ((div_le_one hp).mpr hs')
  rw [sub_eq_add_neg]
  apply (mul_le_mul_of_nonneg_left (epow h0 v) (exp_pos _).le).trans
  rw [← exp_add]
  apply exp_cut 13 d _ (Or.inr (by norm_num))
  have hv : (15:ℝ)*s*d ≤ 16*v := by exact_mod_cast h
  norm_num
  field_simp
  linarith

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

open Real

theorem jump (hw : ∀ k, 0 ≤ w k) (p j v : ℕ) :
    u w (p+v) j ≤ u w p j + v * u w (p+v) (j+1) ∧
    u w p j + v * u w p (j+1) ≤ u w (p+v) j := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [← Nat.add_assoc,u_step _ _ j,Nat.cast_succ]
    have h := u_mono hw (j+1) (Nat.le_add_right p v)
    have h' := u_mono hw (j+1) (Nat.le_succ (p+v))
    constructor
    · linarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) v), ih.1]
    linarith [ih.2]

theorem core_gap (hw : ∀ k, 0 ≤ w k) (hp : p+v ≤ n) (j h : ℕ) :
    h * wt w ((face n (p+v) j).filter fun X => j < tail X p) ≤
      v * (((n-(p+v)).choose j : ℝ) * u w (p+v+h) j) := by
  let D := fun X : Row => ¬ X ⊆ range p
  let T := (range (p+v)).powerset
  have he : (T.filter D) = T \ (range p).powerset := by
    ext X
    simp [D,T]
  have hu : ∑ X ∈ T.filter D, w (X.card+j) = u w (p+v) j - u w p j := by
    rw [he,eq_sub_iff_add_eq]
    exact sum_sdiff (powerset_mono.mpr (range_mono (Nat.le_add_right p v)))
  have hv : wt w ((face n (p+v) j).filter fun X => j < tail X p) =
      ((n-(p+v)).choose j : ℝ) * (u w (p+v) j - u w p j) := by
    have h0 := face_bij (range_mono hp) w j D (fun _ => True)
    simp only [and_true,filter_true,card_powersetCard,card_sdiff_of_subset (range_mono hp),
      card_range] at h0
    rw [← hu]
    refine Eq.trans ?_ (h0.trans (by unfold T;congr))
    congr 1
    ext X
    rw [mem_filter,mem_face,mem_filter,mem_filter,space,mem_powerset]
    unfold tail D
    have hsub : X \ range (p+v) ⊆ X \ range p :=
      sdiff_subset_sdiff Subset.rfl (range_mono (Nat.le_add_right _ _))
    have hh : (X \ range (p+v)).card < (X \ range p).card ↔ ¬ X ∩ range (p+v) ⊆ range p := by
      constructor
      · intro h h'
        exact h.not_ge (card_le_card (by grind))
      intro h
      by_contra! hh
      have heq := eq_of_subset_of_card_le hsub hh
      apply h
      intro a ha
      by_contra hn
      have hv : a ∈ X \ range (p+v) := heq.symm ▸ mem_sdiff.mpr ⟨(mem_inter.mp ha).1,hn⟩
      exact (mem_sdiff.mp hv).2 (mem_inter.mp ha).2
    rw [← hh]
    exact and_congr_right fun hv => by rw [hv.2]
  rw [hv,mul_left_comm,mul_left_comm (v:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 := (jump hw p j v).1
  have h2 := (jump hw (p+v) j h).2
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) h),
    mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_left (un hw (p+v) j)) h2)
      (Nat.cast_nonneg (α := ℝ) v)]

theorem moved (h : Setup w n s q M) (hi : wide n s q i)
    (hp : p+v = q-s*i) (hv : v ≤ s*d)
    (hl : 100*16*(v-l) ≥ 601*s*d) (hl' : l ≤ v) :
    ((n-p).choose i : ℝ) * u w (p+l) i ≤ (1/390:ℝ)^d * M := by
  have hn := h.hn
  have hs := h.hs
  have h1 := hi.2
  have hc := inc_small (N := n-(q-s*i)) hs (show 1810*s*i ≤ n-(q-s*i) by omega) hv
  rw [show n-(q-s*i)+v = n-p by omega] at hc
  have hu := h.dec i hi (v-l) (by omega)
  rw [show q-s*i-(v-l) = p+l by omega] at hu
  have ht := h.top hi.1
  rw [face_wt w (by omega)] at ht
  apply (mul_le_mul hc hu (un h.hw _ _) (by positivity)).trans
  rw [mul_mul_mul_comm]
  exact mul_le_mul (avoid_factor hs hl) ht (by exact mul_nonneg (by positivity) (un h.hw _ _)) (by positivity)

theorem less_face (h : Setup w n s q M) (hj : wide n s q j)
    (hd : d ≤ j) :
    wt w (face n (q-s*j) (j-d)) ≤ (1/390:ℝ)^d * M := by
  have h1 := hj.1
  have h2 := hj.2
  have hi : wide n s q (j-d) := ⟨(Nat.mul_le_mul_left s (Nat.sub_le _ _)).trans h1,
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans h2⟩
  have he : (q-s*j)+s*d = q-s*(j-d) := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left s hd
    omega
  rw [face_wt w (by have := h.hn;omega)]
  exact moved h hi he le_rfl (l := 0) (by rw [Nat.sub_zero,mul_assoc 601]; omega) (Nat.zero_le _)

theorem outside_bound (h : Setup w n s q M) (hj : wide n s q j)
    (hd : d ≤ j) (hd' : 1 ≤ d) (hm : m ≤ s/2) :
    wt w ((face n (q-s*j+width s m d) (j-d)).filter fun X => j-d < tail X (q-s*j)) ≤
      (30*(m:ℝ)/s)*(1/390:ℝ)^d*M := by
  let v := width s m d
  let l := s*d/13
  let p := q-s*j
  have hs := h.hs
  have hn := h.hn
  have h1 := hj.1
  have h2 := hj.2
  have hi : wide n s q (j-d) := ⟨(Nat.mul_le_mul_left s (Nat.sub_le _ _)).trans h1,
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans h2⟩
  have h3 := Nat.mul_le_mul_left s hd
  have h4 := Nat.mul_le_mul_left s hd'
  rw [mul_one] at h4
  have hl : 0 < l ∧ s*d ≤ 25*l ∧ 13*l ≤ s*d := by unfold l;omega
  have hv : 7*v ≤ 8*(m*d) ∧ 15*v ≤ 8*(s*d) := by unfold v width;omega
  have he : (p+v)+(s*d-v) = q-s*(j-d) := by unfold p;rw [Nat.mul_sub];omega
  have hh := moved h hi he (Nat.sub_le _ _) (l := l) (by rw [mul_assoc 601];omega) (by omega)
  have hle : (v:ℝ) * s ≤ l * (30*(m:ℝ)) := by
    have hs1 : (7:ℝ)*v ≤ 8*(m*d) := by exact_mod_cast hv.1
    have hs2 : (s:ℝ)*d ≤ 25*l := by exact_mod_cast hl.2.1
    linarith [mul_le_mul_of_nonneg_right hs1 (Nat.cast_nonneg (α := ℝ) s),
      mul_le_mul_of_nonneg_left hs2 (Nat.cast_nonneg (α := ℝ) m),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) l)]
  have hp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hpl : 0 < (l:ℝ) := by exact_mod_cast hl.1
  apply (mul_le_mul_iff_right₀ hpl).mp
  apply (core_gap h.hw (show p+v ≤ n by unfold p;omega) (j-d) l).trans
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg v)).trans
  have hle' : (v:ℝ) ≤ l*(30*m/s) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    exact hle
  rw [← mul_assoc (l:ℝ),← mul_assoc (l:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle' (by positivity)) h.nonneg

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

open Real
theorem jump_many (hw : ∀ k, 0 ≤ w k) (p j t d : ℕ) :
    (t:ℝ)^d * u w p (j+d) ≤ u w (p+t*d) j := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,← Nat.add_assoc p,show j+d.succ = j+1+d by omega,pow_succ',mul_assoc]
    apply (mul_le_mul_of_nonneg_left (ih (j+1)) (Nat.cast_nonneg t)).trans
    exact (le_add_of_nonneg_left (un hw _ _)).trans (jump hw _ j t).2

theorem grow_many (hs : 16 ≤ s) (hp : s*j ≤ N) (hN : N < 1811*s*(j+1)-s) (d : ℕ) :
    ((N+s*d).choose (j+d) : ℝ) ≤ (1811*s*exp 2)^d * (N.choose j : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc j,pow_succ',mul_assoc]
    apply (inc_large hs (by rw [mul_add];omega) ?_).trans
    · exact mul_le_mul_of_nonneg_left ih (by positivity)
    rw [show j+d+1 = j+1+d by omega,mul_add,mul_assoc 1811 s d]
    omega

theorem far_bound (h : Setup w n s q M) (hj : wide n s q j)
    (hmax : n-q < 1810*s*(j+1)) (hd : s*(j+d) ≤ q) :
    wt w (face n (q-s*(j+d)) (j+d)) ≤ (1/7:ℝ)^d * M := by
  have hs := h.hs
  have hn := h.hn
  have h1 := hj.1
  have h2 := hj.2
  let p := q-s*(j+d)
  let t := s/16
  let N := n-(q-s*j)
  have hp : p+s*d = q-s*j := by unfold p;rw [mul_add] at hd ⊢;omega
  have hN : N+s*d = n-p := by unfold N;omega
  have hu : 0 < t ∧ 16*t ≤ s ∧ s ≤ 31*t := by unfold t;omega
  have h3 := Nat.mul_le_mul_right d hu.2.1
  rw [mul_assoc] at h3
  let v := s*d-t*d
  have hv : v ≤ q-s*j := by unfold v;omega
  have hv' : 16*v ≥ 15*s*d := by unfold v;rw [mul_assoc];omega
  have h4 := jump_many h.hw p j t d
  have h5 := h.dec j hj v hv
  rw [show q-s*j-v = p+t*d by unfold v;omega] at h5
  have h6 := grow_many hs (show s*j ≤ N by unfold N;omega) (by
    unfold N
    rw [mul_assoc 1811 s,mul_add,mul_one]
    rw [mul_assoc 1810 s,mul_add,mul_one] at hmax
    omega) d
  have h7 := h.top h1
  rw [face_wt w (by omega)] at h7
  rw [face_wt w (by omega),← hN]
  have ht : (0:ℝ) < t := by exact_mod_cast hu.1
  apply (mul_le_mul_iff_right₀ (pow_pos ht d)).mp
  rw [mul_left_comm]
  apply (mul_le_mul h6 (h4.trans h5) (mul_nonneg (by positivity) (un h.hw _ _)) (by positivity)).trans
  rw [mul_pow,← exp_nat_mul,mul_comm (d:ℝ) 2]
  have hh := mul_le_mul (avoid_big hs hv') h7
    (mul_nonneg (by positivity) (un h.hw _ _)) (by positivity)
  calc
    _ = (1811*(s:ℝ))^d * (exp (2*d) * (1-16/(s:ℝ))^v *
        ((N.choose j:ℝ) * u w (q-s*j) j)) := by ring
    _ ≤ (1811*(s:ℝ))^d * ((1/420000:ℝ)^d * M) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← mul_pow,← mul_assoc,← mul_pow]
      have hh' : (s:ℝ) ≤ 31*t := by exact_mod_cast hu.2.2
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) h.nonneg

theorem far_total (h : Setup w n s q M) (hf : Good n s q F) (hl : closedLeft F)
    (hbad : ∀ X ∈ F, ∀ i, wide n s q i → tail X (q-s*i) ≠ i) :
    wt w F ≤ M/6 := by
  let j := (n-q)/(1810*s)
  have hs := h.hs
  have hd : 0 < 1810*s := by omega
  have h1 : 1810*s*j ≤ n-q := Nat.mul_div_le _ _
  have h2 : n-q < 1810*s*(j+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  let A (k : ℕ) := if s*(j+(k+1)) ≤ q then face n (q-s*(j+(k+1))) (j+(k+1)) else ∅
  have sub : ∀ X ∈ F, ∃ k ∈ range (q+1), X ∈ A k := by
    intro X hx
    obtain ⟨i,hi,he⟩ := exact_boundary hf (by omega) hl hx
    have hji : j < i := by
      by_contra! hle
      exact hbad X hx i ⟨hi,(Nat.mul_le_mul_left _ hle).trans h1⟩ he
    have hle := Nat.mul_le_mul_right i (show 1 ≤ s by omega)
    rw [one_mul] at hle
    have hq : i ≤ q := hle.trans hi
    refine ⟨i-j-1,mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le (i-j) 1).trans ((Nat.sub_le i j).trans hq))),?_⟩
    unfold A
    rw [show j+(i-j-1+1) = i by omega,ite_eq_left hi]
    exact mem_face.mpr ⟨hf.row hx,he⟩
  apply (wcover h.hw sub).trans
  have hm := h.nonneg
  have he : ∀ k ∈ range (q+1), wt w (A k) ≤ M/7*(1/7:ℝ)^k := by
    intro k _
    unfold A
    split
    · rename_i hk
      have hj : s*j ≤ q := (Nat.mul_le_mul_left s (Nat.le_add_right _ _)).trans hk
      apply (far_bound h ⟨hj,h1⟩ h2 hk).trans
      rw [pow_succ]; exact le_of_eq (by ring)
    simp only [wt,sum_empty]
    positivity
  have hh := geo_bound (by norm_num) (by norm_num) (by positivity) _ he
  linarith

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

open Real
theorem powers (S : Row) (x : ℝ) :
    ∑ T ∈ S.powerset, x^T.card = (1+x)^S.card := by
  simpa [add_comm] using sum_pow_mul_eq_add_pow x 1 S

theorem moment (S : Row) (V : Row → Row) (f : Row → ℝ) (c x : ℝ)
    (hf : ∀ X, 0 ≤ f X) (hx : 0 ≤ x) (hv : ∀ X ∈ F, V X ⊆ S)
    (h : ∀ T ⊆ S, ∑ X ∈ F with T ⊆ V X, f X ≤ c^T.card * M)
    (hg : G ⊆ F) (hk : ∀ X ∈ G, k ≤ (V X).card) :
    (1+x)^k * ∑ X ∈ G, f X ≤ (1+x*c)^S.card * M := by
  have he (X : Row) (hX : X ∈ F) :
      (1+x)^(V X).card = ∑ T ∈ S.powerset, if T ⊆ V X then x^T.card else 0 := by
    rw [← powers,← sum_filter,show S.powerset.filter (fun T => T ⊆ V X) = (V X).powerset by
      ext T
      simp only [mem_filter,mem_powerset]
      exact and_iff_right_of_imp fun ht => ht.trans (hv _ hX)]
  rw [mul_sum,← powers S,sum_mul]
  calc
    _ ≤ ∑ X ∈ F, (∑ T ∈ S.powerset, if T ⊆ V X then x^T.card else 0) * f X := by
      apply (sum_le_sum (s := G) (g := fun X => (∑ T ∈ S.powerset,
        if T ⊆ V X then x^T.card else 0) * f X) ?_).trans
      · exact sum_le_sum_of_subset_of_nonneg hg fun X hX _ => by
          rw [← he _ hX];exact mul_nonneg (by positivity) (hf _)
      intro X hX
      rw [← he _ (hg hX)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (hk _ hX)) (hf X)
    _ ≤ _ := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_le_sum fun T ht => ?_
      have h1 := mul_le_mul_of_nonneg_left (h T (mem_powerset.mp ht))
        (pow_nonneg hx T.card)
      rw [mul_pow,mul_assoc]
      simpa only [sum_filter,mul_sum,mul_ite,ite_mul,mul_zero,zero_mul] using h1

theorem core_moment (h : Setup w n s q M) (hj : wide n s q j) (hp : p = q-s*j)
    (hS : P ⊆ range p) (he : P.card = s/2*(d+1))
    (hg : G ⊆ (range p).powerset) (hk : ∀ X ∈ G, (X ∩ P).card ≤ d) :
    ∑ X ∈ G, w (X.card+j) ≤ (1/128:ℝ)*(1/32:ℝ)^d*u w p j := by
  have hs := h.hs
  have hs' : (16:ℝ) ≤ s := by exact_mod_cast hs
  have sp : 0 < (s:ℝ) := by linarith
  let c : ℝ := 1-16/s
  have cap (T : Row) (ht : T ⊆ P) :
      ∑ X ∈ (range p).powerset with T ⊆ P \ X, w (X.card+j) ≤ c^T.card*u w p j := by
    have hh : ((range p).powerset.filter fun X => T ⊆ P \ X) = (range p \ T).powerset := by
      ext X
      simp only [mem_filter,mem_powerset]
      grind
    rw [hh,u_any,card_sdiff_of_subset (ht.trans hS),card_range,hp]
    have hh' := card_le_card (ht.trans hS)
    rw [card_range,hp] at hh'
    exact h.dec _ hj _ hh'
  have hle : d ≤ P.card := by
    have hv := Nat.mul_le_mul_right (d+1) (show 1 ≤ s/2 by omega)
    rw [one_mul] at hv;omega
  have hm := moment P (fun X => P \ X) (fun X => w (X.card+j)) c 3 (fun _ => h.hw _)
    (by norm_num) (fun _ _ => sdiff_subset) cap hg (k := P.card-d) (by
      intro X hX
      have hc := card_sdiff_add_card_inter P X
      rw [inter_comm] at hc
      have := hk X hX
      omega)
  have h0 : 0 ≤ 1+ -(12/(s:ℝ)) := by
    rw [← sub_eq_add_neg]
    exact sub_nonneg.mpr ((div_le_one sp).mpr (by linarith))
  have hv : (1+ -(12/(s:ℝ)))^P.card ≤ (1/128:ℝ)^(d+1) := by
    apply (epow h0 _).trans
    apply exp_cut 5 (d+1) _ (Or.inr (by norm_num))
    have h1 : 5*s ≤ 12*(s/2) := by omega
    have h2 := Nat.mul_le_mul_right (d+1) h1
    rw [mul_assoc 12,← he] at h2
    have h3 : (5:ℝ)*s*(d+1) ≤ 12*P.card := by exact_mod_cast h2
    push_cast
    field_simp
    linarith
  rw [show 1+3*c = (1+3)*(1+ -(12/(s:ℝ))) by unfold c;ring,mul_pow] at hm
  conv_rhs at hm => lhs;lhs;rw [← Nat.sub_add_cancel hle,pow_add]
  rw [mul_assoc,mul_assoc] at hm
  have h4 := (mul_le_mul_iff_right₀ (show (0:ℝ) < (1+3)^(P.card-d) by positivity)).mp hm
  apply h4.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (un h.hw _ _)
  apply (mul_le_mul_of_nonneg_left hv (pow_nonneg (show (0:ℝ) ≤ 1+3 by norm_num) d)).trans
  rw [pow_succ,← mul_assoc,← mul_pow]
  ring_nf
  exact le_rfl

theorem fix_count (hp : P.card = N) (ht : X ⊆ P)
    (hj : j ≤ N) {c : ℝ} (hc : 0 ≤ c) (h1 : (j:ℝ) ≤ c*N) (h2 : c ≤ 1) :
    (((powersetCard j P).filter fun Y => X ⊆ Y).card : ℝ) ≤ c^X.card * N.choose j := by
  by_cases hk : X.card ≤ j
  · have hc' : (((powersetCard j P).filter fun Y => X ⊆ Y).card) ≤
        (N-X.card).choose (j-X.card) := by
      rw [← hp,← card_sdiff_of_subset ht,← card_powersetCard]
      apply card_le_card_of_injOn (fun Y => Y \ X)
      · intro Y hY
        obtain ⟨hY,hX⟩ := mem_filter.mp hY
        obtain ⟨hy,hj⟩ := mem_powersetCard.mp hY
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hy Subset.rfl,by rw [card_sdiff_of_subset hX,hj]⟩
      intro Y hY Z hZ he
      obtain ⟨_,hY⟩ := mem_filter.mp hY
      obtain ⟨_,hZ⟩ := mem_filter.mp hZ
      change Y \ X = Z \ X at he
      rw [← sdiff_union_of_subset hY,he,sdiff_union_of_subset hZ]
    apply (Nat.cast_le.mpr hc').trans
    suffices hh : ∀ i ≤ j, ((N-i).choose (j-i) : ℝ) ≤ c^i * N.choose j from hh _ hk
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have h3 := Nat.add_one_mul_choose_eq (N-(i+1)) (j-(i+1))
      rw [show N-(i+1)+1 = N-i by omega,show j-(i+1)+1 = j-i by omega] at h3
      have he : ((N-(i+1)).choose (j-(i+1)):ℝ) * (N-i:ℕ) =
          ((N-i).choose (j-i):ℝ) * (j-i:ℕ) := by rw [mul_comm];exact_mod_cast h3
      have h4 : ((j-i:ℕ):ℝ) ≤ c*(N-i:ℕ) := by
        rw [Nat.cast_sub (by omega : i ≤ j),Nat.cast_sub (by omega : i ≤ N)]
        linarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) i)]
      rw [pow_succ',mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih (by omega)) hc)
      apply (mul_le_mul_iff_left₀ (show (0:ℝ) < (N-i:ℕ) by exact_mod_cast (show 0 < N-i by omega))).mp
      rw [he,mul_right_comm, mul_comm (c * _)]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have he : ((powersetCard j P).filter fun Y => X ⊆ Y) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro Y hY
    exact hk ((card_le_card (mem_filter.mp hY).2).trans_eq
      (mem_powersetCard.mp (mem_filter.mp hY).1).2)
  rw [he,card_empty,Nat.cast_zero]
  positivity

theorem outer_moment (hs : 16 ≤ s) (hP : 1800*s*j ≤ P.card)
    (hS : X ⊆ P) (hc : X.card ≤ 8*s*(d+1))
    (hg : G ⊆ powersetCard j P) (hk : ∀ Y ∈ G, d+1 ≤ (Y ∩ X).card) :
    (G.card : ℝ) ≤ (1/75:ℝ)*(1/32:ℝ)^d * P.card.choose j := by
  have hs' : (16:ℝ) ≤ s := by exact_mod_cast hs
  let c : ℝ := 1/(1800*s)
  have h0 : 0 < (s:ℝ) := by linarith
  have cp : 0 ≤ c := by unfold c; positivity
  have h1 : (j:ℝ) ≤ c*P.card := by
    unfold c
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast hP
  have h2 : c ≤ 1 := by unfold c;rw [div_le_iff₀ (by positivity)];linarith
  have hj : j ≤ P.card := (show j ≤ 1800*s*j by
    simpa using Nat.mul_le_mul_right j (show 1 ≤ 1800*s by omega)).trans hP
  have hit (T : Row) (ht : T ⊆ X) :
      ∑ Y ∈ powersetCard j P with T ⊆ Y ∩ X, (1:ℝ) ≤ c^T.card * P.card.choose j := by
    simp only [sum_const,nsmul_eq_mul,mul_one]
    apply le_trans _ (fix_count rfl (ht.trans hS) hj cp h1 h2)
    exact Nat.cast_le.mpr (card_le_card fun _ hy =>
      mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.trans inter_subset_left⟩)
  have hh := moment X (fun Y => Y ∩ X) (fun _ => 1) c 224 (by simp) (by norm_num)
    (fun _ _ => inter_subset_right) hit hg hk
  simp only [sum_const,nsmul_eq_mul,mul_one,show (1+224:ℝ) = 225 by norm_num] at hh
  have hv : (1+224*c)^X.card ≤ (3:ℝ)^(d+1) := by
    apply (epow (by positivity) _).trans
    apply le_trans _ (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le (d+1))
    rw [← exp_nat_mul,exp_le_exp]
    have h3 : (X.card:ℝ) ≤ 8*s*(d+1) := by exact_mod_cast hc
    unfold c
    push_cast
    field_simp
    linarith [mul_nonneg h0.le (Nat.cast_nonneg (α := ℝ) d)]
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 225^(d+1) by positivity)).mp
  apply hh.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply hv.trans
  rw [pow_succ,pow_succ]
  have hle := pow_le_pow_left₀ (show (0:ℝ) ≤ 3 by norm_num)
    (show (3:ℝ) ≤ 225*(1/32) by norm_num) d
  rw [mul_pow] at hle
  linarith

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

def innerOK (s p d : ℕ) (X : Row) :=
  ∀ k, s/2*k ≤ p → k ≤ tail X (p-s/2*k)+d
def outerOK (s p d : ℕ) (Y : Row) :=
  ∀ a, 8*s*(Y ∩ range a).card ≤ a-p+8*s*d

def badIn (s p d : ℕ) := (range p).powerset.filter (fun X => ¬ innerOK s p d X)
def badOut (s p j d : ℕ) (P : Row) :=
  (powersetCard j P).filter (fun Y => ¬ outerOK s p d Y)

theorem bad_inner (h : Setup w n s q M) (hj : wide n s q j) (hp : p = q-s*j) (d : ℕ) :
    wt (fun k => w (k+j)) (badIn s p d) ≤ 1/120*(1/32:ℝ)^d*u w p j := by
  have hs := h.hs
  let A (r : ℕ) := if s/2*(d+r+1) ≤ p then
    (range p).powerset.filter (fun X => tail X (p-s/2*(d+r+1)) ≤ d+r) else ∅
  have hb : ∀ X ∈ badIn s p d, ∃ r ∈ range (p+1), X ∈ A r := by
    intro X hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    unfold innerOK at hn
    push Not at hn
    obtain ⟨k,hk,hh⟩ := hn
    have hle := Nat.mul_le_mul_right k (show 1 ≤ s/2 by omega)
    rw [one_mul] at hle
    refine ⟨k-d-1,mem_range.mpr (by omega),?_⟩
    unfold A
    rw [show d+(k-d-1)+1 = k by omega,ite_eq_left hk]
    exact mem_filter.mpr ⟨hx,by omega⟩
  have hu := un h.hw p j
  apply (wcover (w := fun k => w (k+j)) (fun _ => h.hw _) hb).trans
  have hv : ∀ r ∈ range (p+1), wt (fun k => w (k+j)) (A r) ≤
      (1/128*(1/32:ℝ)^d*u w p j)*(1/32)^r := by
    intro r _
    unfold A
    split
    · rename_i he
      let P := range p \ range (p-s/2*(d+r+1))
      have heq : P.card = s/2*(d+r+1) := by
        unfold P
        rw [card_sdiff_of_subset (range_mono (Nat.sub_le _ _)),card_range,card_range];omega
      rw [show 1/128*(1/32:ℝ)^d*u w p j*(1/32)^r =
        1/128*(1/32:ℝ)^(d+r)*u w p j by rw [pow_add];ring]
      apply core_moment h hj hp (show P ⊆ range p from sdiff_subset) heq (filter_subset _ _)
      intro X hx
      apply le_trans _ (mem_filter.mp hx).2
      exact card_le_card fun a ha => mem_sdiff.mpr
        ⟨(mem_inter.mp ha).1,(mem_sdiff.mp (mem_inter.mp ha).2).2⟩
    simp only [wt,sum_empty]
    positivity
  have he := geo_bound (by norm_num) (by norm_num) (by positivity) _ hv
  linarith [mul_nonneg (show (0:ℝ) ≤ (1/32)^d by positivity) hu]

theorem bad_outer (hs : 16 ≤ s) (hP : 1800*s*j ≤ P.card)
    (hle : ∀ a ∈ P, p ≤ a) (d : ℕ) :
    ((badOut s p j d P).card:ℝ) ≤ 1/70*(1/32:ℝ)^d*P.card.choose j := by
  let T := fun r => P ∩ range (p+8*s*(d+r+1))
  let A := fun r => (powersetCard j P).filter fun Y => d+r+1 ≤ (Y ∩ T r).card
  have hb : badOut s p j d P ⊆ (range (j+1)).biUnion A := by
    intro Y hy
    obtain ⟨hy,hn⟩ := mem_filter.mp hy
    unfold outerOK at hn
    push Not at hn
    obtain ⟨a,ha⟩ := hn
    let k := (Y ∩ range a).card
    have hk : d < k := by
      by_contra! h
      have := Nat.mul_le_mul_left (8*s) h
      change _ < 8*s*k at ha
      omega
    have hk' : k ≤ j := (card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp hy).2
    refine mem_biUnion.mpr ⟨k-d-1,mem_range.mpr (by omega),mem_filter.mpr ⟨hy,?_⟩⟩
    unfold T
    rw [show d+(k-d-1)+1 = k by omega]
    change _ < 8*s*k at ha
    apply card_le_card
    intro x hx
    obtain ⟨hyx,hxa⟩ := mem_inter.mp hx
    have hv := mem_range.mp hxa
    exact mem_inter.mpr ⟨hyx,mem_inter.mpr ⟨(mem_powersetCard.mp hy).1 hyx,
      mem_range.mpr (by omega)⟩⟩
  have hv : ∀ r ∈ range (j+1), ((A r).card : ℝ) ≤
      (1/75*(1/32:ℝ)^d*P.card.choose j)*(1/32)^r := by
    intro r _
    have hc : (T r).card ≤ 8*s*(d+r+1) := by
      have hsub : T r ⊆ range (p+8*s*(d+r+1)) \ range p := by
        intro a ha
        exact mem_sdiff.mpr ⟨(mem_inter.mp ha).2,
          mt mem_range.mp (not_lt.mpr (hle _ (mem_inter.mp ha).1))⟩
      apply (card_le_card hsub).trans
      rw [card_sdiff_of_subset (range_mono (Nat.le_add_right _ _)),card_range,card_range]
      omega
    apply (outer_moment hs hP (show T r ⊆ P from inter_subset_left) hc
      (show A r ⊆ _ from filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2)).trans
    rw [pow_add]
    exact le_of_eq (by ring)
  have he := geo_bound (by norm_num) (by norm_num) (by positivity) _ hv
  have h0 : ((badOut s p j d P).card:ℝ) ≤ ∑ r ∈ range (j+1), ((A r).card:ℝ) := by
    exact_mod_cast (card_le_card hb).trans card_biUnion_le
  linarith [show (0:ℝ) ≤ (1/32:ℝ)^d*P.card.choose j by positivity]

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

def inRows (s p d : ℕ) := (range p).powerset \ badIn s p d
def outRows (s p j d : ℕ) (P : Row) := powersetCard j P \ badOut s p j d P
def box (n p j : ℕ) (I O : Fam) :=
  (face n p j).filter fun X => X ∩ range p ∈ I ∧ X \ range p ∈ O

theorem box_wt (hp : p ≤ n) (hi : F ⊆ (range p).powerset)
    (ho : G ⊆ powersetCard j (range n \ range p)) (w : ℕ → ℝ) :
    wt w (box n p j F G) = G.card * wt (fun k => w (k+j)) F := by
  have h := face_bij (range_mono hp) w j (fun X => X ∈ F) (fun Y => Y ∈ G)
  have hi' [hdec : DecidablePred (fun X => X ∈ F)] : @filter _ (fun X => X ∈ F) hdec (range p).powerset = F := by
    ext X
    exact mem_filter.trans (and_iff_right_of_imp (fun ht => hi ht))
  have ho' [hdec : DecidablePred (fun X => X ∈ G)] : @filter _ (fun X => X ∈ G) hdec (powersetCard j (range n \ range p)) = G := by
    ext X
    exact mem_filter.trans (and_iff_right_of_imp (fun ht => ho ht))
  simp only [@hi',@ho'] at h
  apply Eq.trans _ h
  unfold box face tail
  congr

theorem tail_core (he : tail X p = j) (ha : a ≤ p) :
    tail X a = tail (X ∩ range p) a + j := by
  have h1 : X \ range a = ((X ∩ range p) \ range a) ∪ (X \ range p) := by
    have := range_mono ha
    ext
    grind
  have hd : Disjoint ((X ∩ range p) \ range a) (X \ range p) :=
    disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp (mem_sdiff.mp h1).1).2
  rw [tail,h1,card_union_of_disjoint hd,← he]
  rfl

theorem box_fit (hx : X ∈ box n p j (inRows s p d) (outRows s p j d P)) :
    fits s p j d X := by
  obtain ⟨hx,hi,ho⟩ := mem_filter.mp hx
  have he := (mem_face.mp hx).2
  have hv : innerOK s p d (X ∩ range p) := by
    by_contra hn
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hn⟩)
  have hu : outerOK s p d (X \ range p) := by
    by_contra hn
    exact (mem_sdiff.mp ho).2 (mem_filter.mpr ⟨(mem_sdiff.mp ho).1,hn⟩)
  refine ⟨he,?_,?_⟩
  · intro k hk
    rw [tail_core he (Nat.sub_le _ _)]
    have := hv k hk
    omega
  intro a
  by_cases ha : a ≤ p
  · have h1 := he.ge.trans (tail_mono _ ha)
    exact Nat.add_le_add (le_max_right _ _) (Nat.mul_le_mul_left _ (by omega))
  have hev := card_sdiff_add_card_inter (X \ range p) (range a)
  rw [show (X \ range p) \ range a = X \ range a by
    have := range_mono (le_of_not_ge ha)
    ext;grind] at hev
  change tail X a + _ = tail X p at hev
  rw [he] at hev
  have h1 := congrArg (fun u => 8*s*u) hev
  rw [mul_add] at h1
  rw [mul_add _ (tail X a)]
  have := hu a
  omega

theorem out_good (hs : 16 ≤ s) (hP : 1800*s*j ≤ P.card)
    (hle : ∀ a ∈ P, p ≤ a) (d : ℕ) :
    (1-1/70*(1/32:ℝ)^d)*P.card.choose j ≤ (outRows s p j d P).card := by
  have he : (outRows s p j d P).card + (badOut s p j d P).card = P.card.choose j := by
    rw [outRows,card_sdiff_of_subset (show badOut s p j d P ⊆ _ from filter_subset _ _)]
    have := card_le_card (show badOut s p j d P ⊆ powersetCard j P from filter_subset _ _)
    rw [card_powersetCard] at this ⊢
    omega
  have he' := congrArg (fun i : ℕ => (i:ℝ)) he
  push_cast at he'
  linarith [bad_outer hs hP hle d]

theorem in_good (h : Setup w n s q M) (hj : wide n s q j) (hp : p = q-s*j) (d : ℕ) :
    (1-1/120*(1/32:ℝ)^d)*u w p j ≤ wt (fun k => w (k+j)) (inRows s p d) := by
  have he : wt (fun k => w (k+j)) (inRows s p d) + wt (fun k => w (k+j)) (badIn s p d)
      = u w p j := ws _ (filter_subset _ _)
  linarith [bad_inner h hj hp d]

theorem failed_fit (h : Setup w n s q M) (hj : wide n s q j) (hp : p = q-s*j)
    (hh : ∀ X ∈ F, X ∈ face n p j ∧ ¬ fits s p j d X) :
    wt w F ≤ M/40 * (1/32:ℝ)^d := by
  let P := range n \ range p
  have hn := h.hn
  have hp' : p ≤ n := by omega
  have hp'' : P.card = n-p := by
    unfold P;rw [card_sdiff_of_subset (range_mono hp'),card_range,card_range]
  have h0 := hj.2
  have ho : 1800*s*j ≤ P.card := by rw [hp''];rw [mul_assoc 1800];rw [mul_assoc 1810] at h0;omega
  have hl : ∀ a ∈ P, p ≤ a := fun _ ha =>
    le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp ha).2)
  let B := box n p j (inRows s p d) (outRows s p j d P)
  have hs : B ⊆ face n p j := filter_subset _ _
  have hf : F ⊆ face n p j \ B :=
    fun X hx => mem_sdiff.mpr ⟨(hh X hx).1,fun hX => (hh X hx).2 (box_fit hX)⟩
  have he := ws w hs
  have hb : wt w B = (outRows s p j d P).card * wt (fun k => w (k+j)) (inRows s p d) :=
    box_wt hp' sdiff_subset sdiff_subset w
  have hv : (1/32:ℝ)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hu := un h.hw p j
  have hq := mul_le_mul (out_good h.hs ho hl d) (in_good h hj hp d)
    (mul_nonneg (by linarith) hu) (by positivity)
  rw [← hb,hp'',mul_mul_mul_comm,← face_wt w hp'] at hq
  have ht : wt w (face n p j) ≤ M := by rw [hp];exact h.top hj.1
  have hnum : 1-1/40*(1/32:ℝ)^d ≤
      (1-1/70*(1/32:ℝ)^d)*(1-1/120*(1/32:ℝ)^d) := by
    nlinarith [sq_nonneg ((1/32:ℝ)^d),show 0 ≤ (1/32:ℝ)^d by positivity]
  linarith [wm h.hw hf,(mul_le_mul_of_nonneg_right hnum (wn h.hw _)).trans hq,
    mul_le_mul_of_nonneg_left ht (show 0 ≤ (1/32:ℝ)^d by positivity)]

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

def act (F : Fam) (n s q d : ℕ) := (range (q+1)).filter fun j =>
  wide n s q j ∧ ∃ X ∈ F, fits s (q-s*j) j (d+1) X

def poor (F : Fam) (n s q d : ℕ) := F.filter fun X =>
  ∃ j ∈ act F n s q d, tail X (q-s*j) = j ∧ ¬ fits s (q-s*j) j d X

theorem act_small (hf : Good n s q F) (hl : closedLeft F)
    (hs : 16 ≤ s) (d : ℕ) : (act F n s q d).card ≤ 6*(d+1) := by
  let I := act F n s q d
  by_cases hi : I.Nonempty
  · let i := I.min' hi
    obtain ⟨_,hwi,X,hx,hX⟩ := mem_filter.mp (show i ∈ act F n s q d from min'_mem I hi)
    rw [← card_range (6*(d+1))]
    apply card_le_card_of_injOn (fun j => j-i)
    · intro j hj
      obtain ⟨_,hwj,Y,hy,hY⟩ := mem_filter.mp hj
      have := close_indices hf hl hs hwi.1 hwj.1 hx hy hX hY (by omega)
      exact mem_range.mpr (show j-i < 6*(d+1) by omega)
    intro j hj k hk he
    have hj' : i ≤ j := min'_le I j hj
    have hk' : i ≤ k := min'_le I k hk
    change j-i = k-i at he
    omega
  change I.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp hi,card_empty]
  omega

theorem poor_bound (h : Setup w n s q M) (hf : Good n s q F) (hl : closedLeft F)
    (d : ℕ) : wt w (poor F n s q d) ≤ (6*M/40)*(1/16:ℝ)^d := by
  let A (j : ℕ) := (face n (q-s*j) j).filter fun X => ¬ fits s (q-s*j) j d X
  have sub : ∀ X ∈ poor F n s q d, ∃ j ∈ act F n s q d, X ∈ A j := by
    intro X hx
    obtain ⟨hx,j,hj,he,hn⟩ := mem_filter.mp hx
    exact ⟨j,hj,mem_filter.mpr ⟨mem_face.mpr ⟨hf.row hx,he⟩,hn⟩⟩
  apply (wcover h.hw sub).trans
  have hm := h.nonneg
  have hle (j) (hj : j ∈ act F n s q d) : wt w (A j) ≤ M/40*(1/32:ℝ)^d :=
    failed_fit h (mem_filter.mp hj).2.1 rfl (fun _ hx => mem_filter.mp hx)
  apply (sum_le_sum hle).trans
  rw [sum_const,nsmul_eq_mul]
  have hp : ((act F n s q d).card:ℝ) ≤ 6*2^d := by
    have hv : d+1 ≤ 2^d := by
      clear sub hle A
      induction d with
      | zero => simp
      | succ i ih => rw [pow_succ];omega
    exact_mod_cast (act_small hf hl h.hs d).trans (Nat.mul_le_mul_left 6 hv)
  apply (mul_le_mul_of_nonneg_right hp (by positivity)).trans
  rw [show (1/16:ℝ) = 2*(1/32) by norm_num,mul_pow]
  exact le_of_eq (by ring)

theorem far_part (h : Setup w n s q M) (hf : F ⊆ space n) (hl : ∀ X ∈ F, ∃ i, s*i ≤ q ∧ tail X (q-s*i) = i)
    (hbad : ∀ X ∈ F, ∀ i, wide n s q i → tail X (q-s*i) ≠ i) :
    wt w F ≤ M/6 := by
  let j := (n-q)/(1810*s)
  have hs := h.hs
  have hd : 0 < 1810*s := by omega
  have h1 : 1810*s*j ≤ n-q := Nat.mul_div_le _ _
  have h2 : n-q < 1810*s*(j+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  let A (k : ℕ) := if s*(j+(k+1)) ≤ q then face n (q-s*(j+(k+1))) (j+(k+1)) else ∅
  have sub : ∀ X ∈ F, ∃ k ∈ range (q+1), X ∈ A k := by
    intro X hx
    obtain ⟨i,hi,he⟩ := hl X hx
    have hji : j < i := by
      by_contra! hle
      exact hbad X hx i ⟨hi,(Nat.mul_le_mul_left _ hle).trans h1⟩ he
    have hle := Nat.mul_le_mul_right i (show 1 ≤ s by omega)
    rw [one_mul] at hle
    have hq : i ≤ q := hle.trans hi
    refine ⟨i-j-1,mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le (i-j) 1).trans ((Nat.sub_le i j).trans hq))),?_⟩
    unfold A
    rw [show j+(i-j-1+1) = i by omega,ite_eq_left hi]
    exact mem_face.mpr ⟨mem_powerset.mp (hf hx),he⟩
  apply (wcover h.hw sub).trans
  have hm := h.nonneg
  have he : ∀ k ∈ range (q+1), wt w (A k) ≤ M/7*(1/7:ℝ)^k := by
    intro k _
    unfold A
    split
    · rename_i hk
      have hj : s*j ≤ q := (Nat.mul_le_mul_left s (Nat.le_add_right _ _)).trans hk
      apply (far_bound h ⟨hj,h1⟩ h2 hk).trans
      rw [pow_succ]; exact le_of_eq (by ring)
    simp only [wt,sum_empty]
    positivity
  have hh := geo_bound (by norm_num) (by norm_num) (by positivity) _ he
  linarith

theorem locate (h : Setup w n s q M) (hf : Good n s q F) (hl : closedLeft F)
    (hm : M < 3*wt w F) :
    ∃ j, wide n s q j ∧ ∃ X ∈ F, fits s (q-s*j) j 0 X := by
  by_contra! hn
  let H := F.filter fun X => ∀ i, wide n s q i → tail X (q-s*i) ≠ i
  let G := F \ H
  have hs := h.hs
  have hH : wt w H ≤ M/6 := by
    have far_cover : ∀ X ∈ H, ∃ i, s*i ≤ q ∧ tail X (q-s*i) = i :=
      fun _ hx => exact_boundary hf (by omega) hl (mem_filter.mp hx).1
    exact far_part h (show H ⊆ space n from (filter_subset _ _).trans hf.1)
      far_cover (fun _ hx => (mem_filter.mp hx).2)
  have hG : ∀ X ∈ G, ∃ d ∈ range (q+1), X ∈ poor F n s q d := by
    intro X hx
    obtain ⟨hx,hn'⟩ := mem_sdiff.mp hx
    have hn0 : ¬ ∀ i, wide n s q i → tail X (q-s*i) ≠ i :=
      fun hv => hn' (mem_filter.mpr ⟨hx,hv⟩)
    push Not at hn0
    obtain ⟨i,hi,he⟩ := hn0
    have hiq : i ≤ q := (show i ≤ s*i by simpa using Nat.mul_le_mul_right i (show 1 ≤ s by omega)).trans hi.1
    have hq : fits s (q-s*i) i (q+1) X := by
      refine ⟨he,?_,?_⟩
      · intro k hk
        have hv := Nat.mul_le_mul_right k (show 1 ≤ s/2 by omega)
        rw [one_mul] at hv
        exact Nat.add_le_add (he.ge.trans (tail_mono _ (Nat.sub_le _ _))) ((hv.trans hk).trans ((Nat.sub_le q (s*i)).trans (Nat.le_succ _)))
      intro a
      exact Nat.add_le_add (le_max_right _ _) (Nat.mul_le_mul_left _ (by omega))
    have he' : ∃ d, fits s (q-s*i) i d X := ⟨_,hq⟩
    have h0 := Nat.find_spec he'
    have h1 := Nat.find_min' he' hq
    have h2 : Nat.find he' ≠ 0 := fun h0' => hn i hi X hx (h0' ▸ h0)
    refine ⟨Nat.find he'-1,mem_range.mpr (by omega),mem_filter.mpr ⟨hx,i,?_,he,
      Nat.find_min he' (by omega)⟩⟩
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hi,X,hx,by rwa [Nat.sub_add_cancel (by omega)]⟩
  have hp := wcover h.hw hG
  have h0 := h.nonneg
  have hv := geo_bound (by norm_num) (by norm_num) (by positivity) (q+1)
    (f := fun d => wt w (poor F n s q d)) (fun d _ => poor_bound h hf hl d)
  have hw : wt w G + wt w H = wt w F := ws _ (filter_subset _ _)
  linarith

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

def picked (s p m : ℕ) := (inRows s p 0).filter fun X => m ≤ p → 0 < tail X (p-m)

theorem in_spec : X ∈ inRows s p d ↔ X ⊆ range p ∧ innerOK s p d X := by
  simp [inRows,badIn];tauto

theorem picked_sub (s p m : ℕ) : picked s p m ⊆ (range p).powerset :=
  (filter_subset _ _).trans sdiff_subset

theorem last_hit (hw : ∀ k, 0 ≤ w k) (hp : s/2 ≤ p) (hm : m ≤ s/2) :
    (m:ℝ) * wt w (inRows s p 0 \ picked s p m) ≤ (s/2:ℕ)*wt w (picked s p m) := by
  let S := range p \ range (p-m)
  let T := range p \ range (p-s/2)
  let A := inRows s p 0 \ picked s p m
  let B := picked s p m
  have ht : T.card = s/2 := by
    unfold T;rw [card_sdiff_of_subset (range_mono (Nat.sub_le _ _)),card_range,card_range];omega
  have hs : S.card = m := by
    unfold S;rw [card_sdiff_of_subset (range_mono (Nat.sub_le _ _)),card_range,card_range];omega
  have hst : S ⊆ T := sdiff_subset_sdiff Subset.rfl (range_mono (by omega))
  have hA (X) (hx : X ∈ A) : (X ⊆ range p ∧ innerOK s p 0 X) ∧
      (∀ a ∈ S, a ∉ X) ∧ ∃ b ∈ T, b ∈ X := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hx,hh⟩ := in_spec.mp hi
    refine ⟨⟨hx,hh⟩,?_,?_⟩
    · intro a ha h
      exact hn (mem_filter.mpr ⟨hi,fun _ => card_pos.mpr
        ⟨a,mem_sdiff.mpr ⟨h,(mem_sdiff.mp ha).2⟩⟩⟩)
    have h1 := hh 1 (by simpa)
    rw [mul_one,Nat.add_zero] at h1
    obtain ⟨b,hb⟩ := card_pos.mp h1
    exact ⟨b,sdiff_subset_sdiff hx Subset.rfl hb,(mem_sdiff.mp hb).1⟩
  let b := fun X => if hx : X ∈ A then Classical.choose (hA X hx).2.2 else 0
  have hb (X) (hx : X ∈ A) : b X ∈ T ∧ b X ∈ X := by
    unfold b
    rw [dite_eq_left hx]
    exact Classical.choose_spec (hA X hx).2.2
  let f := fun z : ℕ × Row => (b z.2,replacePt z.1 (b z.2) z.2)
  have prop (z : ℕ × Row) (hz : z ∈ S ×ˢ A) :
      f z ∈ T ×ˢ B ∧ (f z).2.card = z.2.card ∧ (f z).2 ∩ S = {z.1} ∧
      insert (f z).1 ((f z).2.erase z.1) = z.2 := by
    obtain ⟨a,X⟩ := z
    obtain ⟨ha,hx⟩ := mem_product.mp hz
    obtain ⟨⟨hr,ho⟩,hn,_⟩ := hA _ hx
    obtain ⟨hbt,hbx⟩ := hb _ hx
    have hna := hn a ha
    have had : a ≠ b X := by rintro h;exact hna (h.symm ▸ hbx)
    have hca : (replacePt a (b X) X).card = X.card := by
      rw [replacePt,card_insert_of_notMem (by simp [hna]),card_erase_add_one hbx]
    change (b X,replacePt a (b X) X) ∈ T ×ˢ B ∧ _
    refine ⟨mem_product.mpr ⟨hbt,mem_filter.mpr ⟨in_spec.mpr ⟨?_,?_⟩,?_⟩⟩,hca,?_,?_⟩
    · exact insert_subset (mem_sdiff.mp ha).1 ((erase_subset _ _).trans hr)
    · intro k hk
      by_cases hk' : k = 0
      · omega
      have hle : p-s/2*k ≤ p-s/2 := Nat.sub_le_sub_left
        (by simpa using Nat.mul_le_mul_left (s/2) (show 1 ≤ k by omega)) _
      have hnb := (mem_sdiff.mp hbt).2
      have hnt := (mem_sdiff.mp (hst ha)).2
      have he : replacePt a (b X) X ∩ range (p-s/2*k) = X ∩ range (p-s/2*k) := by
        have := range_mono hle
        unfold replacePt
        ext;grind
      have h1 := tail_add (replacePt a (b X) X) (p-s/2*k)
      rw [he,hca] at h1
      have h2 := tail_add X (p-s/2*k)
      have h3 : k ≤ tail X (p-s/2*k)+0 := ho k hk
      change k ≤ tail (replacePt a (b X) X) (p-s/2*k)+0
      change (replacePt a (b X) X).card = X.card at hca
      have h4 := tail_add (replacePt a (b X) X) (p-s/2*k)
      rw [he,hca] at h4
      omega
    · exact fun _ => card_pos.mpr ⟨a,mem_sdiff.mpr ⟨mem_insert_self _ _,(mem_sdiff.mp ha).2⟩⟩
    · change replacePt a (b X) X ∩ S = {a}
      unfold replacePt
      ext;grind
    · change insert (b X) ((replacePt a (b X) X).erase a) = X
      unfold replacePt;ext;grind
  have inj : Set.InjOn f (↑(S ×ˢ A) : Set (ℕ × Row)) := by
    intro z hz y hy e
    obtain ⟨_,_,h1,h2⟩ := prop z hz
    obtain ⟨_,_,g1,g2⟩ := prop y hy
    have he : z.1 = y.1 := singleton_inj.mp (by rw [← h1,e,g1])
    apply Prod.ext he
    rw [e,he,g2] at h2
    exact h2.symm
  have hle : ∑ z ∈ S ×ˢ A, w z.2.card ≤ ∑ z ∈ T ×ˢ B, w z.2.card :=
    sum_le_sum_of_injOn f inj (by
      intro z hz;obtain ⟨y,hy,rfl⟩ := mem_image.mp hz;exact (prop y hy).1)
      (fun z hz => by rw [(prop z hz).2.1]) (fun _ _ _ => hw _)
  rw [sum_product,sum_product] at hle
  dsimp only at hle
  rw [sum_const,sum_const,hs,ht,nsmul_eq_mul,nsmul_eq_mul] at hle
  exact hle

theorem picked_weight (h : Setup w n s q M) (hj : wide n s q j) (hp : p = q-s*j)
    (hm : m ≤ s/2) :
    9/10*((m:ℝ)/s)*u w p j ≤ wt (fun k => w (k+j)) (picked s p m) := by
  have hs := h.hs
  have hs' : (16:ℝ) ≤ s := by exact_mod_cast hs
  have sp : (0:ℝ) < s := by linarith
  have h1 : (m:ℝ)+(s/2:ℕ) ≤ s := by exact_mod_cast (show m+s/2 ≤ s by omega)
  have hu := un h.hw p j
  have hw : ∀ k, 0 ≤ w (k+j) := fun _ => h.hw _
  have hP := wn (w := fun k => w (k+j)) hw (picked s p m)
  apply (mul_le_mul_iff_right₀ sp).mp
  rw [← mul_assoc,← mul_assoc,mul_right_comm (s:ℝ),mul_div_cancel₀ _ sp.ne']
  by_cases he : s/2 ≤ p
  · have h2 := last_hit (w := fun k => w (k+j)) hw he hm
    have h3 := ws (fun k => w (k+j)) (show picked s p m ⊆ inRows s p 0 from filter_subset _ _)
    have h4 := in_good h hj hp 0
    have h5 : 9/10*u w p j ≤ wt (fun k => w (k+j)) (inRows s p 0) := by
      rw [pow_zero] at h4
      linarith
    rw [← h3] at h5
    linarith [mul_le_mul_of_nonneg_right h1 hP,
      mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) m)]
  have hA (X : Row) (hx : X ⊆ range p) : X ∈ inRows s p 0 := by
    apply in_spec.mpr
    refine ⟨hx,fun k hk => ?_⟩
    by_cases hk' : k = 0
    · omega
    have hv := Nat.mul_le_mul_left (s/2) (show 1 ≤ k by omega)
    rw [mul_one] at hv;omega
  by_cases hmp : m ≤ p
  · have heq : picked s p m = (range p).powerset \ (range (p-m)).powerset := by
      ext X
      rw [picked,mem_filter,mem_sdiff,mem_powerset,mem_powerset]
      simp only [hmp,true_implies,tail,card_pos,sdiff_nonempty]
      exact and_congr_left fun _ => ⟨fun hx => (in_spec.mp hx).1,hA X⟩
    have h2 : wt (fun k => w (k+j)) (picked s p m) + u w (p-m) j = u w p j := by
      rw [heq]
      exact ws (fun k => w (k+j)) (powerset_mono.mpr (range_mono (Nat.sub_le _ _)))
    have h3 : u w (p-m) j ≤ (1-16/(s:ℝ))^m*u w p j := by
      rw [hp] at hmp ⊢
      exact h.dec _ hj _ hmp
    have h4 : (1-16/(s:ℝ))^m ≤ 1-(m:ℝ)/s := by
      have h0 : 0 ≤ 1+ -(16/(s:ℝ)) := by rw [← sub_eq_add_neg];exact sub_nonneg.mpr ((div_le_one sp).mpr hs')
      rw [sub_eq_add_neg (1:ℝ) (16/s)]
      apply (epow h0 _).trans
      rw [mul_neg,Real.exp_neg,← one_div]
      have hle : (2:ℝ)*m ≤ s := by exact_mod_cast (show 2*m ≤ s by omega)
      have hh : 0 ≤ 1-(m:ℝ)/s := by rw [sub_nonneg,div_le_one sp];linarith
      rw [div_le_iff₀ (Real.exp_pos _)]
      apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hh)
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) m)]
    have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 hu)
    have h6 := mul_le_mul_of_nonneg_left h5 sp.le
    rw [← mul_assoc,mul_sub,mul_div_cancel₀ _ sp.ne'] at h6
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hu,congrArg (fun x : ℝ => (s:ℝ)*x) h2]
  have heq : picked s p m = (range p).powerset := by
    exact Subset.antisymm (picked_sub _ _ _) fun X hx =>
      mem_filter.mpr ⟨hA X (mem_powerset.mp hx),fun ht => False.elim (hmp ht)⟩
  rw [heq]
  change _ ≤ (s:ℝ)*u w p j
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (s/2)]) hu

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

theorem open_out (hs : 16 ≤ s) (hj : 1811*s*j ≤ n-p) (hb : b ≤ j)
    (hp : p ≤ n) :
    9/10*(1/2:ℝ)^b * (n-p).choose j ≤ (outRows s p j 0 (range n \ range (p+2*b))).card := by
  let P := range n \ range (p+2*b)
  rw [mul_assoc 1811] at hj
  have h1 := Nat.mul_le_mul_right j hs
  have hv : p+2*b ≤ n := by omega
  have he : P.card = n-p-2*b := by
    unfold P
    rw [card_sdiff_of_subset (range_mono hv),card_range,card_range]
    omega
  have h2 : 1810*s*j ≤ P.card := by rw [he,mul_assoc];omega
  have h3 : 1800*s*j ≤ P.card := by rw [he,mul_assoc];omega
  have ht : ∀ a ∈ P, p ≤ a := by
    intro a ha
    have hv := mt mem_range.mpr (mem_sdiff.mp ha).2
    omega
  apply le_trans _ (out_good hs h3 ht 0)
  have hg := inc_small hs h2 (show 2*b ≤ s*b from Nat.mul_le_mul_right _ (by omega))
  rw [show P.card+2*b = n-p by omega] at hg
  have hx : Real.exp ((b:ℝ)/100) ≤ (2:ℝ)^b := by
    rw [div_eq_mul_one_div,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    have h := Real.add_one_le_exp (-(1/100))
    rw [Real.exp_neg] at h
    exact (inv_le_inv₀ (show (0:ℝ) < 2 by norm_num) (Real.exp_pos (1/100))).mp (by linarith)
  apply (mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_right hx (by positivity)))
    (show 0 ≤ 9/10*(1/2:ℝ)^b by positivity)).trans
  rw [← mul_assoc, mul_assoc (9/10:ℝ),← mul_pow]
  norm_num
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem gap_box (h : Setup w n s q M) (hj : wide n s q j) (hp : p = q-s*j)
    (hm : m ≤ s/2) (hb : b ≤ j)
    (hno : ∀ X ∈ F, ¬ witness s p j m b X) :
    (4/5:ℝ)*(m/s)*(1/2:ℝ)^b*wt w (face n p j) ≤ wt w (model n s q j \ F) := by
  have hs := h.hs
  have hn := h.hn
  have hp' : p ≤ n := by omega
  have hn' : 1811*s*j ≤ n-p := by
    have h1 := hj.1
    have h2 := hj.2
    rw [mul_assoc 1811]
    rw [mul_assoc 1810] at h2
    omega
  let P := range n \ range (p+2*b)
  let O := outRows s p j 0 P
  let I := picked s p m
  have hO : O ⊆ powersetCard j (range n \ range p) := by
    intro Y hy
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_sdiff.mp hy).1
    exact mem_powersetCard.mpr ⟨hs.trans (sdiff_subset_sdiff Subset.rfl (range_mono (by omega))),hc⟩
  have hsub : box n p j I O ⊆ model n s q j \ F := by
    intro X hx
    obtain ⟨hf,hi,ho⟩ := mem_filter.mp hx
    have he := (mem_face.mp hf).2
    have hfit := box_fit (show X ∈ box n p j (inRows s p 0) (outRows s p j 0 P) from
      mem_filter.mpr ⟨hf,(mem_filter.mp hi).1,ho⟩)
    apply mem_sdiff.mpr
    refine ⟨by unfold model;rw [← hp];exact face_sub hf,fun hX => hno X hX ⟨⟨hfit,?_⟩,?_⟩⟩
    · intro hm'
      have ht := (mem_filter.mp hi).2 hm'
      rw [tail_core he (Nat.sub_le _ _)]
      omega
    · have h1 := (mem_powersetCard.mp (mem_sdiff.mp ho).1).1
      have hv : X \ range p ⊆ X \ range (p+2*b) :=
        fun a ha => mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp (h1 ha)).2⟩
      exact le_antisymm ((tail_mono _ (Nat.le_add_right _ _)).trans he.le)
        (he.ge.trans (card_le_card hv))
  apply le_trans _ (wm h.hw hsub)
  rw [box_wt hp' (picked_sub _ _ _) hO,face_wt w hp']
  have hu := un h.hw p j
  apply le_trans _ (mul_le_mul (open_out hs hn' hb hp') (picked_weight h hj hp hm)
    (by positivity) (by positivity))
  have hn0 : 0 ≤ ((m:ℝ)/s)*(1/2:ℝ)^b * ((n-p).choose j : ℝ) * u w p j := by positivity
  linarith

theorem low_faces (h : Setup w n s q M) (hj : wide n s q j) :
    wt w (model n s q j) ≤ wt w (face n (q-s*j) j) + M/389 := by
  let A (d : ℕ) := face n (q-s*j) (j-(d+1))
  let G := face n (q-s*j) j
  have hs : G ⊆ model n s q j := face_sub
  have hc : ∀ X ∈ model n s q j \ G, ∃ d ∈ range j, X ∈ A d := by
    intro X hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have hh := (mem_ball.mp hx).1
    have hv : tail X (q-s*j) ≤ j := (mem_ball.mp hx).2
    have hne : tail X (q-s*j) ≠ j := fun he => hn (mem_face.mpr ⟨hh,he⟩)
    exact ⟨j-tail X (q-s*j)-1,mem_range.mpr (by omega),mem_face.mpr ⟨hh,by omega⟩⟩
  have h0 := h.nonneg
  have hh : ∀ i ∈ range j, wt w (A i) ≤ M/390*(1/390:ℝ)^i := by
    intro i hi
    apply (less_face h hj (show i+1 ≤ j from mem_range.mp hi)).trans
    rw [pow_succ];exact le_of_eq (by ring)
  have he := geo_bound (by norm_num) (by norm_num) (by positivity) _ hh
  change _ ≤ wt w G + _
  linarith [wcover h.hw hc,ws w hs]

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

def scaleW (s m b : ℕ) := ((m:ℝ)/s)*(1/2:ℝ)^b

theorem outside_total (h : Setup w n s q M) (hj : wide n s q j) (hf : Good n s q F)
    (hl : closedLeft F) (hm : m ≤ s/2) (hm' : 0 < m) (hx : X ∈ F)
    (hX : witness s (q-s*j) j m b X) (hb : m = 1 ∨ b = 0) :
    wt w (F \ model n s q j) ≤ scaleW s m b*M/12 := by
  let A := fun r => (face n (q-s*j+width s m (b+1+r)) (j-(b+1+r))).filter
    fun Y => j-(b+1+r) < tail Y (q-s*j)
  have hc : ∀ Y ∈ F \ model n s q j, ∃ r ∈ range (j-b), Y ∈ A r := by
    intro Y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    have he : j < tail Y (q-s*j) := lt_of_not_ge fun he =>
      hn (mem_ball.mpr ⟨hf.row hy,he⟩)
    obtain ⟨d,hd,hd',hu⟩ := outside hf hl h.hs hj.1 rfl hm hm' hx hX hb hy he
    refine ⟨d-(b+1),mem_range.mpr (by omega),?_⟩
    unfold A
    rw [Nat.add_sub_of_le hd]
    exact mem_filter.mpr ⟨mem_face.mpr ⟨hf.row hy,hu⟩,by omega⟩
  have hm0 := h.nonneg
  have hs := h.hs
  have hp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hs0 : 0 ≤ scaleW s m b := by unfold scaleW;positivity
  have hv : ∀ r ∈ range (j-b), wt w (A r) ≤
      (30/390 * scaleW s m b * M)*(1/390:ℝ)^r := by
    intro r hr
    have hr' := mem_range.mp hr
    apply (outside_bound h hj (show b+1+r ≤ j by omega) (by omega) hm).trans
    rw [pow_add,pow_succ]
    unfold scaleW
    have hle := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/390 by norm_num)
      (show (1/390:ℝ) ≤ 1/2 by norm_num) b
    apply le_trans (b := 30*m/s*((1/2:ℝ)^b*(1/390)*(1/390)^r)*M)
    · gcongr
    exact le_of_eq (by ring)
  have he := geo_bound (by norm_num) (by norm_num) (by positivity) _ hv
  linarith [wcover h.hw hc,mul_nonneg hs0 hm0]

theorem small_score (hs : 16 ≤ s) (hm : m ≤ s/2) (b : ℕ) :
    0 ≤ scaleW s m b ∧ scaleW s m b ≤ 1/2 := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h1 : (2:ℝ)*m ≤ s := by exact_mod_cast (show 2*m ≤ s by omega)
  unfold scaleW
  refine ⟨by positivity,?_⟩
  apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans
  rw [div_le_iff₀ hp];linarith

theorem balance (h : Setup w n s q M) (hj : wide n s q j) (hm : m ≤ s/2)
    (h1 : wt w (F \ model n s q j) ≤ scaleW s m b*M/12)
    (h2 : 2/5*scaleW s m b*wt w (face n (q-s*j) j) ≤ wt w (model n s q j \ F)) :
    2*wt w (F \ model n s q j) ≤ M-wt w F := by
  obtain ⟨hs,hs'⟩ := small_score h.hs hm b
  have he := wc w F (model n s q j)
  by_cases ht : 5/8*M ≤ wt w (face n (q-s*j) j)
  · linarith [h.bound j hj.1,mul_le_mul_of_nonneg_left ht hs]
  linarith [mul_le_mul_of_nonneg_right hs' h.nonneg,wn h.hw (model n s q j \ F),
    low_faces h hj,h.nonneg]

theorem stability (h : Setup w n s q M) (hf : Good n s q F) (hl : closedLeft F) :
    ∃ j, wide n s q j ∧ 2*wt w (F \ model n s q j) ≤ M-wt w F := by
  by_cases ht : M < 3*wt w F
  case neg =>
    exact ⟨0,by simp [wide],by linarith [wm h.hw (show F \ model n s q 0 ⊆ F from sdiff_subset)]⟩
  obtain ⟨j,hj,X,hx,hX⟩ := locate h hf hl ht
  refine ⟨j,hj,?_⟩
  let p := q-s*j
  have hs := h.hs
  have hv : ∃ m, 0 < m ∧ ∃ Y ∈ F, witness s p j m 0 Y := by
    refine ⟨s/2,by omega,X,hx,⟨hX,?_⟩,?_⟩
    · intro hp
      simpa [p] using hX.2.1 1 (by simpa [p] using hp)
    simpa [p] using hX.1
  let m := Nat.find hv
  obtain ⟨hm',Y,hy,hY⟩ := Nat.find_spec hv
  have hm : m ≤ s/2 := by
    apply Nat.find_min' hv
    refine ⟨by omega,X,hx,⟨hX,?_⟩,?_⟩
    · intro hp
      simpa [p] using hX.2.1 1 (by simpa [p] using hp)
    simpa [p] using hX.1
  change 0 < m at hm'
  change witness s p j m 0 Y at hY
  have hp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  by_cases hme : m = 1
  · let I := (range (j+1)).filter fun b => ∃ Y ∈ F, witness s p j m b Y
    have hi : I.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),Y,hy,hY⟩⟩
    let b := I.max' hi
    obtain ⟨hbr,Z,hz,hZ⟩ := mem_filter.mp (show b ∈ I from max'_mem I hi)
    have hb := mem_range.mp hbr
    by_cases he : b = j
    · have hh : F ⊆ model n s q j := by
        intro U hu
        apply mem_ball.mpr
        refine ⟨hf.row hu,?_⟩
        by_contra! hn
        obtain ⟨d,hd,hd',_⟩ := outside hf hl hs hj.1 rfl hm hm' hz hZ (.inl hme) hu hn
        omega
      have hle := (wm h.hw hh).trans (h.bound j hj.1)
      rw [sdiff_eq_empty_iff_subset.mpr hh,show wt w ∅ = 0 by simp [wt]]
      linarith
    have hn : ∀ U ∈ F, ¬ witness s p j m (b+1) U := by
      intro U hu hU
      have : b+1 ≤ b := le_max' I _ (mem_filter.mpr ⟨mem_range.mpr (by omega),U,hu,hU⟩)
      omega
    apply balance h hj hm (outside_total h hj hf hl hm hm' hz hZ (.inl hme))
    apply le_trans _ (gap_box h hj rfl hm (by omega : b+1 ≤ j) hn)
    unfold scaleW
    rw [pow_succ];exact le_of_eq (by ring)
  have hno : ∀ U ∈ F, ¬ witness s p j (m-1) 0 U := by
    intro U hu hU
    exact Nat.find_min hv (show m-1 < m by omega) ⟨by omega,U,hu,hU⟩
  apply balance h hj hm (outside_total h hj hf hl hm hm' hy hY (.inr rfl))
  apply le_trans _ (gap_box h hj rfl ((Nat.sub_le m 1).trans hm) (Nat.zero_le j) hno)
  unfold scaleW
  rw [pow_zero,mul_one,mul_one]
  apply mul_le_mul_of_nonneg_right _ (wn h.hw _)
  have hle : (m:ℝ) ≤ 2*((m-1:ℕ):ℝ) := by exact_mod_cast (show m ≤ 2*(m-1) by omega)
  field_simp
  linarith

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

theorem u_sum (w : ℕ → ℝ) (p j : ℕ) :
    u w p j = ∑ i ∈ range (p+1), (p.choose i : ℝ)*w (i+j) :=
  u_count (card_range _) _ _

theorem drop_sum (w : ℕ → ℝ) (hp : 0 < p) (j : ℕ) :
    (p:ℝ)*u w (p-1) j =
    ∑ i ∈ range (p+1), ((p:ℝ)-i)*((p.choose i:ℝ)*w (i+j)) := by
  rw [u_sum,Nat.sub_add_cancel hp,mul_sum,sum_range_succ]
  rw [sub_self,zero_mul,add_zero]
  refine sum_congr rfl fun i hi => ?_
  have h1 := Nat.choose_mul_succ_eq (p-1) i
  rw [Nat.sub_add_cancel hp,mul_comm _ p] at h1
  have h2 := congrArg (fun k : ℕ => (k:ℝ)) h1
  push_cast [Nat.cast_sub (mem_range.mp hi).le] at h2
  rw [← mul_assoc,← mul_assoc,mul_comm ((p:ℝ)-i),h2]

theorem high_decay (hs : 16 ≤ s) (hw : ∀ k, 0 ≤ w k)
    (hh : ∀ k, 0 < w k → 16*q ≤ s*k) (hj : s*j ≤ q) :
    decay w s (q-s*j) j := by
  have hs' : (16:ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : 0 < (s:ℝ) := by linarith
  have hh' : 0 ≤ 1-16/(s:ℝ) := sub_nonneg.mpr ((div_le_one hs0).mpr hs')
  have step (p : ℕ) (hp : 0 < p) (hp' : p ≤ q-s*j) :
      u w (p-1) j ≤ (1-16/(s:ℝ))*u w p j := by
    apply (mul_le_mul_iff_right₀ (show 0 < (p:ℝ) by exact_mod_cast hp)).mp
    rw [drop_sum _ hp,u_sum,mul_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    by_cases hwi : 0 < w (i+j)
    · have ht := hh _ hwi
      rw [mul_add] at ht
      have hle : (16:ℝ)*p ≤ s*i := by exact_mod_cast (show 16*p ≤ s*i by omega)
      rw [← mul_assoc (p:ℝ)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      field_simp
      linarith
    simp [le_antisymm (not_lt.mp hwi) (hw _)]
  intro v hv
  induction v with
  | zero => simp
  | succ v ih =>
    rw [← Nat.sub_sub,pow_succ',mul_assoc]
    exact (step _ (by omega) (Nat.sub_le _ _)).trans
      (mul_le_mul_of_nonneg_left (ih (by omega)) hh')

theorem dense_row (h : Setup w n s q M) (hj : wide n s q j)
    (hp : p = q-s*j) (hu : 0 < u w p j) :
    ∃ r, r ≤ p ∧ p ≤ r+(s-2)*r ∧ 0 < w (r+j) := by
  have hs := h.hs
  by_cases hp0 : p = 0
  · refine ⟨0,by omega,by omega,?_⟩
    simpa [u,hp0] using hu
  have hp' : 0 < p := by omega
  have hs' : (16:ℝ) ≤ s := by exact_mod_cast hs
  have hpos : 0 < (s:ℝ) := by linarith
  have hp'' : 0 < (p:ℝ) := by exact_mod_cast hp'
  have ha : u w (p-1) j ≤ (1-16/(s:ℝ))*u w p j := by
    rw [hp];simpa using h.dec j hj 1 (by omega)
  by_contra! hn
  have hb : (1-2/(s:ℝ))*((p:ℝ)*u w p j) ≤ (p:ℝ)*u w (p-1) j := by
    rw [drop_sum _ hp',u_sum,mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    by_cases hh : 0 < w (i+j)
    · have hle : i ≤ p := Nat.le_of_lt_succ (mem_range.mp hi)
      have h1 : i+(s-2)*i < p := lt_of_not_ge fun hg => hh.not_ge (hn i hle hg)
      rw [Nat.sub_mul] at h1
      have h2 := Nat.mul_le_mul_right i hs
      have h3 : (s:ℝ)*i ≤ 2*p := by exact_mod_cast (show s*i ≤ 2*p by omega)
      rw [← mul_assoc (1-2/(s:ℝ))]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      field_simp
      linarith
    simp [le_antisymm (not_lt.mp hh) (h.hw _)]
  have hc := hb.trans (mul_le_mul_of_nonneg_left ha hp''.le)
  have hv : (1-16/(s:ℝ)) < (1-2/(s:ℝ)) := by
    exact sub_lt_sub_left (div_lt_div_of_pos_right (by norm_num) hpos) _
  rw [mul_left_comm (p:ℝ)] at hc
  exact (mul_lt_mul_of_pos_right hv (mul_pos hp'' hu)).not_ge hc

theorem ball_value (hP : P ⊆ range n) (w : ℕ → ℝ) (j : ℕ) :
    wt w (ball n P j) =
      ∑ i ∈ range (j+1), ((n-P.card).choose i:ℝ)*u w P.card i := by
  have hh (X) (hx : X ∈ ball n P j) : (X \ P).card ∈ range (j+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_ball.mp hx).2)
  unfold wt
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun i hi => ?_
  have h0 := face_bij hP w i (fun _ => True) (fun _ => True)
  simp only [and_true,filter_true,card_powersetCard,card_sdiff_of_subset hP,
    card_range,u_any] at h0
  refine Eq.trans ?_ h0
  apply sum_congr _ (fun _ _ => rfl)
  ext X
  simp only [mem_filter,mem_ball,space,mem_powerset]
  have := mem_range.mp hi
  grind

theorem equal_ball (hP : P ⊆ range n) (hp : P.card = q-s*j) (hn : q < n) (w : ℕ → ℝ) :
    wt w (ball n P j) = wt w (model n s q j) := by
  rw [ball_value hP,model,ball_value (range_mono (by omega)),card_range,hp]

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

def positive (w : ℕ → ℝ) (G : Fam) := G.filter fun X => 0 < w X.card

theorem positive_iff (hw : ∀ k, 0 ≤ w k) :
    positive w G ⊆ F ↔ wt w (G \ F) = 0 := by
  rw [wt,sum_eq_zero_iff_of_nonneg (fun _ _ => hw _)]
  constructor
  · intro h X hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact le_antisymm (le_of_not_gt (fun ht => hn (h (mem_filter.mpr ⟨hx,ht⟩)))) (hw _)
  intro h X hx
  by_contra hn
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  exact hp.ne' (h X (mem_sdiff.mpr ⟨hx,hn⟩))

theorem abundant (h : Setup w n s q M) (hj : wide n s q j)
    (hM : 0 < M) (hm : wt w (model n s q j) = M)
    (hP : P ⊆ range n) (hp : P.card = q-s*j)
    (he : positive w (ball n P j) ⊆ F) :
    ∃ r d, 1 ≤ d ∧ P.card ≤ r+(s-2)*d ∧ Rich s j r d P F := by
  have hs := h.hs
  have hn := h.hn
  have ht := low_faces h hj
  rw [hm,face_wt w (by omega)] at ht
  have hu : 0 < u w P.card j := by
    rw [hp]
    by_contra! hh
    have hc := mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg (α := ℝ) ((n-(q-s*j)).choose j)) hh
    linarith
  obtain ⟨r,hr,hcap,hpos⟩ := dense_row h hj hp hu
  refine ⟨r,max 1 r,le_max_left _ _,hcap.trans (by gcongr;exact le_max_right _ _),?_⟩
  intro A ha hA T hT
  have hle : A.card ≤ r := by
    by_cases hr0 : r = 0
    · rw [hr0,mul_zero] at hcap
      have := card_le_card ha
      omega
    omega
  obtain ⟨R,hAR,hR,hc⟩ := exists_subsuperset_card_eq ha hle hr
  have hy : j ≤ ((range n \ P) \ T).card := by
    have hv := card_sdiff_add_card_inter (range n \ P) T
    rw [card_sdiff_of_subset hP,card_range,hp] at hv
    have hle : ((range n \ P) ∩ T).card ≤ T.card := card_le_card inter_subset_right
    have h1 := hj.1
    rw [Nat.sub_mul,one_mul] at hT
    have h2 := Nat.mul_le_mul_right j (show 1 ≤ s by omega)
    rw [one_mul] at h2
    omega
  obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq hy
  have hYo : Y ⊆ range n \ P := hY.trans sdiff_subset
  obtain ⟨he1,he2,hd⟩ := split_core hR hYo
  refine ⟨R ∪ Y,he (mem_filter.mpr ⟨mem_ball.mpr ⟨union_subset (hR.trans hP)
      (hYo.trans sdiff_subset),by rw [he1,hy]⟩,?_⟩),
    hAR.trans subset_union_left,by rw [he2,hc],by rw [he1,hy],?_⟩
  · rwa [card_union_of_disjoint hd,hc,hy]
  rw [he1]
  exact disjoint_left.mpr fun _ hY' hT' => (mem_sdiff.mp (hY hY')).2 hT'

theorem shift_wt (F : Fam) (a b : ℕ) (w : ℕ → ℝ) :
    wt w (push F a b) = wt w F := by
  rw [wt,push,sum_image shifted_inj,wt]
  exact sum_congr rfl fun X _ => by rw [shift_card]

def contained (n s q j : ℕ) (F : Fam) :=
  ∃ P ⊆ range n, P.card = q-s*j ∧ F ⊆ ball n P j

theorem undo (h : Setup w n s q M) (hf : Good n s q F)
    (hj : wide n s q j) (hM : 0 < M) (hm : wt w (model n s q j) = M)
    (he : wt w (push F a b) = M) (hb : b < n)
    (hc : contained n s q j (push F a b)) : contained n s q j F := by
  obtain ⟨P,hP,hp,hG⟩ := hc
  have hv := ws w hG
  rw [equal_ball hP hp h.hn,hm,he] at hv
  obtain ⟨r,d,hd,hcap,hr⟩ := abundant h hj hM hm hP hp
    ((positive_iff h.hw).mpr (show wt w (ball n P j \ push F a b) = 0 by linarith))
  have hs := h.hs
  have hq := hj.1
  rcases reverse_push hf (by omega) (P := P) (by omega) hcap hd hG hr with h1|⟨ha,hb',h1⟩
  · exact ⟨P,hP,hp,h1⟩
  exact ⟨replacePt b a P,insert_subset (mem_range.mpr hb) ((erase_subset _ _).trans hP),
    by rw [replacePt,card_insert_of_notMem (by simp [hb']),card_erase_add_one ha,hp],h1⟩

theorem shifted_equal (h : Setup w n s q M) (hf : Good n s q F) (hl : closedLeft F)
    (hM : 0 < M) (he : wt w F = M) :
    ∃ j, wide n s q j ∧ wt w (model n s q j) = M ∧ contained n s q j F := by
  obtain ⟨j,hj,hv⟩ := stability h hf hl
  have hv0 := wn h.hw (F \ model n s q j)
  have hv1 := wn h.hw (model n s q j \ F)
  have hw := wc w F (model n s q j)
  have hb := h.bound j hj.1
  have hm : wt w (model n s q j) = M := by linarith
  have hn := h.hn
  have hp : range (q-s*j) ⊆ range n := range_mono (by omega)
  obtain ⟨r,d,hd,hcap,hr⟩ := abundant h hj hM hm hp (card_range _)
    ((positive_iff h.hw).mpr (show wt w (model n s q j \ F) = 0 by linarith))
  have hs := h.hs
  have hq := hj.1
  exact ⟨j,hj,hm,_,hp,card_range _,force_all hf (by omega) (by rw [card_range];omega) hcap hr⟩

theorem extremal (h : Setup w n s q M) (hf : Good n s q F) :
    wt w F ≤ M ∧ (0 < M → wt w F = M →
      ∃ j, wide n s q j ∧ wt w (model n s q j) = M ∧ contained n s q j F) := by
  induction he : energy F using Nat.strong_induction_on generalizing F with
  | ind m ih =>
    by_cases hl : closedLeft F
    · obtain ⟨j,hj,hv⟩ := stability h hf hl
      exact ⟨by linarith [wn h.hw (F \ model n s q j)],shifted_equal h hf hl⟩
    unfold closedLeft at hl
    push Not at hl
    obtain ⟨X,hx,a,b,hab,hb,ha,hbad⟩ := hl
    obtain ⟨hle,heq⟩ := ih _ ((shift_decrease hab hx ⟨hb,ha,hbad⟩).trans_eq he)
      (push_good hf hab) rfl
    have hshift := shift_wt F a b w
    refine ⟨hshift.ge.trans hle,?_⟩
    intro hM hh
    obtain ⟨j,hj,hm,hc⟩ := heq hM (hshift.trans hh)
    exact ⟨j,hj,hm,undo h hf hj hM hm (hshift.trans hh) (mem_range.mp (hf.row hx hb)) hc⟩

end ManyUnion
end

noncomputable section
open scoped Classical
open Finset
namespace ManyUnion
variable {n s q a b j k p r : ℕ} {X Y P : Row} {F H G : Fam}
variable {w : ℕ → ℝ} {M : ℝ} {d m l i t v N : ℕ}

def down (F : Fam) := ∀ ⦃X⦄, X ∈ F → ∀ ⦃Y : Row⦄,
    (Y.card = X.card ∧ ∀ a, tail Y a ≤ tail X a) → Y ∈ F

theorem closed_of_down (hd : down F) : closedLeft F := by
  intro X hx a b hab hb ha
  have hc : (insert a (X.erase b)).card = X.card := by
    rw [card_insert_of_notMem (by simp [ha]),card_erase_add_one hb]
  refine hd hx ⟨hc,fun t => ?_⟩
  by_cases ht : a < t
  · apply card_le_card
    have h : a ∈ range t := mem_range.mpr ht
    grind
  have hd : X ∩ range t ⊆ insert a (X.erase b) ∩ range t := by
    have h : b ∉ range t := mt mem_range.mp (by omega)
    grind
  have h1 := tail_add X t
  have h2 := tail_add (insert a (X.erase b)) t
  have h3 := card_le_card hd
  omega

theorem characterize (h : Setup w n s q M) (hf : Good n s q F) (hm : 0 < M) :
    wt w F = M ↔ ∃ j, s*j ≤ q ∧ wt w (model n s q j) = M ∧
        ∃ P ⊆ range n, P.card = q-s*j ∧ F ⊆ ball n P j ∧ positive w (ball n P j) ⊆ F := by
  constructor
  · intro he
    obtain ⟨j,hj,hM,P,hP,hp,hF⟩ := (extremal h hf).2 hm he
    refine ⟨j,hj.1,hM,P,hP,hp,hF,(positive_iff h.hw).mpr ?_⟩
    have hv := ws w hF
    rw [equal_ball hP hp h.hn,hM,he] at hv
    linarith
  rintro ⟨j,hj,hM,P,hP,hp,hF,hpos⟩
  have hv := ws w hF
  rwa [equal_ball hP hp h.hn,hM,(positive_iff h.hw).mp hpos,zero_add] at hv

theorem weighted (hs : 16 ≤ s) (hn : q < n) (hw : ∀ k, 0 ≤ w k)
    (hh : (∀ k, 0 < w k → 16*q ≤ s*k) ∨
      (∀ j, s*j ≤ q → 1810*s*j ≤ n-q → decay w s (q-s*j) j)) :
    ∃ t, s*t ≤ q ∧ Good n s q (model n s q t) ∧
      ∀ F, Good n s q F →
      let M := wt w (model n s q t)
      wt w F ≤ M ∧
      (0 < M → (wt w F = M ↔ ∃ j, s*j ≤ q ∧ wt w (model n s q j) = M ∧
        ∃ P ⊆ range n, P.card = q-s*j ∧ F ⊆ ball n P j ∧ positive w (ball n P j) ⊆ F)) ∧
      (down F → ∃ j, s*j ≤ q ∧ 1810*s*j ≤ n-q ∧
        2*wt w (F \ model n s q j) ≤ M-wt w F ∧
        wt w (F \ model n s q j)+wt w (model n s q j \ F) ≤ 2*(M-wt w F)) := by
  let I := (range (q+1)).filter fun i => s*i ≤ q
  obtain ⟨t,ht,hmax⟩ := exists_max_image I (fun i => wt w (model n s q i)) (by
    exact ⟨0,by simp [I]⟩)
  have ht' := (mem_filter.mp ht).2
  let M := wt w (model n s q t)
  have h : Setup w n s q M := by
    refine ⟨hs,hn,hw,?_,?_⟩
    · intro i hi
      rcases hh with h|h
      · exact high_decay hs hw h hi.1
      exact h i hi.1 hi.2
    intro i hi
    have hle : i ≤ s*i := by simpa using Nat.mul_le_mul_right i (show 1 ≤ s by omega)
    exact hmax i (mem_filter.mpr ⟨mem_range.mpr (by omega),hi⟩)
  refine ⟨t,ht',good_model ht',fun F hf => ⟨(extremal h hf).1,characterize h hf,?_⟩⟩
  intro hd
  obtain ⟨j,hj,hv⟩ := stability h hf (closed_of_down hd)
  refine ⟨j,hj.1,hj.2,hv,?_⟩
  linarith [wc w F (model n s q j),h.bound j hj.1]

end ManyUnion
end

theorem Conjectures.ArxivProblems.WeightedUnionExtremizers : (by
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
    ∃ t : ℕ, s*t ≤ q ∧ ok (C t) ∧
      ∀ F, ok F →
      let M := m (C t)
      m F ≤ M ∧
      (0 < M → (m F = M ↔ ∃ j, s*j ≤ q ∧ m (C j) = M ∧
        ∃ P ⊆ Finset.range n, P.card = q-s*j ∧ F ⊆ B P j ∧
          pick (B P j) (fun X => 0 < w X.card) ⊆ F)) ∧
      (down F → ∃ j, s*j ≤ q ∧ 1810*s*j ≤ n-q ∧
        2*m (F \ C j) ≤ M-m F ∧ m (F \ C j) + m (C j \ F) ≤ 2*(M-m F))) := by
  classical
  intro n s q hs hn
  dsimp only
  intro w hw hh
  have hb (P : ManyUnion.Row) (i : ℕ) (h) :
      @Finset.filter _ (fun X : ManyUnion.Row => (X \ P).card ≤ i) h (Finset.range n).powerset =
        ManyUnion.ball n P i := by unfold ManyUnion.ball ManyUnion.space; congr
  have hl (F : ManyUnion.Fam) (h) :
      @Finset.filter _ (fun X : ManyUnion.Row => 0 < w X.card) h F =
        ManyUnion.positive w F := by unfold ManyUnion.positive; congr
  simp only [hb,hl]
  exact ManyUnion.weighted hs hn hw hh
