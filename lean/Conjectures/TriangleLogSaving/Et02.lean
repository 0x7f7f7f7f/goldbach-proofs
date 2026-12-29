import Mathlib

namespace BiCut
open Finset
variable {E T : Type} [DecidableEq E] [DecidableEq T]
def deg (f : E → T) (X : Finset E) (z : T) := (X.filter fun e => f e = z).card
def good (r c : E → T) (F : Finset E) (a b : T → ℕ) (X : Finset E) :=
  X ⊆ F ∧ (∀ i, deg r X i ≤ a i) ∧ ∀ j, deg c X j ≤ b j

def cost (r c : E → T) (F : Finset E) (a b : T → ℕ) (A B : Finset T) :=
  (∑ z ∈ A, a z) + (∑ z ∈ B, b z) + (F.filter fun e => r e ∉ A ∧ c e ∉ B).card

lemma step (r c : E → T) {F : Finset E} {e : E} (he : e ∉ F)
    (a b : T → ℕ) (A B : Finset T) :
    cost r c (insert e F) a b A B =
      cost r c F a b A B + if r e ∉ A ∧ c e ∉ B then 1 else 0 := by
  unfold cost
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => he (mem_filter.mp h).1)]
    omega
  · simp

lemma uncross (r c : E → T) (F : Finset E) (a b : T → ℕ) (A B C D : Finset T) :
    cost r c F a b (A ∩ C) (B ∪ D) + cost r c F a b (A ∪ C) (B ∩ D)
      ≤ cost r c F a b A B + cost r c F a b C D := by
  have h : (F.filter fun e => r e ∉ A ∩ C ∧ c e ∉ B ∪ D).card +
      (F.filter fun e => r e ∉ A ∪ C ∧ c e ∉ B ∩ D).card ≤
      (F.filter fun e => r e ∉ A ∧ c e ∉ B).card +
      (F.filter fun e => r e ∉ C ∧ c e ∉ D).card := by
    simp only [card_eq_sum_ones,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro e _
    simp only [mem_inter,mem_union]
    split_ifs <;> grind
  have h1 : (∑ i ∈ A ∪ C, a i) + (∑ i ∈ A ∩ C, a i) = (∑ i ∈ A, a i) + (∑ i ∈ C, a i) := sum_union_inter
  have h2 : (∑ i ∈ B ∪ D, b i) + (∑ i ∈ B ∩ D, b i) = (∑ i ∈ B, b i) + (∑ i ∈ D, b i) := sum_union_inter
  unfold cost
  omega

def dec (a : T → ℕ) (i j : T) := a j - if i = j then 1 else 0
lemma sum_dec (a : T → ℕ) (i : T) (hi : 0 < a i) (A : Finset T) :
    (∑ i ∈ A, a i) = (∑ j ∈ A, dec a i j) + if i ∈ A then 1 else 0 := by
  have h : (∑ i ∈ A, a i) = ∑ j ∈ A, (dec a i j + if i = j then 1 else 0) := by
    apply sum_congr rfl
    intro j _
    unfold dec
    by_cases e : i = j
    · subst j; simp; omega
    · simp [e]
  simpa [sum_add_distrib] using h

lemma extend (r : E → T) (X : Finset E) (a : T → ℕ) (e : E)
    (ha : 0 < a (r e)) (h : ∀ i, deg r X i ≤ dec a (r e) i) :
    ∀ i, deg r (insert e X) i ≤ a i := by
  intro i
  specialize h i
  unfold deg at *
  unfold dec at h
  rw [filter_insert]
  split
  next he =>
    subst i
    apply (card_insert_le _ _).trans
    simp only [ite_true] at h
    omega
  next he =>
    simpa [he] using h

lemma build (r c : E → T) (F : Finset E) (a b : T → ℕ) (N : ℕ)
    (bound : ∀ A B, N ≤ cost r c F a b A B) :
    ∃ X, good r c F a b X ∧ N ≤ X.card := by
  induction F using Finset.induction_on generalizing a b N with
  | empty =>
    have h := bound ∅ ∅
    refine ⟨∅,by simp [good,deg],?_⟩
    simpa [cost] using h
  | @insert e F he ih =>
    by_cases h : ∀ A B, N ≤ cost r c F a b A B
    · obtain ⟨X,⟨hx,ha,hb⟩,hn⟩ := ih a b N h
      exact ⟨X,⟨hx.trans (subset_insert _ _),ha,hb⟩,hn⟩
    push Not at h
    obtain ⟨A,B,hab⟩ := h
    have lower := bound A B
    rw [step _ _ he] at lower
    have ho : r e ∉ A ∧ c e ∉ B := by
      by_contra h
      rw [if_neg h] at lower
      omega
    have ha : 0 < a (r e) := by
      have h := bound (insert (r e) A) B
      rw [step _ _ he,if_neg (by simp)] at h
      have hc : (F.filter fun z => r z ∉ insert (r e) A ∧ c z ∉ B).card ≤
          (F.filter fun z => r z ∉ A ∧ c z ∉ B).card := by
        apply card_le_card
        intro z hz
        simp at hz ⊢
        tauto
      unfold cost at h hab
      rw [sum_insert ho.1] at h
      omega
    have hb : 0 < b (c e) := by
      have h := bound A (insert (c e) B)
      rw [step _ _ he,if_neg (by simp)] at h
      have hc : (F.filter fun z => r z ∉ A ∧ c z ∉ insert (c e) B).card ≤
          (F.filter fun z => r z ∉ A ∧ c z ∉ B).card := by
        apply card_le_card
        intro z hz
        simp at hz ⊢
        tauto
      unfold cost at h hab
      rw [sum_insert ho.2] at h
      omega
    have nextBound : ∀ C D, N-1 ≤ cost r c F (dec a (r e)) (dec b (c e)) C D := by
      intro C D
      have h := bound C D
      rw [step _ _ he] at h
      have h2 : r e ∈ C → c e ∈ D → N+1 ≤ cost r c F a b C D := by
        intro hr hc
        have l := bound (A ∩ C) (B ∪ D)
        have k := bound (A ∪ C) (B ∩ D)
        rw [step _ _ he,if_neg (by simp [hc])] at l
        rw [step _ _ he,if_neg (by simp [hr])] at k
        have j := uncross r c F a b A B C D
        omega
      unfold cost at h h2 ⊢
      rw [sum_dec a _ ha C,sum_dec b _ hb D] at h h2
      by_cases hr : r e ∈ C <;> by_cases hc : c e ∈ D <;>
        simp [hr,hc] at h h2 <;> omega
    obtain ⟨X,⟨hx,hr,hc⟩,hn⟩ := ih _ _ _ nextBound
    refine ⟨insert e X,⟨insert_subset_insert e hx,extend r X a e ha hr,extend c X b e hb hc⟩,?_⟩
    rw [card_insert_of_notMem (fun h => he (hx h))]
    omega
end BiCut

namespace BiCut
open Finset
variable {E T : Type} [DecidableEq E] [DecidableEq T]

lemma sumdeg (r : E → T) (X : Finset E) (A : Finset T) :
    (∑ j ∈ A, deg r X j) = (X.filter fun e => r e ∈ A).card := by
  unfold deg
  exact sum_card_fiberwise_eq_card_filter _ _ _

lemma divide (r c : E → T) (X : Finset E) (A B : Finset T) :
    X.card + (X.filter fun e => r e ∈ A ∧ c e ∈ B).card =
      cost r c X (deg r X) (deg c X) A B := by
  unfold cost
  rw [sumdeg,sumdeg]
  simp only [card_eq_sum_ones,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split_ifs <;> grind

lemma weakPlus {r c : E → T} {F X : Finset E} {a b : T → ℕ} (h : good r c F a b X)
    (A B : Finset T) :
    X.card + (X.filter fun e => r e ∈ A ∧ c e ∈ B).card ≤ cost r c F a b A B := by
  rw [divide r c X A B]
  unfold cost
  exact Nat.add_le_add
    (Nat.add_le_add (sum_le_sum fun i _ => h.2.1 i) (sum_le_sum fun i _ => h.2.2 i))
    (card_le_card (filter_subset_filter _ h.1))

lemma weak {r c : E → T} {F X : Finset E} {a b : T → ℕ} (h : good r c F a b X)
    (A B : Finset T) : X.card ≤ cost r c F a b A B :=
  le_trans (Nat.le_add_right _ _) (weakPlus h A B)

lemma opt (r c : E → T) (F : Finset E) (a b : T → ℕ) :
    ∃ X, good r c F a b X ∧ ∃ A B, X.card = cost r c F a b A B := by
  classical
  let D := F.powerset.filter (good r c F a b)
  have h : (∅ : Finset E) ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩
    simp [good,deg]
  obtain ⟨X,hx,hm⟩ := exists_max_image D card ⟨_,h⟩
  have hg := (mem_filter.mp hx).2
  refine ⟨X,hg,?_⟩
  by_contra! he
  have hh : ∀ A B, X.card + 1 ≤ cost r c F a b A B :=
    fun A B => lt_of_le_of_ne (weak hg A B) (he A B)
  obtain ⟨Y,hY,hy⟩ := build r c F a b _ hh
  exact Nat.not_succ_le_self _ (hy.trans (hm Y (mem_filter.mpr ⟨mem_powerset.mpr hY.1,hY⟩)))


lemma deg_add (r : E → T) {X Y : Finset E} (h : Disjoint X Y) (z : T) :
    deg r (X ∪ Y) z = deg r X z + deg r Y z := by
  unfold deg
  rw [filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]

lemma reserve {r c : E → T} {F C : Finset E} {a b : T → ℕ} (hc : good r c F a b C) :
    ∃ X, good r c F a b X ∧ C ⊆ X ∧
      (∀ Y, good r c F a b Y → C ⊆ Y → Y.card ≤ X.card) ∧
      (∀ A B, X.card + (C.filter fun e => r e ∈ A ∧ c e ∈ B).card ≤ cost r c F a b A B) ∧
      ∃ A B, X.card + (C.filter fun e => r e ∈ A ∧ c e ∈ B).card = cost r c F a b A B := by
  classical
  let a' := fun i => a i - deg r C i
  let b' := fun i => b i - deg c C i
  obtain ⟨Z,hz,A,B,hval⟩ := opt r c (F \ C) a' b'
  have dis : Disjoint C Z := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hz.1 h')).2 h
  have hg : good r c F a b (C ∪ Z) := by
    refine ⟨union_subset hc.1 (hz.1.trans sdiff_subset),?_,?_⟩
    · intro i
      rw [deg_add r dis]
      exact (Nat.add_le_add_left (hz.2.1 i) _).trans (Nat.add_sub_of_le (hc.2.1 i)).le
    · intro i
      rw [deg_add c dis]
      exact (Nat.add_le_add_left (hz.2.2 i) _).trans (Nat.add_sub_of_le (hc.2.2 i)).le
  have he : (C ∪ Z).card + (C.filter fun e => r e ∈ A ∧ c e ∈ B).card = cost r c F a b A B := by
    have eq1 : (∑ i ∈ A, a i) = (∑ i ∈ A, deg r C i) + (∑ i ∈ A, a' i) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => (Nat.add_sub_of_le (hc.2.1 i)).symm
    have eq2 : (∑ i ∈ B, b i) = (∑ i ∈ B, deg c C i) + (∑ i ∈ B, b' i) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => (Nat.add_sub_of_le (hc.2.2 i)).symm
    have eq3 (p : E → Prop) [DecidablePred p] : (F.filter p).card =
        (C.filter p).card + ((F \ C).filter p).card := by
      have ha : Disjoint C (F \ C) := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
      have hb : C ∪ (F \ C) = F := by ext e; simp; have := @hc.1 e; tauto
      conv_lhs => rw [← hb,filter_union,card_union_of_disjoint (ha.mono (filter_subset _ _) (filter_subset _ _))]
    have eq := divide r c C A B
    rw [card_union_of_disjoint dis,hval]
    unfold cost at eq ⊢
    rw [eq1,eq2,eq3]
    omega
  have upper (Y : Finset E) (hY : good r c F a b Y) (hs : C ⊆ Y) (U V : Finset T) :
      Y.card + (C.filter fun e => r e ∈ U ∧ c e ∈ V).card ≤ cost r c F a b U V :=
    (Nat.add_le_add_left (card_le_card (filter_subset_filter _ hs)) _).trans (weakPlus hY U V)
  refine ⟨_,hg,subset_union_left,?_,upper _ hg subset_union_left,A,B,he⟩
  intro Y hY hs
  exact Nat.le_of_add_le_add_right ((upper Y hY hs A B).trans he.ge)

lemma filterGood (r c : E → T) (F : Finset E) (a b : T → ℕ) (X : Finset E) :
    good r c (F.filter fun e => 0 < a (r e) ∧ 0 < b (c e)) a b X ↔ good r c F a b X := by
  constructor
  · rintro ⟨h,x,y⟩
    exact ⟨h.trans (filter_subset _ _),x,y⟩
  · rintro ⟨h,x,y⟩
    refine ⟨?_,x,y⟩
    intro e he
    exact mem_filter.mpr ⟨h he,lt_of_lt_of_le (show 0 < deg r X (r e) from card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩) (x _),
      lt_of_lt_of_le (show 0 < deg c X (c e) from card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩) (y _)⟩
end BiCut

open BiCut in

set_option maxHeartbeats 1700000 in
theorem Conjectures.TriangleLogSaving.Et02 : (open scoped Classical in
∀ n : ℕ, 4 ≤ n → Even n →
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
 (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
let pick := fun (H : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (f : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop) =>
 @Finset.filter _ f (fun _ => Classical.propDecidable _) H
∀ H : (Finset ((ℕ × ℕ) × (ℕ × ℕ))), (∀ e ∈ H, allowed e) →
let pp := pick H fun e => pos e.1.1 ∧ pos e.1.2
let pn := pick H fun e => pos e.1.1 ∧ neg e.1.2
let np := pick H fun e => neg e.1.1 ∧ pos e.1.2
let dr := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (x : (ℕ × Finset ℕ)) => (A.filter fun e => sr e = x).card
let dc := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (y : (ℕ × Finset ℕ)) => (A.filter fun e => sc e = y).card
let F := pp.filter fun e => 0 < dr pn (sr e) ∧ 0 < dc np (sc e)
let ok := fun X : (Finset ((ℕ × ℕ) × (ℕ × ℕ))) => X ⊆ F ∧ (∀ x, dr X x ≤ dr pn x) ∧ (∀ y, dc X y ≤ dc np y)
let cut := fun A B : Finset (ℕ × Finset ℕ) =>
 (pn.filter fun e => sr e ∈ A).card + (np.filter fun e => sc e ∈ B).card +
 (pp.filter fun e => sr e ∉ A ∧ sc e ∉ B).card
let both := fun (C : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (A B : Finset (ℕ × Finset ℕ)) => (C.filter fun e => sr e ∈ A ∧ sc e ∈ B).card
∀ C, ok C → ∃ X, ok X ∧ C ⊆ X ∧
 (∀ Y, ok Y → C ⊆ Y → Y.card ≤ X.card) ∧
 (∀ A B, X.card + both C A B ≤ cut A B) ∧
 ∃ A B, X.card + both C A B = cut A B) := by
  classical
  intro n _ _ L m J E c sig sr sc pos neg allowed pick H _ pp pn np dr dc F ok cut both C hC
  have iff (S) : ok S ↔ good sr sc pp (dr pn) (dc np) S :=
    filterGood sr sc pp (dr pn) (dc np) S
  have eq (A B) : cut A B = cost sr sc pp (dr pn) (dc np) A B := by
    change cut A B = cost sr sc pp (deg sr pn) (deg sc np) A B
    unfold cost
    rw [sumdeg,sumdeg]
  obtain ⟨X,hx,hs,hm,hu,A,B,he⟩ := reserve ((iff C).mp hC)
  refine ⟨X,(iff X).mpr hx,hs,fun Y hy => hm Y ((iff Y).mp hy),?_,A,B,?_⟩
  · intro a b
    rw [eq]
    exact hu a b
  · rw [eq]
    exact he
