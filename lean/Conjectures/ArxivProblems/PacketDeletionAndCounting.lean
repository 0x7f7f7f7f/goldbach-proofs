import Mathlib

open Finset
namespace PacketCount
variable {α : Type} [DecidableEq α]
def pool (B : Finset (Finset α)) := B.biUnion id

lemma mono {X Y : Finset (Finset α)} (h : X ⊆ Y) : pool X ⊆ pool Y := by
  intro v hv
  obtain ⟨y,hy,hv⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨y,h hy,hv⟩

set_option maxHeartbeats 1200000 in
lemma deletion {H P R L : Finset (Finset α)} (hP : P ⊆ H) (hR : R ⊆ H) (hL : L ⊆ P)
    {A : Finset α} (hd : (↑L : Set (Finset α)).PairwiseDisjoint id)
    (h : pool L \ A ⊆ pool R) (hr : R.card < L.card) :
    ∃ T ⊆ A, T.card ≤ 2 + ∑ e ∈ L, (e.card - 2) ∧
      ∃ W ⊆ H, pool P \ T ⊆ pool W ∧ W.card < P.card := by
  classical
  let D := L.powerset.filter fun Y => ∃ B ⊆ R, pool Y \ A ⊆ pool B ∧ B.card < Y.card
  have first : L ∈ D := mem_filter.mpr ⟨mem_powerset_self _,R,Subset.rfl,h,hr⟩
  obtain ⟨Y,hY,hmin⟩ := exists_min_image D card ⟨_,first⟩
  obtain ⟨hy,B,hB,hcov,hlt⟩ := mem_filter.mp hY
  have hYL := mem_powerset.mp hy
  have hYP := hYL.trans hL
  have hdis : (↑Y : Set (Finset α)).PairwiseDisjoint id :=
    fun i hi j hj hne => hd (hYL hi) (hYL hj) hne
  have nodrop (y) (hyy : y ∈ Y) (B' : Finset (Finset α)) (hb : B' ⊆ R)
      (hc : pool (Y.erase y) \ A ⊆ pool B') : (Y.erase y).card ≤ B'.card := by
    by_contra! hn
    have he := hmin (Y.erase y) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hYL), B', hb, hc, hn⟩)
    exact (not_lt_of_ge he) (card_erase_lt_of_mem hyy)
  obtain ⟨y0,hy0⟩ := card_pos.mp (by omega : 0 < Y.card)
  have hn := nodrop y0 hy0 B hB ((sdiff_subset_sdiff (mono (erase_subset _ _)) Subset.rfl).trans hcov)
  rw [card_erase_of_mem hy0] at hn
  let K := fun e => (pool Y \ A) \ pool (B.erase e)
  have source {v e} (hv : v ∈ K e) : v ∈ e := by
    obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp (hcov (mem_sdiff.mp hv).1)
    by_cases q : i = e
    · subst i; exact hvi
    · exact ((mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨q,hi⟩,hvi⟩)).elim
  have two (e) (he : e ∈ B) : 2 ≤ (K e).card := by
    by_contra! hsmall
    have choose : ∃ y ∈ Y, K e ⊆ y := by
      by_cases hk : (K e).Nonempty
      · obtain ⟨v,hv⟩ := hk
        obtain ⟨y,hy',hvy⟩ := mem_biUnion.mp (mem_sdiff.mp (mem_sdiff.mp hv).1).1
        refine ⟨y,hy',fun w hw => ?_⟩
        rw [card_le_one.mp (show (K e).card ≤ 1 by omega) w hw v hv]
        exact hvy
      · exact ⟨_,hy0,fun v hv => (hk ⟨v,hv⟩).elim⟩
    obtain ⟨y,hy',hsub⟩ := choose
    have rest : pool (Y.erase y) \ A ⊆ pool (B.erase e) := by
      intro v hv
      obtain ⟨hp,ha⟩ := mem_sdiff.mp hv
      by_contra hno
      have hvy := hsub (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mono (erase_subset _ _) hp,ha⟩,hno⟩)
      obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hp
      exact disjoint_left.mp (hdis (mem_erase.mp hi).2 hy' (mem_erase.mp hi).1) hvi hvy
    have hh := nodrop y hy' _ ((erase_subset _ _).trans hB) rest
    rw [card_erase_of_mem hy',card_erase_of_mem he] at hh
    have := card_pos.mpr (show B.Nonempty from ⟨_,he⟩)
    omega
  have hdK : (↑B : Set (Finset α)).PairwiseDisjoint K := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun v vi vj =>
      (mem_sdiff.mp vj).2 (mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨hij,hi⟩,source vi⟩)
  have low : 2 * B.card ≤ (pool Y \ A).card := calc
    _ = ∑ _e ∈ B, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ B, (K e).card := sum_le_sum two
    _ = (B.biUnion K).card := (card_biUnion hdK).symm
    _ ≤ _ := card_le_card (by
      intro v hv
      obtain ⟨e,_,hv'⟩ := mem_biUnion.mp hv
      exact (mem_sdiff.mp hv').1)
  have high : (pool Y).card ≤ 2*Y.card + ∑ e ∈ L, (e.card - 2) := calc
    _ = ∑ e ∈ Y, e.card := card_biUnion hdis
    _ ≤ ∑ e ∈ Y, (2+(e.card-2)) := sum_le_sum fun e _ => by omega
    _ = 2*Y.card + ∑ e ∈ Y, (e.card - 2) := by simp [sum_add_distrib,Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg hYL (by intros; omega)) _
  refine ⟨pool Y ∩ A,inter_subset_right,?_,(P \ Y) ∪ B,
    union_subset (sdiff_subset.trans hP) (hB.trans hR),?_,?_⟩
  · have := card_sdiff_add_card_inter (pool Y) A
    omega
  · intro v hv
    obtain ⟨hp,ht⟩ := mem_sdiff.mp hv
    by_cases hvy : v ∈ pool Y
    · exact mono subset_union_right (hcov (mem_sdiff.mpr ⟨hvy,fun ha => ht (mem_inter.mpr ⟨hvy,ha⟩)⟩))
    obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨i,mem_union_left _ (mem_sdiff.mpr
      ⟨hi,fun hyi => hvy (mem_biUnion.mpr ⟨i,hyi,hvi⟩)⟩),hvi⟩
  · have hh := card_union_le (P \ Y) B
    rw [card_sdiff_of_subset hYP] at hh
    have := card_le_card hYP
    omega

variable {V : Type} [Fintype V] [DecidableEq V]

def level (D : Finset (Finset V)) (k : ℕ) := D.filter fun x => x.card = k

lemma bound (D : Finset (Finset V)) (k : ℕ) :
    (level D k).card ≤ (Fintype.card V).choose k := by
  rw [← card_univ,← card_powersetCard]
  exact card_le_card fun i hi => mem_powersetCard.mpr ⟨subset_univ i,(mem_filter.mp hi).2⟩

set_option maxHeartbeats 900000 in
lemma edges (Y G : Finset (Finset V)) (k z : ℕ)
    (hy : ∀ y ∈ Y, y.card = k+1 ∧ ∃ t : Finset V, t.card ≤ z ∧ ∀ v ∈ y \ t, y.erase v ∈ G)
    (hg : ∀ x ∈ G, x.card = k) :
    (k+1) * Y.card ≤ (Fintype.card V - k) * G.card + z * Y.card := by
  classical
  have lo (y) (h : y ∈ Y) : k+1 ≤ (G.filter (fun x => x ⊆ y)).card + z := by
    obtain ⟨hs,t,ht,ht'⟩ := hy y h
    have inj : (y \ t).card ≤ (G.filter (fun x => x ⊆ y)).card := by
      refine card_le_card_of_injOn (fun v => y.erase v)
        (fun v hv => mem_filter.mpr ⟨ht' v hv,erase_subset _ _⟩) ?_
      intro v hv w hw he
      by_contra hn
      have hp : v ∈ y.erase w := mem_erase.mpr ⟨hn,(mem_sdiff.mp hv).1⟩
      change y.erase v = y.erase w at he
      rw [← he] at hp
      exact notMem_erase _ _ hp
    have := card_sdiff_add_card_inter y t
    have := card_le_card (inter_subset_right (s₁ := y) (s₂ := t))
    omega
  have up (x) (h : x ∈ G) :
      (Y.filter (fun y => x ⊆ y)).card ≤ Fintype.card V - k := by
    have hx := hg x h
    have hle : Y.filter (fun y => x ⊆ y) ⊆ (univ \ x).image fun v => insert v x := by
      intro y hyy
      obtain ⟨hY,hs⟩ := mem_filter.mp hyy
      have hs' := (hy y hY).1
      have hno : ¬ y ⊆ x := fun q => by have := card_le_card q; omega
      obtain ⟨v,hv,hn⟩ := not_subset.mp hno
      exact mem_image.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,hn⟩,eq_of_subset_of_card_le
        (insert_subset hv hs) (by rw [card_insert_of_notMem hn,hx,hs'])⟩
    have hh := (card_le_card hle).trans card_image_le
    rwa [card_sdiff_of_subset (subset_univ x),card_univ,hx] at hh
  have swap : ∑ y ∈ Y, (G.filter (fun x => x ⊆ y)).card =
      ∑ x ∈ G, (Y.filter (fun y => x ⊆ y)).card := by
    simp_rw [card_filter]
    rw [sum_comm]
  have h1 := sum_le_sum lo
  have h2 := sum_le_sum up
  rw [sum_add_distrib (s := Y) (g := fun _ => z),swap] at h1
  simp only [sum_const,smul_eq_mul] at h1 h2
  rw [Nat.mul_comm (k+1),Nat.mul_comm z,Nat.mul_comm (Fintype.card V - k)]
  exact h1.trans (Nat.add_le_add_right h2 _)

set_option maxHeartbeats 900000 in
lemma scalar (n k z y g : ℕ) (hk : k < n) (hy : y ≤ n.choose (k+1))
    (he : (k+1)*y ≤ (n-k)*g + z*y) :
    (y:ℝ) - g ≤ (n.choose (min (k+1) (n/2)) : ℝ) - n.choose (min k (n/2)) +
      z/(n+1:ℝ) * (n+1).choose (k+1) := by
  have hn : (0:ℝ) < ↑(n-k) := by exact_mod_cast (show 0 < n-k by omega)
  have hp : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hb : (n.choose (k+1):ℝ) * ((n:ℝ)+1) = ↑((n+1).choose (k+1)) * (↑(n-k):ℝ) := by
    exact_mod_cast (show n.choose (k+1) * (n+1) = (n+1).choose (k+1) * (n-k) by
      simpa only [Nat.add_sub_add_right] using Nat.choose_mul_succ_eq n (k+1))
  have ez : (↑(n-k):ℝ) * (z/(n+1:ℝ) * (n+1).choose (k+1)) =
      z * (n.choose (k+1):ℝ) := by
    field_simp
    linear_combination - (z:ℝ) * hb
  have h1 : ((k:ℝ)+1)*y ≤ (↑(n-k):ℝ)*g + z*(y:ℝ) := by exact_mod_cast he
  have h2 : (y:ℝ) ≤ n.choose (k+1) := by exact_mod_cast hy
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) z)
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_add,ez]
  by_cases ht : k < n/2
  · rw [min_eq_left (show k+1 ≤ n/2 by omega),min_eq_left ht.le]
    have rel : (n.choose (k+1):ℝ) * ((k:ℝ)+1) = n.choose k * (↑(n-k):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n k
    have hh : 0 ≤ (↑(n-k):ℝ) - ((k:ℝ)+1) := sub_nonneg.mpr
      (by exact_mod_cast (show k+1 ≤ n-k by omega))
    linarith only [mul_le_mul_of_nonneg_left h2 hh,h1,h3,rel]
  · rw [min_eq_right (show n/2 ≤ k+1 by omega),min_eq_right (by omega : n/2 ≤ k)]
    have hh : (↑(n-k):ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast (show n-k ≤ k+1 by omega)
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) y),h1,h3]

set_option maxHeartbeats 1600000 in
lemma countFam (D : Finset (Finset V)) (M : Finset V → Finset V) (z : ℕ)
    (ms : ∀ y ∈ D, M y ⊆ y) (mb : ∀ y ∈ D, (M y).card ≤ z)
    (sep : ∀ x ∈ D, ∀ y ∈ D, x < y → ¬M y ⊆ x) :
    let n := Fintype.card V
    (D.card:ℝ) ≤ n.choose (n/2) + z/(n+1:ℝ)*2^(n+1) := by
  classical
  intro n
  let G : Finset (Finset V) := univ.filter fun x => ∃ y ∈ D, x < y ∧ M y ⊆ x
  have dis : Disjoint D G := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨y,hy,hlt,hm⟩ := (mem_filter.mp h).2
    exact sep x hx y hy hlt hm
  let Y := D ∪ G
  have split (k : ℕ) : (level Y k).card = (level D k).card + (level G k).card := by
    unfold Y level
    rw [filter_union,card_union_of_disjoint
      (dis.mono (filter_subset _ _) (filter_subset _ _))]
  have hstep (k : ℕ) (hk : k < n) :
      ((level D (k+1)).card:ℝ) + (level G (k+1)).card - (level G k).card ≤
      (n.choose (min (k+1) (n/2)) : ℝ) - n.choose (min k (n/2)) +
      z/(n+1:ℝ) * (n+1).choose (k+1) := by
    rw [← Nat.cast_add,← split]
    refine scalar n k z _ _ hk (bound Y _) (edges _ _ _ _ ?_ fun x hx => (mem_filter.mp hx).2)
    intro y hy
    obtain ⟨hy',hc⟩ := mem_filter.mp hy
    have hw : ∃ u ∈ D, y ≤ u ∧ M u ⊆ y := by
      rcases mem_union.mp hy' with hd|hg
      · exact ⟨y,hd,le_rfl,ms _ hd⟩
      · obtain ⟨u,hu,hu',hm⟩ := (mem_filter.mp hg).2
        exact ⟨u,hu,hu'.le,hm⟩
    obtain ⟨u,hu,hyu,hmy⟩ := hw
    refine ⟨hc,M u,mb _ hu,?_⟩
    intro v hv
    obtain ⟨hv',hn⟩ := mem_sdiff.mp hv
    have he : y.erase v < y :=
      lt_of_le_not_ge (erase_subset _ _) fun h => notMem_erase _ _ (h hv')
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,u,hu,he.trans_le hyu,
      fun i hi => mem_erase.mpr ⟨fun eq => hn (eq ▸ hi),hmy hi⟩⟩,
      by rw [card_erase_of_mem hv',hc,Nat.add_sub_cancel]⟩
  have ih (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ range (k+1), ((level D i).card:ℝ)) + (level G k).card ≤
        (n.choose (min k (n/2)):ℝ) +
          z/(n+1:ℝ) * ∑ i ∈ range (k+1), ((n+1).choose i:ℝ) := by
    induction k with
    | zero =>
      rw [sum_range_one,sum_range_one,← Nat.cast_add,← split,Nat.zero_min]
      exact le_add_of_le_of_nonneg (by exact_mod_cast bound Y 0) (by positivity)
    | succ k ih =>
      rw [sum_range_succ (n := k+1),sum_range_succ (n := k+1)]
      linarith only [ih (by omega),hstep k hk]
  have top := ih n le_rfl
  have dc : (D.card:ℝ) = ∑ i ∈ range (n+1), ((level D i).card:ℝ) := by
    have hmap : Set.MapsTo card (↑D : Set (Finset V)) (↑(range (n+1)) : Set ℕ) :=
      fun x _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
    unfold level
    exact_mod_cast card_eq_sum_card_fiberwise hmap
  have pp : (∑ i ∈ range (n+1), ((n+1).choose i:ℝ)) ≤ 2^(n+1) := by
    have hh : (∑ i ∈ range (n+1), (n+1).choose i) ≤ 2^(n+1) := by
      rw [← Nat.sum_range_choose,sum_range_succ (n := n+1)]
      exact Nat.le_add_right _ _
    exact_mod_cast hh
  rw [min_eq_right (Nat.div_le_self n 2),← dc] at top
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (top.trans (add_le_add_right (mul_le_mul_of_nonneg_left pp (by positivity)) _))

lemma gap {a b h : ℕ} (hab : a < b) (hu : b ≤ a+h) (he : a % (h+1) = b % (h+1)) : False := by
  have ha := Nat.mod_add_div a (h+1)
  have hb := Nat.mod_add_div b (h+1)
  by_cases hd : b/(h+1) ≤ a/(h+1)
  · have := Nat.mul_le_mul_left (h+1) hd
    omega
  · have hh := Nat.mul_le_mul_left (h+1) (show a/(h+1)+1 ≤ b/(h+1) by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega
end PacketCount
open PacketCount
set_option maxHeartbeats 1500000 in

theorem Conjectures.ArxivProblems.PacketDeletionAndCounting : (by
  classical
  exact ∀ (α : Type) [DecidableEq α] (H : Finset (Finset α)),
    let U := fun B : Finset (Finset α) => B.biUnion id
    let fee := fun B : Finset (Finset α) => 2 + ∑ e ∈ B, (e.card - 2)
    (∀ P ⊆ H, ∀ R ⊆ H, ∀ L ⊆ P, ∀ A : Finset α,
      (↑L : Set (Finset α)).PairwiseDisjoint id → U L \ A ⊆ U R → R.card < L.card →
      ∃ T ⊆ A, T.card ≤ fee L ∧ ∃ W ⊆ H, U P \ T ⊆ U W ∧ W.card < P.card) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V))
      (C : Finset α) (f : V → α) (A : Finset V → Finset α)
      (P R L : Finset V → Finset (Finset α)) (k h z : ℕ),
    (∀ x ∈ F, P x ⊆ H) → (∀ x ∈ F, R x ⊆ P x) → (∀ x ∈ F, L x ⊆ R x) →
    (∀ x ∈ F, C ∪ x.image f = A x ∪ U (R x)) →
    (∀ x ∈ F, (↑(L x) : Set (Finset α)).PairwiseDisjoint id) →
    (∀ x ∈ F, ∀ y ∈ F, ∀ T ⊆ A x, T.card ≤ k → ∀ W ⊆ H,
      U (P y) \ T ⊆ U W → (P y).card ≤ W.card) →
    (∀ x ∈ F, fee (L x) ≤ k) → (∀ x ∈ F, (R x).card ≤ (L x).card+h) →
    (∀ x ∈ F, ∀ y ∈ F, x < y → (R x).card < (R y).card) →
    (∀ x ∈ F, (x.filter (fun v => f v ∈ U (L x))).card ≤ z) →
    let n := Fintype.card V
    (F.card : ℝ) ≤ (↑(h+1) : ℝ) * (n.choose (n/2) + z/(n+1:ℝ)*2^(n+1))) := by
  classical
  intro α _ H U fee
  constructor
  · intro P hp R hr L hl A hd hc hh
    exact deletion hp hr hl hd hc hh
  intro V _ _ F C f A P R L k h z hp hr hl hi hd ho hf hu hz hm n
  let M := fun x : Finset V => x.filter fun v => f v ∈ U (L x)
  let col := fun x => (R x).card % (h+1)
  have comp (x) (hx : x ∈ F) (y) (hy : y ∈ F) (hxy : x < y) (he : col x = col y) :
      ¬ M y ⊆ x := by
    intro hsub
    have cover : pool (L y) \ A x ⊆ pool (R x) := by
      intro w hw
      obtain ⟨hw',ha⟩ := mem_sdiff.mp hw
      have hrw : w ∈ C ∪ y.image f := by
        rw [hi y hy]
        exact mem_union_right _ (PacketCount.mono (hl y hy) hw')
      have hxw : w ∈ C ∪ x.image f := by
        rcases mem_union.mp hrw with hC | him
        · exact mem_union_left _ hC
        obtain ⟨v,hv,rfl⟩ := mem_image.mp him
        exact mem_union_right _ (mem_image.mpr ⟨v,hsub (mem_filter.mpr ⟨hv,hw'⟩),rfl⟩)
      rw [hi x hx] at hxw
      exact (mem_union.mp hxw).resolve_left ha
    have hle : (L y).card ≤ (R x).card := by
      by_contra! ht
      obtain ⟨T,hts,hc,W,hws,hcov,hw⟩ :=
        deletion (hp y hy) ((hr x hx).trans (hp x hx)) ((hl y hy).trans (hr y hy))
          (hd y hy) cover ht
      exact (not_lt_of_ge (ho x hx y hy T hts (hc.trans (hf y hy)) W hws hcov)) hw
    exact gap (hz x hx y hy hxy) ((hu y hy).trans (Nat.add_le_add_right hle h)) he
  have map : Set.MapsTo col (↑F : Set (Finset V)) (↑(range (h+1)) : Set ℕ) :=
    fun x _ => mem_range.mpr (Nat.mod_lt _ (by omega))
  let score : ℝ := n.choose (n/2) + z/(n+1:ℝ)*2^(n+1)
  calc
    (F.card:ℝ) = ∑ i ∈ range (h+1), ((F.filter (fun x => col x = i)).card:ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise map
    _ ≤ ∑ _i ∈ range (h+1), score := by
      refine sum_le_sum fun i _ => countFam _ M z (fun y _ => filter_subset _ _)
        (fun y hy => hm y (mem_filter.mp hy).1) ?_
      intro x hx y hy hxy
      exact comp x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    _ = _ := by simp [score,mul_add]
