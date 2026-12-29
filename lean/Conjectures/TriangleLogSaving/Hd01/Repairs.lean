import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

-- ResCan
section
open Finset Filter

noncomputable section
namespace HD01.Res

abbrev Tag := ℕ × ℕ
abbrev Side := Fin 4
abbrev Vec := Side → Tag → ℤ
abbrev Labels (α : Type) := Side → α → Tag
abbrev Links := Side → Tag → Tag → Prop

def ray (i : Side) (a : Tag) : Vec :=
  fun j t => if i = j then if a = t then 1 else 0 else 0

def shift (i : Side) (a b : Tag) : Vec := ray i a - ray i b

variable {α : Type}

def leaf (l : Labels α) (e : α) : Vec := ∑ i, ray i (l i e)

def score (l : Labels α) (P : Finset α) (x : α → ℤ) : Vec :=
  ∑ e ∈ P, x e • leaf l e

theorem score_apply (l : Labels α) (P : Finset α) (x : α → ℤ) (i : Side) (a : Tag) :
    score l P x i a = ∑ e ∈ P, if l i e = a then x e else 0 := by
  simp [score, leaf, ray, Finset.sum_apply]

variable [DecidableEq α]

/-- At most c entries suffice, even after a prescribed set F is forbidden. -/
def Can (l : Labels α) (U : Finset α) (D c : ℕ) (v : Vec) : Prop :=
  ∀ F : Finset α, F.card + c ≤ D →
    ∃ P : Finset α, P ⊆ U \ F ∧ P.card ≤ c ∧
      ∃ x : α → ℤ, (∀ e ∈ P, |x e| ≤ 1) ∧ score l P x = v

variable {l : Labels α} {U W : Finset α} {D c d : ℕ} {v w : Vec}

theorem can_zero : Can l U D c 0 := by
  intro F _
  exact ⟨∅, empty_subset _, by simp, fun _ => 0, by simp, by simp [score]⟩

theorem Can.mono (h : Can l U D c v) (hu : U ⊆ W) (hc : c ≤ d) : Can l W D d v := by
  intro F hf
  obtain ⟨P, hp, hn, hx⟩ := h F (by omega)
  exact ⟨P, hp.trans (sdiff_subset_sdiff hu (Subset.refl _)), hn.trans hc, hx⟩

theorem Can.neg (h : Can l U D c v) : Can l U D c (-v) := by
  intro F hf
  obtain ⟨P, hp, hn, x, hx, rfl⟩ := h F hf
  exact ⟨P, hp, hn, fun e => -x e, fun e he => by simpa using hx e he,
    by simp [score, sum_neg_distrib]⟩

theorem merge (l : Labels α) (P Q : Finset α) (x y : α → ℤ) (h : Disjoint P Q) :
    score l (P ∪ Q) (fun e => if e ∈ P then x e else y e) = score l P x + score l Q y := by
  unfold score
  rw [sum_union h]
  congr 1
  · exact sum_congr rfl fun e he => by simp [he]
  · exact sum_congr rfl fun e he => by simp [disjoint_right.mp h he]

theorem can_step
    (h : ∀ F : Finset α, F.card + (c + d) ≤ D →
      ∃ P : Finset α, P ⊆ U \ F ∧ P.card ≤ c ∧
        ∃ x : α → ℤ, (∀ e ∈ P, |x e| ≤ 1) ∧ Can l U D d (v - score l P x)) :
    Can l U D (c + d) v := by
  intro F hf
  obtain ⟨P, hp, hn, x, hx, k⟩ := h F hf
  obtain ⟨Q, hq, hm, y, hy, hy'⟩ := k (F ∪ P) (by
    have := card_union_le F P
    omega)
  have hd : Disjoint P Q := disjoint_right.mpr fun e he he' =>
    (mem_sdiff.mp (hq he)).2 (mem_union_right _ he')
  rw [sub_eq_iff_eq_add'.mp hy'.symm]
  refine ⟨P ∪ Q, union_subset hp (hq.trans (sdiff_subset_sdiff
    (Subset.refl _) subset_union_left)), (card_union_le P Q).trans (Nat.add_le_add hn hm),
    _, ?_, merge l P Q x y hd⟩
  intro e he
  rcases mem_union.mp he with he | he
  · simpa [he] using hx e he
  · simpa [disjoint_right.mp hd he] using hy e he

theorem Can.add (h : Can l U D c v) (k : Can l U D d w) :
    Can l U D (c + d) (v + w) := by
  apply can_step
  intro F hf
  obtain ⟨P, hp, hn, x, hx, rfl⟩ := h F (by omega)
  exact ⟨P, hp, hn, x, hx, by simpa using k⟩

theorem Can.sum {β : Type} {s : Finset β} {f : β → Vec}
    (h : ∀ a ∈ s, Can l U D c (f a)) : Can l U D (s.card * c) (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (can_zero (l := l) (U := U) (D := D) (c := 0))
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha, add_mul, one_mul, Nat.add_comm, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))

theorem Can.mult (h : Can l U D c v) (n : ℕ) : Can l U D (n * c) ((n : ℤ) • v) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_smul]; exact can_zero
  | succ n ih =>
    rw [Nat.succ_mul, Nat.cast_succ, add_smul, one_smul]
    exact ih.add h

theorem Can.int (h : Can l U D c v) (z : ℤ) (hz : |z| ≤ d) : Can l U D (d * c) (z • v) := by
  have ha := abs_le.mp hz
  have ht := (h.mult z.natAbs).mono (Subset.refl _)
    (Nat.mul_le_mul_right c (show z.natAbs ≤ d by omega))
  rcases le_total 0 z with he | he
  · rwa [Int.natAbs_of_nonneg he] at ht
  · rw [show (z.natAbs : ℤ) = -z by omega, neg_smul] at ht
    simpa only [neg_neg] using ht.neg

end HD01.Res
end
end

-- ResRounds
section
open Finset Filter

noncomputable section
namespace HD01.Res

variable {α : Type} {l : Labels α} {U W S : Finset α} {R : Links} {m : ℕ}

def Pair (l : Labels α) (R : Links) (U : Finset α) (i : Side) (a b : Tag) : Prop :=
  ∃ e ∈ U, ∃ f ∈ U, l i e = a ∧ l i f = b ∧ ∀ j, j ≠ i → R j (l j e) (l j f)

theorem Pair.mono {i : Side} {a b : Tag} (h : Pair l R U i a b) (hu : U ⊆ W) :
    Pair l R W i a b := by
  obtain ⟨e, he, f, hf, h'⟩ := h
  exact ⟨e, hu he, f, hu hf, h'⟩

variable [DecidableEq α]

private theorem union_bound {β : Type} (s : Finset β) (g : β → Finset α) (c : ℕ)
    (hg : ∀ a ∈ s, (g a).card ≤ c) : (s.biUnion g).card ≤ s.card * c :=
  card_biUnion_le.trans (sum_le_card_nsmul s (fun a => (g a).card) c hg)

private theorem one_pair (l : Labels α) (R : Links) (U : Finset α) (i : Side) (a b : Tag) :
    ∃ P : Finset α, P ⊆ U ∧ P.card ≤ 2 ∧ (Pair l R U i a b → Pair l R P i a b) := by
  by_cases h : Pair l R U i a b
  · obtain ⟨e, he, f, hf, h'⟩ := h
    refine ⟨{e,f}, by simp [Finset.subset_iff, he, hf], ?_, fun _ => ⟨e, by simp, f, by simp, h'⟩⟩
    exact (card_insert_le e {f}).trans (by simp)
  · exact ⟨∅, empty_subset _, by simp, fun hi => (h hi).elim⟩

/-- One round records one feasible pair for each request. Overlaps within
a round do not matter since only one request will draw on that round. -/
theorem one_round (R : Links) (hu : U ⊆ S) (hm : ∀ i, (S.image (l i)).card ≤ m) :
    ∃ P : Finset α, P ⊆ U ∧ P.card ≤ 4 * (m * (m * 2)) ∧
      ∀ i a b, Pair l R U i a b → Pair l R P i a b := by
  choose p hp hn hk using one_pair l R U
  let L (i : Side) := S.image (l i)
  let q (i : Side) (a : Tag) := (L i).biUnion (p i a)
  let r (i : Side) := (L i).biUnion (q i)
  refine ⟨univ.biUnion r, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hi
    obtain ⟨b, _, hb⟩ := mem_biUnion.mp ha
    exact hp i a b hb
  · have hn' (i : Side) (a : Tag) : (q i a).card ≤ m * 2 :=
      (union_bound (L i) (p i a) 2 (fun b _ => hn i a b)).trans (Nat.mul_le_mul_right _ (hm i))
    have hr (i : Side) : (r i).card ≤ m * (m * 2) :=
      (union_bound (L i) (q i) (m * 2) (fun a _ => hn' i a)).trans (Nat.mul_le_mul_right _ (hm i))
    simpa only [Side, card_univ, Fintype.card_fin] using
      union_bound univ r (m * (m * 2)) (fun i _ => hr i)
  · intro i a b h
    refine (hk i a b h).mono ?_
    obtain ⟨e, he, f, hf, rfl, rfl, _⟩ := h
    exact fun z hz => mem_biUnion.mpr ⟨i, mem_univ _,
      mem_biUnion.mpr ⟨_, mem_image_of_mem _ (hu he),
        mem_biUnion.mpr ⟨_, mem_image_of_mem _ (hu hf), hz⟩⟩⟩

theorem rounds (R : Links) (D : ℕ) (hu : U ⊆ S) (hm : ∀ i, (S.image (l i)).card ≤ m) :
    ∃ T : Finset α, T ⊆ U ∧ U.card ≤ T.card + D * (4 * (m * (m * 2))) ∧
      ∀ F : Finset α, F.card < D → ∀ i a b, Pair l R T i a b → Pair l R ((U \ T) \ F) i a b := by
  induction D generalizing U with
  | zero => exact ⟨U, Subset.refl _, by simp, fun _ hf => (Nat.not_lt_zero _ hf).elim⟩
  | succ D ih =>
    obtain ⟨P, hp, hn, hk⟩ := one_round R hu hm
    obtain ⟨T, ht, hx, hy⟩ := ih (U := U \ P) (sdiff_subset.trans hu)
    refine ⟨T, ht.trans sdiff_subset, ?_, ?_⟩
    · rw [Nat.succ_mul]
      have := card_sdiff_add_card_eq_card hp
      omega
    intro F hf i a b h
    by_cases hd : Disjoint P F
    · refine (hk i a b (h.mono (ht.trans sdiff_subset))).mono ?_
      intro e he
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hp he, fun he' => (mem_sdiff.mp (ht he')).2 he⟩,
        disjoint_left.mp hd he⟩
    · obtain ⟨e, he, he'⟩ := not_disjoint_iff.mp hd
      have hlt : (F \ P).card < F.card :=
        card_lt_card ⟨sdiff_subset, fun h' => (mem_sdiff.mp (h' he')).2 he⟩
      refine (hy (F \ P) (by omega) i a b h).mono ?_
      intro z hz
      obtain ⟨hz', hnz⟩ := mem_sdiff.mp hz
      obtain ⟨hz'', hnt⟩ := mem_sdiff.mp hz'
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hz'').1, hnt⟩, fun h' =>
        hnz (mem_sdiff.mpr ⟨h', (mem_sdiff.mp hz'').2⟩)⟩

end HD01.Res
end
end

-- ResLayers
section
open Finset Filter

noncomputable section
namespace HD01.Res

variable {α : Type}

structure Rules (l : Labels α) (T : Finset α) (q : ℕ) (R : ℕ → Links) : Prop where
  refl : ∀ n i a, R n i a a
  symm : ∀ {n i a b}, R n i a b → R n i b a
  mono : ∀ {n k i a b}, n ≤ k → R n i a b → R k i a b
  triple : ∀ {n i a b c d}, R n i a b → R n i b c → R n i c d → R (n+1) i a d
  close : ∀ {n}, n < q → ∀ e ∈ T, ∀ f ∈ T, ∀ i,
    (∀ j, j ≠ i → R n j (l j e) (l j f)) → R (n+1) i (l i e) (l i f)

variable [DecidableEq α] {l : Labels α} {U T S : Finset α} {D m n : ℕ}

def links (l : Labels α) (S U : Finset α) (D n : ℕ) : Links :=
  fun i a b => Can l (S \ U) D (6^n) (shift i a b)

theorem correction (i : Side) (e f : α)
    (h : ∀ j, j ≠ i → links l S U D n j (l j e) (l j f)) :
    Can l (S \ U) D (4 * 6^n) (shift i (l i e) (l i f) - (leaf l e - leaf l f)) := by
  let v (j : Side) := shift j (l j e) (l j f)
  have hv (j : Side) (_ : j ∈ (univ : Finset Side)) :
      Can l (S \ U) D (6^n) ((if j = i then v j else 0) - v j) := by
    by_cases hj : j = i
    · simpa only [hj, ↓reduceIte, sub_self] using
        (can_zero (l := l) (U := S \ U) (D := D) (c := 6^n))
    · simp only [hj, ↓reduceIte, zero_sub]
      exact (Can.neg (h j hj))
  have ht := Can.sum hv
  rw [show (univ : Finset Side).card = 4 by simp [Side], sum_sub_distrib, sum_ite_eq',
    ite_eq_left (mem_univ _)] at ht
  simpa only [v, shift, sum_sub_distrib, leaf] using ht

theorem next_link (hu : U ⊆ S) (ht : T ⊆ U) (i : Side) (a b : Tag)
    (h : ∀ F : Finset α, F.card < D → Pair l (links l S U D n) ((U \ T) \ F) i a b) :
    links l S T D (n+1) i a b := by
  by_cases hab : a = b
  · rw [hab, links, shift, sub_self]
    exact can_zero
  have hpow : 2 + 4 * 6^n ≤ 6^(n+1) := by
    have hp : 0 < (6 : ℕ)^n := by positivity
    rw [pow_succ]
    omega
  refine Can.mono (can_step ?_) (Subset.refl _) hpow
  intro F hf
  obtain ⟨e, he, f, hf', rfl, rfl, hj⟩ := h F (by omega)
  have hef : e ≠ f := fun heq => hab (congrArg (l i) heq)
  have hsub : (U \ T) \ F ⊆ (S \ T) \ F :=
    sdiff_subset_sdiff (sdiff_subset_sdiff hu (Subset.refl _)) (Subset.refl _)
  let x (z : α) : ℤ := if z = e then 1 else -1
  refine ⟨{e,f}, ?_, (card_insert_le e {f}).trans (by simp), x, ?_, ?_⟩
  · exact insert_subset (hsub he) (singleton_subset_iff.mpr (hsub hf'))
  · intro z _
    dsimp only [x]
    split <;> simp
  · have hx : score l {e,f} x = leaf l e - leaf l f := by
      rw [score, sum_insert (by simpa using hef), sum_singleton]
      simp only [x, ↓reduceIte, Ne.symm hef, one_smul, neg_smul, sub_eq_add_neg]
    rw [hx]
    exact (correction i e f hj).mono (sdiff_subset_sdiff (Subset.refl _) ht) le_rfl

/-- Every level is formed on a decreasing pool. A relation uses only
entries removed up to that level. -/
theorem layers (q D : ℕ) (hm : ∀ i, (S.image (l i)).card ≤ m) :
    ∃ T : Finset α, T ⊆ S ∧ S.card ≤ T.card + q * (D * (4 * (m * (m * 2)))) ∧
      ∃ R : ℕ → Links, Rules l T q R ∧
        ∀ n ≤ q, ∀ i a b, R n i a b → Can l (S \ T) D (6^n) (shift i a b) := by
  let cost := D * (4 * (m * (m * 2)))
  have step (n : ℕ) (U : Finset α) :
      ∃ V : Finset α, V ⊆ U ∧ U.card ≤ V.card + cost ∧ (U ⊆ S →
        ∀ i a b, Pair l (links l S U D n) V i a b → links l S V D (n+1) i a b) := by
    by_cases hu : U ⊆ S
    · obtain ⟨V, hv, hn, h⟩ := rounds (links l S U D n) D hu hm
      exact ⟨V, hv, hn, fun _ i a b hi => next_link hu hv i a b (fun F hf => h F hf i a b hi)⟩
    · exact ⟨U, Subset.refl _, Nat.le_add_right _ _, fun h => (hu h).elim⟩
  choose g hg hn hclose using step
  let P := Nat.rec (motive := fun _ => Finset α) S g
  have hp : Antitone P := antitone_nat_of_succ_le fun n => hg n (P n)
  have hcard (n : ℕ) : S.card ≤ (P n).card + n * cost := by
    induction n with
    | zero => rw [show P 0 = S from rfl, zero_mul, add_zero]
    | succ n ih =>
      have hu : (P n).card ≤ (P (n+1)).card + cost := hn n (P n)
      rw [Nat.succ_mul]
      omega
  let R (n : ℕ) := links l S (P n) D n
  refine ⟨P q, hp (Nat.zero_le q), hcard q, R, ?_, ?_⟩
  · constructor
    · intro n i a
      rw [show R n = links l S (P n) D n from rfl, links, shift, sub_self]
      exact can_zero
    · intro n i a b h
      have hh := Can.neg h
      rw [shift, neg_sub] at hh
      exact hh
    · intro n k i a b hnk h
      exact Can.mono h (sdiff_subset_sdiff (Subset.refl _) (hp hnk))
        (Nat.pow_le_pow_right (by decide) hnk)
    · intro n i a b c d hab hbc hcd
      have h := Can.add (Can.add hab hbc) hcd
      rw [shift, shift, shift, sub_add_sub_cancel, sub_add_sub_cancel] at h
      refine Can.mono h (sdiff_subset_sdiff (Subset.refl _) (hg n (P n))) ?_
      rw [pow_succ]
      omega
    · intro n hnq e he f hf i hij
      exact hclose n (P n) (hp (Nat.zero_le n)) i _ _
        ⟨e, hp hnq he, f, hp hnq hf, rfl, rfl, hij⟩
  · intro n hnq i a b h
    exact Can.mono h (sdiff_subset_sdiff (Subset.refl _) (hp hnq)) le_rfl

end HD01.Res
end
end
