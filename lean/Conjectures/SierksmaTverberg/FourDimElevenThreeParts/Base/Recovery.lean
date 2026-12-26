import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Geometry.FourDimTwelve

section
open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery
variable {C I J : Type} [Fintype I] [Fintype J] [Fintype C]

def quiet (e : Pairing I J) (v : C → J → K) : Finset C :=
  univ.filter fun j => ¬v j e.fst ≠ v j e.snd

def old (e : Pairing I J) (v : C → J → K) (j : C) : I → K :=
  v j ∘ e.rest

lemma split (e : Pairing I J) (v : C → J → K) {M : Type} [AddCommMonoid M] (f : C → M) :
    (∑ j ∈ e.active v, f j) + (∑ j ∈ quiet e v, f j) = ∑ j, f j :=
  sum_filter_add_sum_filter_not univ (fun j => v j e.fst ≠ v j e.snd) f

lemma test_with (e : Pairing I J) (S : Finset I) (q : J → K) (a : J)
    (ha : ∀ i, a ≠ e.rest i) :
    test (insert a (S.image e.rest)) q =
      test S (q ∘ e.rest) + (q e.fst + q e.snd + q a) := by
  have h : a ∉ S.image e.rest := by
    intro hc
    obtain ⟨i,_,hi⟩ := mem_image.mp hc
    exact ha i hi.symm
  unfold test total
  rw [sum_insert h,sum_image e.inj.injOn,e.sum q]
  simp only [Function.comp_apply]
  ring

lemma test_count (e : Pairing I J) (S : Finset I) (a : J)
    (ha : ∀ i, a ≠ e.rest i) :
    (insert a (S.image e.rest)).card = S.card + 1 := by
  have h : a ∉ S.image e.rest := by
    intro hc
    obtain ⟨i,_,hi⟩ := mem_image.mp hc
    exact ha i hi.symm
  rw [card_insert_of_notMem h,card_image_of_injective _ e.inj]

def BalancedDigit (f : K → ℤ) : Prop :=
  ∀ t a b : K, f (t+(a+b+a)) + f (t+(a+b+b)) = if a ≠ b then -f t else 2*f t

lemma digit_bal : BalancedDigit digit := by
  unfold BalancedDigit
  decide

lemma part_bal : BalancedDigit realPart := by
  unfold BalancedDigit
  decide


lemma pair_test (e : Pairing I J) {s : C → ℤ} {v : C → J → K}
    {f : K → ℤ} (hf : BalancedDigit f) (h : FourierLaw f s v)
    (S : Finset I) (hc : (Fintype.card J : K) + ((S.card + 1 : ℕ) : K) = 0) :
    2 * (∑ j ∈ quiet e v, s j * f (test S (old e v j))) =
      ∑ j ∈ e.active v, s j * f (test S (old e v j)) := by
  let F (j : C) := s j * f (test S (old e v j))
  have form (a : J) (ha : ∀ i, a ≠ e.rest i) :
      ∑ j, s j * f (test S (old e v j) +
        (v j e.fst + v j e.snd + v j a)) = 0 := by
    have hd := h.test_zero (insert a (S.image e.rest)) (by rw [test_count e S a ha]; exact hc)
    simp only [test_with e S _ a ha] at hd
    exact hd
  have comb : (∑ j, if v j e.fst ≠ v j e.snd then -F j else 2 * F j) = 0 := by
    have hg := congrArg₂ (· + ·) (form e.fst e.outFst) (form e.snd e.outSnd)
    rw [← Finset.sum_add_distrib,add_zero] at hg
    refine Eq.trans ?_ hg
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_add,hf]
    dsimp [F]
    split <;> ring
  rw [← split e v] at comb
  have h₁ : (∑ j ∈ e.active v, if v j e.fst ≠ v j e.snd then -F j else 2 * F j) =
      -∑ j ∈ e.active v, F j := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j hj => if_pos (mem_filter.mp hj).2
  have h₂ : (∑ j ∈ quiet e v, if v j e.fst ≠ v j e.snd then -F j else 2 * F j) =
      2 * ∑ j ∈ quiet e v, F j := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => if_neg (mem_filter.mp hj).2
  rw [h₁,h₂] at comb
  exact (neg_add_eq_zero.mp comb).symm


lemma centered_pair (e : Pairing Nine.B Nine.X)
    {s : C → ℤ} {v : C → Nine.X → K} (h : FourierLaw realPart s v)
    (i k : Nine.B) (hik : i ≠ k) :
    2 * (∑ j ∈ quiet e v, s j * realPart
      ((v j (e.rest i) - total (old e v j)) + (v j (e.rest k) - total (old e v j)))) =
      ∑ j ∈ e.active v, s j * realPart
      ((v j (e.rest i) - total (old e v j)) + (v j (e.rest k) - total (old e v j))) := by
  have he : Fintype.card Nine.X = 9 := by simp [Nine.X,SignedTV.Free,SignedTV.Index]
  have hp := pair_test e part_bal h {i,k} (by
    rw [he,card_pair hik]
    decide)
  have hf (x : Nine.B → K) : test {i,k} x = (x i - total x) + (x k - total x) := by
    unfold test
    rw [sum_pair hik]
    exact (show ∀ a b t : K, t+(a+b)=(a-t)+(b-t) by decide) _ _ _
  simp only [hf] at hp
  exact hp

lemma nine_pair (e : Pairing Nine.X X)
    {s : C → ℤ} {v : C → X → K} (h : FourierLaw digit s v)
    (S : Finset Nine.X) (hs : S.card = 0 ∨ S.card = 3) :
    2 * (∑ j ∈ quiet e v, s j * digit (test S (old e v j))) =
      ∑ j ∈ e.active v, s j * digit (test S (old e v j)) := by
  apply pair_test e digit_bal h
  rw [cardX]
  rcases hs with h|h <;> rw [h] <;> decide

lemma size9 : Fintype.card Nine.X = 9 := by
  simp [Nine.X,SignedTV.Free,SignedTV.Index]

structure NineFrame (s : C → ℤ) (v : C → Nine.X → K) : Prop where
  units : ∀ j, s j = 1 ∨ s j = -1
  cap : boundedColors v
  four : FourLaw s v
  even : FourierLaw realPart s v
  range : 8 ≤ Fintype.card C ∧ Fintype.card C ≤ 10
  distance : ∀ a b, a ≠ b → 2 * Fintype.card C ≤ gap v a b + 15

lemma first {s : C → ℤ} {v : C → X → K}
    (hu : ∀ j, s j = 1 ∨ s j = -1) (hc : boundedColors v)
    (hm : MomentLaw s v) (hf : FourierLaw digit s v) (hn : Fintype.card C ≤ 15) :
    ∃ e : Pairing Nine.X X, Nearest e v ∧ NineFrame (e.coeff s v) (e.column v) := by
  obtain ⟨e,he⟩ := exists_nearest (I:=Nine.X) v (by rw [size9, cardX])
  refine ⟨e, he, e.units s v hu, e.cap v hc, e.five hm, e.odd_contract s v hf,
    ⟨(e.five hm).min_size,?_⟩,?_⟩
  · have h := he.eleven cardX
    rw [Fintype.card_coe]
    omega
  · intro a b hab
    rw [Fintype.card_coe]
    exact (he.inherit_bound hab).trans (Nat.add_le_add_left hn _)

structure SevenFrame (L : ℕ) (z : C → Nine.B → K) : Prop where
  size : 4 ≤ Fintype.card C ∧ 2*L ≤ Fintype.card C+15 ∧ 4*Fintype.card C ≤ 3*L
  rows : ∀ i, ∑ j, z j i = 0
  columns : ∀ j, ∑ i, z j i = 0
  pair : ∀ i k, i ≠ k → ∑ j, digit (z j i + z j k) = 0
  dist : ∀ i k, i ≠ k → 2 ≤ gap z i k ∧ 2*Fintype.card C ≤ gap z i k + L
  cap : boundedColors z
  nonzero : ∀ a b c d e f, [a,b,c,d,e,f].Nodup →
    ∑ j, (z j a - z j b) * (z j c - z j d) * (z j e - z j f) ≠ 0

lemma dist_seven {s : C → ℤ} {v : C → Nine.B → K} (h : ThreeLaw s v)
    {a b : Nine.B} (hab : a ≠ b) : 2 ≤ gap v a b := by
  obtain ⟨e,ha,hb⟩ := Pairing.choose (I := Fin 5) hab (by decide)
  have hl := (e.three h).min_size
  rw [Fintype.card_coe] at hl
  change 2 ≤ gap v e.fst e.snd at hl
  rwa [ha,hb] at hl

lemma second {s : C → ℤ} {v : C → Nine.X → K} (h : NineFrame s v) :
    ∃ e : Pairing Nine.B Nine.X, Nearest e v ∧
      SevenFrame (Fintype.card C) (ElevenGeom.normalize (e.coeff s v) (e.column v)) := by
  obtain ⟨e,he⟩ := exists_nearest (I := Nine.B) v (by rw [size9]; decide)
  have hu := e.units s v h.units
  have hf := e.even_contract s v h.even
  have ht := e.four h.four
  refine ⟨e, he, ⟨ht.min_size,?_,?_⟩, normalize_row hu hf, normalize_column _ _,
    normalize_pair hu hf, ?_, normalize_cap hu (e.cap v h.cap), normalize_three ht⟩
  · rw [Fintype.card_coe]
    exact h.distance _ _ e.ne
  · rw [Fintype.card_coe]
    exact he.nine size9
  · intro i k hik
    rw [normalize_gap hu, Fintype.card_coe]
    exact ⟨dist_seven ht hik, he.inherit_bound hik⟩

lemma width_cases {L : ℕ} {z : C → Nine.B → K}
    (h : SevenFrame L z) (lo : 8 ≤ L) (hi : L ≤ 10) :
    (L = 8 ∧ (Fintype.card C = 4 ∨ Fintype.card C = 5 ∨ Fintype.card C = 6)) ∨
    (L = 9 ∧ (Fintype.card C = 4 ∨ Fintype.card C = 5 ∨ Fintype.card C = 6)) ∨
    (L = 10 ∧ (Fintype.card C = 5 ∨ Fintype.card C = 6 ∨ Fintype.card C = 7)) := by
  have := h.size
  omega

def orient (e : Pairing I J) (v : C → J → K) (j : C) : K :=
  if v j e.fst = v j e.snd then 1 else v j e.fst - v j e.snd

def chart (e : Pairing I J) (v : C → J → K) (j : C) (a : J) : K :=
  orient e v j * (v j a - v j e.fst)

lemma orient_ne (e : Pairing I J) (v : C → J → K) (j : C) :
    orient e v j ≠ 0 := by
  unfold orient
  split
  · exact one_ne_zero
  · exact sub_ne_zero.mpr ‹_›

lemma chart_fst (e : Pairing I J) (v : C → J → K) (j : C) :
    chart e v j e.fst = 0 := by simp [chart]

lemma chart_snd (e : Pairing I J) (v : C → J → K) (j : C) :
    chart e v j e.snd = if j ∈ e.active v then -1 else 0 := by
  simp only [chart, orient, Pairing.active, mem_filter, mem_univ, true_and]
  exact (show ∀ a b : K, (if a = b then 1 else a-b)*(b-a) =
     if a ≠ b then -1 else 0 by decide) _ _

lemma chart_gap (e : Pairing I J) (v : C → J → K) (a b : J) :
    gap (chart e v) a b = gap v a b := by
  unfold gap
  congr 1
  ext j
  simp [chart, orient_ne e v j]

lemma chart_cap (e : Pairing I J) {v : C → J → K} (hv : boundedColors v) :
    boundedColors (chart e v) := by
  intro j c
  refine le_trans (card_le_card ?_) (hv j (c/(orient e v j) + v j e.fst))
  intro i hi
  have hs : orient e v j * (v j i - v j e.fst) = c := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,(sub_eq_iff_eq_add.mp
    ((eq_div_iff (orient_ne e v j)).mpr ((mul_comm _ _).trans hs)))⟩

lemma test_affine (w : J → K) (a b : K) (S : Finset J)
    (h : (Fintype.card J : K) + (S.card : K) = 0) :
    test S (fun i => a * (w i - b)) = a * test S w := by
  simp only [test,total,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_add, sub_add_sub_comm, ← add_mul, h, zero_mul, sub_zero]

lemma chart_tests (e : Pairing Nine.B Nine.X) {s : C → ℤ} {v : C → Nine.X → K}
    (h : FourierLaw realPart s v) (S : Finset Nine.X) (hs : S.card = 0 ∨ S.card = 3) :
    ∑ j, s j * realPart (test S (chart e v j)) = 0 := by
  refine Eq.trans ?_ (h.triple S hs)
  refine sum_congr rfl fun j _ => ?_
  have hn : (Fintype.card Nine.X : K) + (S.card : K) = 0 := by
    rw [size9]
    rcases hs with h|h <;> rw [h] <;> decide
  unfold chart
  rw [test_affine _ _ _ _ hn]
  simp [realPart, orient_ne e v j]

def recenter (e : Pairing Nine.B Nine.X) (v : C → Nine.X → K)
    (j : C) (i : Nine.B) : K :=
  v j (e.rest i) - total (old e v j)

lemma recenter_zero (e : Pairing Nine.B Nine.X) (v : C → Nine.X → K) (j : C) :
    ∑ i, recenter e v j i = 0 := by
  simp only [recenter, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [show (Fintype.card Nine.B : K) = 1 by decide, one_mul]
  exact sub_self _

lemma recenter_live (e : Pairing Nine.B Nine.X) {s : C → ℤ} {v : C → Nine.X → K}
    (u : ∀ j, s j = 1 ∨ s j = -1) (j : ↥(e.active v)) (i : Nine.B) :
    (s j.val : K) * ElevenGeom.normalize (e.coeff s v) (e.column v) j i =
    orient e v j.val * recenter e v j.val i := by
  have f := (mem_filter.mp j.property).2
  simp only [ElevenGeom.normalize, Pairing.coeff, Pairing.column, Int.cast_mul, digit_cast,
    orient, if_neg f, recenter, old, Function.comp_apply]
  rcases u j.val with h|h <;> rw [h] <;> push_cast <;> ring

lemma chart_active (e : Pairing Nine.B Nine.X) {s : C → ℤ} {v : C → Nine.X → K}
    (u : ∀ j, s j = 1 ∨ s j = -1) (j : ↥(e.active v)) :
    ∃ t : K, ∀ i : Nine.B, chart e v j.val (e.rest i) =
      1 + (s j.val : K) * (ElevenGeom.normalize (e.coeff s v) (e.column v) j i + t) := by
  refine ⟨(s j.val : K) * (orient e v j.val * (total (old e v j.val) - v j.val e.fst) - 1), ?_⟩
  intro i
  rw [mul_add, recenter_live e u j i]
  unfold chart recenter
  rcases u j.val with h|h <;> rw [h] <;> push_cast <;> ring

lemma chart_quiet (e : Pairing Nine.B Nine.X) (v : C → Nine.X → K)
    (j : ↥(quiet e v)) :
    ∃ t : K, ∀ i : Nine.B, chart e v j.val (e.rest i) = recenter e v j.val i + t := by
  have he : v j.val e.fst = v j.val e.snd := not_ne_iff.mp (mem_filter.mp j.property).2
  refine ⟨total (old e v j.val) - v j.val e.fst, ?_⟩
  intro i
  unfold chart orient recenter
  rw [if_pos he]
  ring

lemma pair_invariant (a b d : K) (hd : d ≠ 0) :
    realPart (d*a+d*b) = realPart (a+b) := by
  rw [← mul_add]
  simp [realPart, hd]

lemma matching (e : Pairing Nine.B Nine.X) {s : C → ℤ} {v : C → Nine.X → K}
    (hu : ∀ j, s j = 1 ∨ s j = -1) (h : FourierLaw realPart s v)
    (i k : Nine.B) (hik : i ≠ k) :
    let z := ElevenGeom.normalize (e.coeff s v) (e.column v)
    2 * (∑ j : ↥(quiet e v), s j.val * realPart
        (recenter e v j.val i + recenter e v j.val k)) =
      ∑ j : ↥(e.active v), s j.val * realPart (z j i + z j k) := by
  have c := centered_pair e h i k hik
  rw [sum_subtype (quiet e v) (fun _ => Iff.rfl), sum_subtype (e.active v) (fun _ => Iff.rfl)] at c
  refine c.trans ?_
  apply sum_congr rfl
  intro j _
  change _ * realPart (recenter e v j.val i + recenter e v j.val k) = _
  rw [← pair_invariant _ _ _ (orient_ne e v j.val), ← recenter_live e hu j i,
    ← recenter_live e hu j k, pair_invariant _ _ _ (normalize_nz hu j.val)]

def level (s : C → ℤ) (v : C → X → K) (j : C) (i : X) : K :=
  (s j : K) * (v j i + total (v j))

lemma level_zero (s : C → ℤ) (v : C → X → K) (j : C) :
    total (level s v j) = 0 := by
  simp only [level, total, ← mul_sum, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, cardX]
  have l (a : K) : a + 11*a = 0 := by revert a; decide
  norm_num
  exact Or.inr (l _)

lemma level_gap {s : C → ℤ} (hu : ∀ j, s j = 1 ∨ s j = -1)
    (v : C → X → K) (a b : X) : gap (level s v) a b = gap v a b := by
  unfold gap
  congr 1
  ext j
  simp [level, normalize_nz hu j]

lemma level_tests {s : C → ℤ} {v : C → X → K}
    (hu : ∀ j, s j = 1 ∨ s j = -1)
    (h : FourierLaw digit s v) (S : Finset X) (hc : S.card = 1 ∨ S.card = 4) :
    ∑ j, digit (∑ i ∈ S, level s v j i) = 0 := by
  have hs : (S.card : K) = 1 := by rcases hc with h|h <;> rw [h] <;> decide
  refine Eq.trans ?_ (h.fourfold S hc)
  refine sum_congr rfl fun j _ => ?_
  simp only [level, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, hs, one_mul, test]
  rw [add_comm]
  rcases hu j with he|he <;> simp only [he, Int.cast_neg, Int.cast_one, neg_mul, one_mul, digit_neg]

lemma level_row {s : C → ℤ} {v : C → X → K}
    (hu : ∀ j, s j = 1 ∨ s j = -1)
    (h : FourierLaw digit s v) (i : X) :
    ∑ j, level s v j i = 0 := by
  have he := congrArg (fun n : ℤ => (n : K)) (level_tests hu h {i} (.inl (card_singleton i)))
  simpa only [sum_singleton, Int.cast_sum, digit_cast, Int.cast_zero] using he

def offset (r : I) (v : C → I → K) (j : C) (i : I) : K := v j i - v j r

lemma offset_total (r : Nine.X) (v : C → Nine.X → K) (j : C) :
    total (offset r v j) = total (v j) := by
  simp only [offset,total,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [show (Fintype.card Nine.X : K) = 0 by rw [size9]; decide, zero_mul, sub_zero]

lemma anchored (e : Pairing Nine.X X) (s : C → ℤ) (v : C → X → K)
    (r : Nine.X) (j : C) :
    let W := level s v
    let w := offset r (old e W)
    W j e.fst = total (w j) - (s j : K) * (v j e.fst - v j e.snd) ∧
    W j e.snd = total (w j) + (s j : K) * (v j e.fst - v j e.snd) := by
  dsimp only
  rw [offset_total]
  have he := level_zero s v j
  unfold total at he
  rw [e.sum] at he
  have h : level s v j e.fst + level s v j e.snd + total (old e (level s v) j) = 0 := by
    simpa only [total,old,Function.comp_apply,add_assoc,add_comm,add_left_comm] using he
  have hd : (s j : K) * (v j e.fst - v j e.snd) =
      level s v j e.fst - level s v j e.snd := by unfold level; ring
  rw [hd]
  exact (show ∀ a b t : K, a+b+t=0 → a=t-(a-b) ∧ b=t+(a-b) by decide) _ _ _ h

lemma active_anchors (e : Pairing Nine.X X) (s : C → ℤ) (v : C → X → K)
    (r : Nine.X) (j : ↥(e.active v)) :
    let W := level s v
    let w := offset r (old e W)
    W j.val e.fst = total (w j.val) - (e.coeff s v j : K) ∧
    W j.val e.snd = total (w j.val) + (e.coeff s v j : K) := by
  simp only [Pairing.coeff, Int.cast_mul, digit_cast]
  exact anchored e s v r j.val

lemma quiet_anchors (e : Pairing Nine.X X) (s : C → ℤ) (v : C → X → K)
    (r : Nine.X) (j : ↥(quiet e v)) :
    let W := level s v
    let w := offset r (old e W)
    W j.val e.fst = total (w j.val) ∧ W j.val e.snd = total (w j.val) := by
  have he : v j.val e.fst = v j.val e.snd := not_ne_iff.mp (mem_filter.mp j.property).2
  simpa only [sub_eq_zero.mpr he, mul_zero, sub_zero, add_zero] using anchored e s v r j.val

end ElevenGeom.Recovery
end
end

section
namespace ElevenGeom.Recovery

def Zhex (m h : ℕ) (i : Nine.B) (j : Fin m) : K :=
  (((h >>> (2*(i.val*m+j.val))) % 4 : ℕ) : K)

def shapes4 : List ℕ := [
  0xa599542418422a, 0xa521840018425a, 0xa599690096665a]

def shapes5 : List ℕ := [
  0x51a526464962829aa, 0x195a466115162829aa, 0x5102529a5042829aa,
  0x16589529a5042829aa, 0x21a508494842529aa, 0x255a448109042529aa,
  0x2919258909252529aa, 0x1951158909252529aa, 0x45a448109252529aa,
  0x4508559a5186529aa, 0x11192409692522282a, 0x14186409692522282a,
  0x1511409692522282a, 0x14126409181924082a, 0x9992409991924082a,
  0x19550409991924082a, 0x10550499991924082a, 0x22592544090484082a,
  0x19529664960184082a, 0xa526514992584082a, 0x255895a1512166482a,
  0x19508469811924094a, 0x10508469a51924094a, 0xa544481961264094a,
  0xa520559841264094a, 0x22508694240484094a, 0xa5a4424840484094a,
  0xa5a4424002584094a, 0xa520424842584094a, 0x195a4424842584094a,
  0xa5a4514842584094a, 0x2251a694240004094a, 0x211a694810904094a,
  0x29192589002526494a, 0x255a4589092526494a, 0x195a4649092526494a,
  0x2251a604240006494a, 0x211a694810006494a, 0x22592529002464994a,
  0x25592529242464994a, 0x22556649242464994a, 0xa5a4454092104994a]

def shapes6Strong : List ℕ := [
  0x285a598945640481024aa, 0x885a1129406010840256a, 0xa0529189406010840256a,
  0x285891a1406010840256a, 0xa9592184900060649256a, 0x6a5861999000a5649256a,
  0xa9526186400019849256a, 0x885a1129400016846250a, 0xa0529189400016846250a,
  0x285891a1400016846250a]

def shapes6 : List ℕ := [
  0x291a1486461246250aaaa, 0x28589491848646250aaaa, 0x189a5091842664250aaaa,
  0x555885189a4464250aaaa, 0xa589118926442650aaaa, 0xa9559186115066680a4aa,
  0x89129406066655250a4aa, 0xa9508154992484665a4aa, 0x285a598945640481024aa,
  0x44121918906061258202a, 0x21984918986461258202a, 0x225a5911486449858202a,
  0x9a5a5941426419840202a, 0x8421006010869640256a, 0x885a1186110869640256a,
  0xa0592184909069640256a, 0x8199981006010840256a, 0xa6520180406010840256a,
  0x885a1129406010840256a, 0xa0529189406010840256a, 0x285891a1406010840256a,
  0xa9520186409010840256a, 0xa9526180409010840256a, 0xa9586108421010840256a,
  0xa9508126481010840256a, 0x285999a1426410840256a, 0xa9592184900060649256a,
  0x6a5861999000a5649256a, 0xa9526186400019849256a, 0xa0529189400019849256a,
  0x80129416848661246250a, 0x40529118986461246250a, 0x555291189a1461246250a,
  0x28541126191848646250a, 0x55528526189448646250a, 0x89118920491816846250a,
  0x885a1129400016846250a, 0xa0529189400016846250a, 0x285891a1400016846250a,
  0xa0526186409016846250a, 0xa0529186400019846250a, 0xa0526189400019846250a,
  0x28589126400091846250a, 0x28526189400091846250a, 0x891189a1426400046250a,
  0x291189a1486400046250a, 0x5550a518991842664250a, 0xa5411189a5042664250a,
  0xa589126400091864250a, 0xa5141264a5091864250a, 0x555891264a5091864250a,
  0xa5891414a5091864250a, 0x261129894a4415064250a, 0x891189264a5000042650a,
  0xa5891114264a5042650a]

end ElevenGeom.Recovery
end

section
open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Seven
open ElevenGeom.Recovery
variable {C : Type} {m : ℕ}

def mark (a : K) : ℕ := (a+1).val
def slot (x j : ℕ) : ℕ := x / 3^j % 3
def px (x j : ℕ) : K := (slot x j : K) - 1
def index (u : Fin m → K) : ℕ :=
  (finFunctionFinEquiv (fun i => (⟨mark (u i), ZMod.val_lt _⟩ : Fin 3))).val

lemma small (u : Fin m → K) : index u < 3^m := Fin.isLt _
lemma cost (u : Fin m → K) : index u = ∑ i : Fin m, mark (u i) * 3^i.val := rfl

lemma slot_index (u : Fin m → K) (j : Fin m) : slot (index u) j.val = mark (u j) := by
  let f := fun i => (⟨mark (u i), ZMod.val_lt _⟩ : Fin 3)
  have h := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv f) j
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

lemma decode (u : Fin m → K) (j : Fin m) : px (index u) j.val = u j := by
  rw [px, slot_index]
  exact (show ∀ a : K, (mark a : K) - 1 = a by decide) _

lemma swap_key (u : Fin m → K) (p q : Fin m) (hpq : p < q)
    (h : mark (u p) < mark (u q)) : index (u ∘ Equiv.swap p q) < index u := by
  let G := fun i => mark (u i) * 3^i.val
  let H := fun i => mark (u (Equiv.swap p q i)) * 3^i.val
  have eq (i : Fin m) : H i + ((if p=i then G p else 0) + if q=i then G q else 0) =
      G i + ((if p=i then H p else 0) + if q=i then H q else 0) := by
    by_cases a : i=p
    · subst i; simp [hpq.ne', add_comm]
    by_cases b : i=q
    · subst i; simp [hpq.ne, add_comm]
    simp [G,H,Ne.symm a,Ne.symm b,Equiv.swap_apply_of_ne_of_ne a b]
  have v := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true] at v
  have smallcost : H p + H q < G p + G q := by
    simp only [G,H,Equiv.swap_apply_left,Equiv.swap_apply_right]
    have hh : (3:ℕ)^p.val < 3^q.val := Nat.pow_lt_pow_right (by decide) hpq
    nlinarith
  change ∑ i, H i < ∑ i, G i
  omega

abbrev Plane (m : ℕ) := Nine.B → Fin m → K
def label (z : C → Nine.B → K) (f : Fin m ≃ C) (r : Equiv.Perm Nine.B) :
    Plane m := fun i j => z (f j) (r i)
def objective (U : Plane m) : Lex (Nine.B → ℕ) := toLex fun i => index (U i)

structure Reduced (U : Plane m) : Prop where
  rows : Monotone (fun i => index (U i))
  cols : ∀ i p q, p < q → (∀ a, a < i → U a p = U a q) → mark (U i q) ≤ mark (U i p)

lemma minimal [Fintype C] (z : C → Nine.B → K) (hm : Fintype.card C = m) :
    ∃ (f : Fin m ≃ C) (r : Equiv.Perm Nine.B), Reduced (label z f r) := by
  let f₀ : Fin m ≃ C := Fintype.equivOfCardEq (by simp [hm])
  let F := fun a : (Fin m ≃ C) × Equiv.Perm Nine.B => objective (label z a.1 a.2)
  obtain ⟨⟨f,r⟩,_,h⟩ := exists_min_image univ F ⟨(f₀, Equiv.refl _),mem_univ _⟩
  refine ⟨f,r,?_,?_⟩
  · intro i k hik
    by_contra! hh
    have hlt : i < k := lt_of_le_of_ne hik (by rintro rfl; omega)
    apply not_lt_of_ge (h (f, (Equiv.swap i k).trans r) (mem_univ _))
    refine ⟨i,?_,?_⟩
    · intro a ha
      change index (label z f r ((Equiv.swap i k) a)) = index (label z f r a)
      rw [Equiv.swap_apply_of_ne_of_ne ha.ne (ha.trans hlt).ne]
    · change index (label z f r ((Equiv.swap i k) i)) < index (label z f r i)
      rwa [Equiv.swap_apply_left]
  · intro i p q hpq he
    by_contra! hh
    apply not_lt_of_ge (h ((Equiv.swap p q).trans f,r) (mem_univ _))
    refine ⟨i,?_,swap_key _ p q hpq hh⟩
    intro a ha
    change index (label z ((Equiv.swap p q).trans f) r a) = index (label z f r a)
    congr 1
    funext j
    change z (f (Equiv.swap p q j)) (r a) = z (f j) (r a)
    by_cases e : j=p
    · rw [e,Equiv.swap_apply_left]; exact (he a ha).symm
    by_cases d : j=q
    · rw [d,Equiv.swap_apply_right]; exact he a ha
    rw [Equiv.swap_apply_of_ne_of_ne e d]

def totalN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => totalN n f + f n

def allowed (m x : ℕ) : Bool := totalN m (slot x) % 3 == m % 3
def gapN (m x y : ℕ) : ℕ := totalN m fun i => if slot x i = slot y i then 0 else 1
def edge (m d x y : ℕ) : Bool :=
  decide (x < y) &&
  (totalN m (fun i => (slot x i + slot y i + 2) % 3) == m) &&
  decide (d ≤ gapN m x y)

def tight (ties : List ℕ) (x : ℕ) : List ℕ :=
  ties.filter fun j => slot x j == slot x (j+1)

def fits (ties : List ℕ) (x : ℕ) : Bool :=
  ties.all fun j => decide (slot x (j+1) ≤ slot x j)

def growing : List ℕ → List ℕ → Prop
  | _, [] => True
  | ties, x::xs => fits ties x = true ∧ growing (tight ties x) xs

def walk (m d : ℕ) (leaf : List ℕ → Bool) :
    ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, seen, _, _ => leaf seen
  | n+1, seen, ties, pool => pool.all fun x =>
    if fits ties x then
      let next := pool.filter (edge m d x)
      if n ≤ next.length then walk m d leaf n (x::seen) (tight ties x) next else true
    else true

lemma walk_sound {d : ℕ} (leaf : List ℕ → Bool) (seen ties pool xs : List ℕ)
    (h : walk m d leaf xs.length seen ties pool = true)
    (hs : xs ⊆ pool) (hp : xs.Pairwise (fun a b => edge m d a b = true))
    (hg : growing ties xs) : leaf (xs.reverse ++ seen) = true := by
  induction xs generalizing seen ties pool with
  | nil => simpa only [List.length_nil,walk,List.reverse_nil,List.nil_append] using h
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    have hf : xs ⊆ pool.filter (edge m d x) := by
      intro y hy
      exact List.mem_filter.mpr ⟨hs (List.mem_cons_of_mem _ hy),hp.1 y hy⟩
    have hr : xs.Pairwise (· < ·) := hp.2.imp (by
      intro a b hab
      simp only [edge, Bool.and_eq_true, decide_eq_true_eq] at hab
      exact hab.1.1)
    have hn := hr.nodup.length_le_of_subset hf
    rw [growing] at hg
    rw [List.length_cons, walk, List.all_eq_true] at h
    specialize h x (hs List.mem_cons_self)
    simp only [hg.1, if_true, if_pos hn] at h
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
      ih (x::seen) (tight ties x) (pool.filter (edge m d x)) h hf hp.2 hg.2

lemma totalN_eq (n : ℕ) (f : ℕ → ℕ) : totalN n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [totalN]
  | succ n ih => rw [totalN, ih, Fin.sum_univ_castSucc]; rfl

lemma chain {n : ℕ} (x : Fin n → ℕ) (ties : List ℕ)
    (h : ∀ (i : Fin n) (p : ℕ), p ∈ ties →
      (∀ a : Fin n, a < i → slot (x a) p = slot (x a) (p+1)) →
        slot (x i) (p+1) ≤ slot (x i) p) :
    growing ties (List.ofFn x) := by
  induction n generalizing ties with
  | zero => simp [growing]
  | succ n ih =>
    rw [List.ofFn_succ, growing]
    constructor
    · rw [fits,List.all_eq_true]
      exact fun p hp => decide_eq_true (h 0 p hp (fun a ha => False.elim (Fin.not_lt_zero a ha)))
    · apply ih
      intro i p hp he
      obtain ⟨hp,hd⟩ := List.mem_filter.mp hp
      apply h i.succ p hp
      intro a ha
      cases a using Fin.cases with
      | zero => exact eq_of_beq hd
      | succ b => exact he b (Fin.succ_lt_succ_iff.mp ha)

lemma ties (U : Plane m) (hu : Reduced U) :
    growing (List.range (m-1)) (List.ofFn fun i => index (U i)) := by
  apply chain
  intro i p hp he
  rw [List.mem_range] at hp
  let a : Fin m := ⟨p, by omega⟩
  let b : Fin m := ⟨p+1, by omega⟩
  have e : ∀ k, k < i → U k a = U k b := by
    intro k hk
    rw [← decode (U k) a, ← decode (U k) b, px, px, show a.val=p from rfl,
      show b.val=p+1 from rfl, he k hk]
  rw [slot_index (U i) b,slot_index (U i) a]
  exact hu.cols i a b (show p < p+1 by omega) e

lemma allowed_index (u : Fin m → K) (h : ∑ i, u i = 0) :
    allowed m (index u) = true := by
  rw [allowed, beq_iff_eq]
  apply (ZMod.natCast_eq_natCast_iff _ _ 3).mp
  have cast : ∀ a : K, (mark a : K) = a+1 := by decide
  simp only [totalN_eq, Nat.cast_sum, slot_index, cast, sum_add_distrib, h, zero_add,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

lemma pair_total (u v : Fin m → K) (h : ∑ i, digit (u i + v i) = 0) :
    totalN m (fun i => (slot (index u) i + slot (index v) i + 2) % 3) = m := by
  have cast (a b : K) :
      (((mark a + mark b + 2) % 3 : ℕ) : ℤ) = digit (a+b)+1 := by
    revert a b; decide
  apply Nat.cast_injective (R:=ℤ)
  simp only [totalN_eq, Nat.cast_sum, slot_index, cast, sum_add_distrib, h, zero_add,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

lemma gap_index (u v : Fin m → K) :
    gapN m (index u) (index v) = ∑ i, if u i ≠ v i then 1 else 0 := by
  unfold gapN
  rw [totalN_eq]
  apply sum_congr rfl
  intro i _
  rw [slot_index, slot_index]
  exact (show ∀ a b : K, (if mark a = mark b then 0 else 1 : ℕ) =
    if a ≠ b then 1 else 0 by decide) _ _

def book (m : ℕ) : List ℕ := (List.range (3^m)).filter (allowed m)
def codes (U : Plane m) := List.ofFn fun i => index (U i)

lemma in_book [Fintype C] {L : ℕ} {z : C → Nine.B → K} (h : SevenFrame L z)
    (f : Fin m ≃ C) (r : Equiv.Perm Nine.B) :
    codes (label z f r) ⊆ book m := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (small _),
    allowed_index _ ((Equiv.sum_comp f (fun j => z j (r i))).trans (h.rows _))⟩

lemma linked [Fintype C] {L d : ℕ} {z : C → Nine.B → K} (h : SevenFrame L z)
    (hd : d ≤ 2 ∨ d+L ≤ 2*m) (f : Fin m ≃ C) (r : Equiv.Perm Nine.B)
    (hr : Reduced (label z f r)) :
    (codes (label z f r)).Pairwise (fun x y => edge m d x y = true) := by
  apply List.pairwise_ofFn.mpr
  intro i k hik
  let U := label z f r
  have hk := r.injective.ne hik.ne
  have gapU : gapN m (index (U i)) (index (U k)) = gap z (r i) (r k) := by
    rw [gap_index, gap_sum]
    exact Equiv.sum_comp f (fun j => if z j (r i) ≠ z j (r k) then 1 else 0)
  have hh := h.dist _ _ hk
  have hs := Fintype.card_congr f
  rw [Fintype.card_fin] at hs
  rw [edge, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨⟨lt_of_le_of_ne (hr.rows hik.le) ?_,pair_total _ _ ?_⟩,?_⟩
  · intro e
    have g : gapN m (index (U i)) (index (U k)) = 0 := by
      rw [show index (U i) = index (U k) from e, gap_index]
      simp
    omega
  · exact (Equiv.sum_comp f (fun j => digit (z j (r i) + z j (r k)))).trans (h.pair _ _ hk)
  · change d ≤ gapN m (index (U i)) (index (U k))
    omega

def view (Z : List ℕ) (i j : ℕ) : K := px (Z.getD (6-i) 0) j

lemma read (U : Plane m) (i : Nine.B) (j : Fin m) :
    view (codes U).reverse i.val j.val = U i j := by
  have h : (codes U).length = 7 := List.length_ofFn
  have hi : i.val < 7 := i.isLt
  rw [view, List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [h]; omega),
    h, show 7-1-(6-i.val) = i.val by omega, List.getElem?_eq_getElem (by rw [h]; omega)]
  simp only [codes,List.getElem_ofFn,Option.getD_some,Fin.eta,decode]

def checksum (Z : List ℕ) (j : ℕ) :=
  (totalN 7 fun i => slot (Z.getD (6-i) 0) j) % 3 == 1

def columnOK (m : ℕ) (Z : List ℕ) := (List.range m).all (checksum Z)

lemma checksum_ok [Fintype C] {L : ℕ} {z : C → Nine.B → K} (h : SevenFrame L z)
    (f : Fin m ≃ C) (r : Equiv.Perm Nine.B) :
    columnOK m (codes (label z f r)).reverse = true := by
  let Z := (codes (label z f r)).reverse
  rw [columnOK, List.all_eq_true]
  intro j hj
  let t : Fin m := ⟨j, List.mem_range.mp hj⟩
  rw [checksum, beq_iff_eq]
  change (totalN 7 _ % 3) = 7 % 3
  apply (ZMod.natCast_eq_natCast_iff _ _ 3).mp
  rw [totalN_eq, Nat.cast_sum]
  have aux (i : Fin 7) :
      (slot (Z.getD (6-i.val) 0) j : K) = z (f t) (r i) + 1 := by
    apply sub_eq_iff_eq_add.mp
    exact read (label z f r) i t
  have hh := (Equiv.sum_comp r (z (f t))).trans (h.columns _)
  change (∑ i : Fin 7, (slot (Z.getD (6-i.val) 0) j : K)) = _
  simp only [aux, sum_add_distrib, hh, zero_add, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

def nonflat (m : ℕ) (Z : List ℕ) :=
  decide (∑ j : Fin m,
      (view Z 0 j.val - view Z 1 j.val) * (view Z 2 j.val - view Z 3 j.val) *
      (view Z 4 j.val - view Z 5 j.val) ≠ 0)
def bounded (m : ℕ) (Z : List ℕ) :=
  decide (∀ j : Fin m, ∀ c : K,
    (univ.filter (fun i : Fin 7 => view Z i.val j.val = c)).card ≤ 5)

set_option maxHeartbeats 650000 in
lemma valid_leaf [Fintype C] {L : ℕ} {z : C → Nine.B → K} (h : SevenFrame L z)
    (f : Fin m ≃ C) (r : Equiv.Perm Nine.B) :
    let Z := (codes (label z f r)).reverse
    nonflat m Z = true ∧ bounded m Z = true := by
  constructor
  · apply decide_eq_true
    have hnd := (show ([0,1,2,3,4,5] : List Nine.B).Nodup by decide).map r.injective
    have a := h.nonzero (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) hnd
    rw [← Equiv.sum_comp f] at a
    refine Eq.trans_ne ?_ a
    apply sum_congr rfl
    intro j _
    have e (n : ℕ) (hn : n < 7) :
        view (codes (label z f r)).reverse n j.val = z (f j) (r ⟨n, hn⟩) :=
      read (label z f r) ⟨n,hn⟩ j
    rw [e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide),
      e 4 (by decide),e 5 (by decide)]
    rfl
  · apply decide_eq_true
    intro j c
    refine le_trans (card_le_card_of_injOn r ?_ r.injective.injOn) (h.cap (f j) c)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (read (label z f r) i j).symm.trans (mem_filter.mp hi).2⟩

structure Tag where
  shape : ℕ
  order : ℕ
  image : ℕ

def select (w : ℕ) (i : Fin m) : Fin m :=
  ⟨(w >>> (3*i.val)) % 8 % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def bij (m w : ℕ) : Bool :=
  decide (∀ a b : Fin m, select w a = select w b → a = b)

lemma perm_of_bij {w : ℕ} (h : bij m w = true) :
    Function.Bijective (select w : Fin m → Fin m) := by
  apply Finite.injective_iff_bijective.mp
  exact fun i j => of_decide_eq_true h i j

def conform (m : ℕ) (ref : List ℕ) (t : Tag) (Z : List ℕ) : Bool :=
  ref.contains t.shape && bij 7 t.order && bij m t.image &&
    decide (∀ (i : Nine.B) (j : Fin m), view Z (select t.order i).val (select t.image j).val =
      Zhex m t.shape i j)

def inspect (m : ℕ) (ref : List ℕ) (lookup : List ℕ → Tag) (Z : List ℕ) : Bool :=
  if columnOK m Z && nonflat m Z && bounded m Z then conform m ref (lookup Z) Z else true

def Lists (m : ℕ) (ref : List ℕ) (z : C → Nine.B → K) : Prop :=
  ∃ n ∈ ref, ∃ (f : Fin m ≃ C) (r : Equiv.Perm Nine.B),
    ∀ i j, z (f j) (r i) = Zhex m n i j

lemma conform_sound {ref : List ℕ} {t : Tag} {z : C → Nine.B → K}
    (f : Fin m ≃ C) (r : Equiv.Perm Nine.B)
    (h : conform m ref t (codes (label z f r)).reverse = true) :
    Lists m ref z := by
  simp only [conform,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
  obtain ⟨⟨⟨he,hr⟩,hf⟩,h⟩ := h
  let p := Equiv.ofBijective _ (perm_of_bij hr)
  let q := Equiv.ofBijective _ (perm_of_bij hf)
  refine ⟨t.shape,he,q.trans f,p.trans r,?_⟩
  intro i j
  exact (read (label z f r) (p i) (q j)).symm.trans (h _ _)

def Scan (m d : ℕ) (ref : List ℕ) (lookup : List ℕ → Tag) : Bool :=
  walk m d (inspect m ref lookup) 7 [] (List.range (m-1)) (book m)

lemma scan_sound [Fintype C] {L d : ℕ} {z : C → Nine.B → K}
    {ref : List ℕ} {lookup : List ℕ → Tag}
    (h : SevenFrame L z) (hm : Fintype.card C = m) (hd : d ≤ 2 ∨ d+L ≤ 2*m)
    (hs : Scan m d ref lookup = true) :
    Lists m ref z := by
  obtain ⟨f,r,hr⟩ := minimal z hm
  have hw : walk m d (inspect m ref lookup) (codes (label z f r)).length []
      (List.range (m-1)) (book m) = true := by
    rw [codes,List.length_ofFn]
    exact hs
  have e := walk_sound (inspect m ref lookup) _ _ _ _ hw (in_book h f r) (linked h hd f r hr)
    (ties _ hr)
  have hv := valid_leaf h f r
  simp only [List.append_nil,inspect, checksum_ok h, hv.1, hv.2, Bool.and_self, if_true] at e
  exact conform_sound f r e

def key (xs : List ℕ) := xs.foldl (fun a x => a*1024+x) 0

def fetch (tabs : List (ℕ × Tag)) (xs : List ℕ) : Tag :=
  let u := key xs
  match tabs.find? (fun p => p.1 == u) with
  | some hit => hit.2
  | none => ⟨0,0,0⟩
end ElevenGeom.Seven
end
end
