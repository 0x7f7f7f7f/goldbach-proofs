import Mathlib

/-!
# Explicit, period-independent heights for A069359

A positive cycle has a finite family of valuation profiles at any set of
selected primes. Choosing one representative for each profile and retaining
a permutation of profiles makes the large-prime contributions cancel in a
short product. An integral approximation then bounds the next prime gap.

The map is Benoit Cloitre's https://oeis.org/A069359 (OEIS Foundation,
CC BY-SA 4.0). Antti Karttunen asked the two-step question there.
Compare Ufnarovski and Åhlander (JIS, 2003) on the ordinary derivative,
which agrees on squarefree inputs, and Bonfioli, erdos307 v1.78.7,
Proposition 4.10 on effective finiteness for pairs of reciprocal sums.
The bounds proved here treat arbitrary periods and allow repeated factors.
-/

open Function Finset

namespace CycleHeight

/-- The exact natural-number formula used in OEIS A069359. -/
def a (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n / p

/-- A finite positive cycle with its exact prime union. -/
structure Cycle (C P : Finset ℕ) : Prop where
  pos : ∀ x ∈ C, 0 < x
  closed : ∀ x ∈ C, a x ∈ C
  pred : ∀ y ∈ C, ∃ x ∈ C, a x = y
  reach : ∀ x ∈ C, ∀ y ∈ C, ∃ k : ℕ, a^[k] x = y
  cover : ∀ x ∈ C, x.primeFactors ⊆ P
  used : ∀ p ∈ P, ∃ x ∈ C, p ∈ x.primeFactors

/-- A self-map of a nonempty finite set acts as a permutation on a
nonempty subset. -/
theorem perm_subset {β : Type*} [DecidableEq β] {B : Finset β}
    (hB : B.Nonempty) (f : β → β) (hf : ∀ b ∈ B, f b ∈ B) :
    ∃ R : Finset β, R.Nonempty ∧ R ⊆ B ∧ R.image f = R := by
  classical
  let F := B.powerset.filter fun S => S.Nonempty ∧ S.image f ⊆ S
  have h : B.image f ⊆ B := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact hf y hy
  have hm : B ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hB, h⟩
  obtain ⟨R,hR,hmin⟩ := F.exists_min_image Finset.card ⟨B,hm⟩
  obtain ⟨hr,hn,hs⟩ := mem_filter.mp hR
  have hr' := mem_powerset.mp hr
  have ht : R.image f ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (hs.trans hr'), hn.image f, image_mono f hs⟩
  exact ⟨R, hn, hr', eq_of_subset_of_card_le hs (hmin _ ht)⟩

/-!
## A balanced sample through a prescribed point

For each available label choose a point
that reaches the prescribed point z in the fewest steps. Any nonempty closed
set of labels for the resulting transitions contains a representative at
distance zero, since every positive distance strictly decreases in one step.
-/

theorem marked_sample {β : Type*} [DecidableEq β] {C : Finset ℕ}
    (f : ℕ → ℕ) (closed : ∀ x ∈ C, f x ∈ C)
    (reach : ∀ x ∈ C, ∀ y ∈ C, ∃ k : ℕ, f^[k] x = y)
    (lab : ℕ → β) {z : ℕ} (hz : z ∈ C) :
    ∃ (R : Finset β) (pick : β → ℕ),
      R ⊆ C.image lab ∧ (∀ i ∈ R, pick i ∈ C) ∧
      (∃ i ∈ R, pick i = z) ∧
      ∀ w : β → ℕ, (∑ i ∈ R, w (lab (f (pick i)))) =
        ∑ i ∈ R, w (lab (pick i)) := by
  classical
  have rep : ∀ i : β, ∃ x d : ℕ, i ∈ C.image lab →
      x ∈ C ∧ lab x = i ∧ f^[d] x = z ∧
      ∀ y ∈ C, lab y = i → ∀ n : ℕ, f^[n] y = z → d ≤ n := by
    intro i
    by_cases hi : i ∈ C.image lab
    · have ex : ∃ n : ℕ, ∃ y ∈ C, lab y = i ∧ f^[n] y = z := by
        obtain ⟨y, hy, hiy⟩ := mem_image.mp hi
        obtain ⟨n, hn⟩ := reach y hy z hz
        exact ⟨n, y, hy, hiy, hn⟩
      obtain ⟨x, hx, hix, he⟩ := Nat.find_spec ex
      exact ⟨x, Nat.find ex, fun _ => ⟨hx, hix, he,
        fun y hy hiy _ hn => Nat.find_min' ex ⟨y, hy, hiy, hn⟩⟩⟩
    · exact ⟨z, 0, fun h => (hi h).elim⟩
  choose pick dist hp using rep
  let t (i : β) := lab (f (pick i))
  have ht : ∀ i ∈ C.image lab, t i ∈ C.image lab :=
    fun i hi => mem_image_of_mem _ (closed _ (hp i hi).1)
  obtain ⟨R, hn, hR, him⟩ :=
    perm_subset (show (C.image lab).Nonempty from ⟨_, mem_image_of_mem _ hz⟩) t ht
  refine ⟨R, pick, hR, fun i hi => (hp i (hR hi)).1, ?_, ?_⟩
  · obtain ⟨i, hi, least⟩ := R.exists_min_image dist hn
    refine ⟨i, hi, ?_⟩
    have reached := (hp i (hR hi)).2.2.1
    cases he : dist i with
    | zero =>
      rw [he] at reached
      exact reached
    | succ d =>
      have hti : t i ∈ R := him ▸ mem_image_of_mem t hi
      rw [he, iterate_succ_apply] at reached
      have step := (hp (t i) (hR hti)).2.2.2 _ (closed _ (hp i (hR hi)).1) rfl d reached
      have bad := (least _ hti).trans step
      omega
  · have inj : Set.InjOn t ↑R := card_image_iff.mp (congrArg Finset.card him)
    intro w
    calc
      _ = ∑ i ∈ R.image t, w i := (sum_image inj).symm
      _ = ∑ i ∈ R, w i := by rw [him]
      _ = _ := sum_congr rfl fun i hi => congrArg w (hp i (hR hi)).2.1.symm

/-- A telescoping inequality with all denominators cleared. -/
theorem product_error {ι : Type*} (S : Finset ι) (u v : ι → ℕ) (q B : ℕ)
    (hv : ∀ i ∈ S, v i ≤ B) (hu : ∀ i ∈ S, u i ≤ v i)
    (h : ∀ i ∈ S, q * v i ≤ q * u i + B) :
    q * (∏ i ∈ S, v i) ≤ q * (∏ i ∈ S, u i) + S.card * B ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hi' := mem_insert_self i S
    have hs : S ⊆ insert i S := subset_insert _ _
    have hprod : (∏ j ∈ S, v j) ≤ B ^ S.card :=
      prod_le_pow_card S v B (fun j hj => hv j (hs hj))
    have hrec := ih (fun j hj => hv j (hs hj)) (fun j hj => hu j (hs hj))
      (fun j hj => h j (hs hj))
    have huB := (hu i hi').trans (hv i hi')
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    calc
      _ = (q * v i) * (∏ j ∈ S, v j) := by ring
      _ ≤ (q * u i + B) * (∏ j ∈ S, v j) :=
        Nat.mul_le_mul_right _ (h i hi')
      _ = u i * (q * (∏ j ∈ S, v j)) + B * (∏ j ∈ S, v j) := by ring
      _ ≤ u i * (q * (∏ j ∈ S, u j) + S.card * B ^ S.card) + B * B ^ S.card :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hrec) (Nat.mul_le_mul_left _ hprod)
      _ = q * (u i * (∏ j ∈ S, u j)) + (S.card * u i + B) * B ^ S.card := by ring
      _ ≤ q * (u i * (∏ j ∈ S, u j)) + (S.card * B + B) * B ^ S.card := by
        gcongr
      _ = _ := by rw [pow_succ]; ring

/-- Strict product comparison allowing zeros on the smaller side. -/
theorem product_strict {ι : Type*} (S : Finset ι) (u v : ι → ℕ)
    (hv : ∀ i ∈ S, 0 < v i) (hu : ∀ i ∈ S, u i ≤ v i)
    (h : ∃ i ∈ S, u i < v i) :
    (∏ i ∈ S, u i) < ∏ i ∈ S, v i := by
  classical
  obtain ⟨i,hi,hi'⟩ := h
  rw [← prod_erase_mul S u hi, ← prod_erase_mul S v hi]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (prod_le_prod fun j hj =>
    hu j (mem_of_mem_erase hj))) (Nat.mul_lt_mul_of_pos_left hi'
      (prod_pos fun j hj => hv j (mem_of_mem_erase hj)))


variable {C P L : Finset ℕ} {x p M s : ℕ}

/-- A common denominator for every state in the cycle. -/
def denom (P : Finset ℕ) := ∏ p ∈ P, p

def scaled (P : Finset ℕ) (x : ℕ) := ∑ p ∈ x.primeFactors, denom P / p

def small (P L : Finset ℕ) (x : ℕ) :=
  ∑ p ∈ x.primeFactors.filter (· ∉ L), denom P / p

def tail (P L : Finset ℕ) (x : ℕ) :=
  ∑ p ∈ x.primeFactors.filter (· ∈ L), denom P / p

theorem Cycle.prime (h : Cycle C P) {p : ℕ} (hp : p ∈ P) : p.Prime := by
  obtain ⟨x,_,hx⟩ := h.used p hp
  exact Nat.prime_of_mem_primeFactors hx

theorem Cycle.dpos (h : Cycle C P) (hL : L ⊆ P) : 0 < denom L :=
  prod_pos fun _ hp => (h.prime (hL hp)).pos

theorem Cycle.mem_of_dvd (h : Cycle C P) (hL : L ⊆ P)
    (hp : p.Prime) (hd : p ∣ denom L) : p ∈ L := by
  have hm : p ∈ (denom L).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hd,(h.dpos hL).ne'⟩
  unfold denom at hm
  rwa [Nat.primeFactors_prod (fun _ hq => h.prime (hL hq))] at hm

theorem denom_div (hp : p ∈ P) (hp' : 0 < p) :
    denom P / p = denom (P.erase p) := by
  have he : denom (P.erase p) * p = denom P := prod_erase_mul P (fun t => t) hp
  rw [← he, Nat.mul_div_cancel _ hp']

theorem denom_dvd (hp : p ∈ P) : p ∣ denom P := dvd_prod_of_mem (fun t => t) hp

theorem Cycle.scaled_eq (h : Cycle C P) (hx : x ∈ C) :
    scaled P x * x = denom P * a x := by
  unfold scaled a
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro p hp
  have h1 := Nat.div_mul_cancel (denom_dvd (h.cover x hx hp))
  have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  calc
    _ = (denom P / p) * (p * (x / p)) := congrArg _ h2.symm
    _ = _ := by rw [← mul_assoc, h1]

theorem Cycle.spos (h : Cycle C P) (hx : x ∈ C) : 0 < scaled P x := by
  have h1 := h.dpos (Subset.refl P)
  have h2 := h.pos _ (h.closed x hx)
  have h3 : 0 < scaled P x * x := by rw [h.scaled_eq hx]; exact Nat.mul_pos h1 h2
  exact Nat.pos_of_mul_pos_right h3

theorem Cycle.sle (h : Cycle C P) (hx : x ∈ C) (hs : P.card ≤ s) :
    scaled P x ≤ s * denom P := by
  calc
    _ ≤ ∑ _p ∈ x.primeFactors, denom P :=
      sum_le_sum fun _ _ => Nat.div_le_self _ _
    _ = x.primeFactors.card * denom P := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (h.cover x hx)).trans hs)

theorem Cycle.not_dvd_scaled (h : Cycle C P) (hx : x ∈ C) (hp : p ∈ x.primeFactors) :
    ¬ p ∣ scaled P x := by
  have hp' := h.cover x hx hp
  have hs : p ∣ ∑ q ∈ x.primeFactors.erase p, denom P / q := by
    apply dvd_sum
    intro q hq
    obtain ⟨hne,hq'⟩ := mem_erase.mp hq
    rw [denom_div (h.cover x hx hq') (Nat.pos_of_mem_primeFactors hq')]
    exact denom_dvd (mem_erase.mpr ⟨Ne.symm hne, hp'⟩)
  unfold scaled
  rw [← sum_erase_add _ _ hp, ← Nat.dvd_add_iff_right hs,
      denom_div hp' (h.prime hp').pos]
  intro hd
  exact notMem_erase p P (h.mem_of_dvd (erase_subset _ _) (h.prime hp') hd)

theorem Cycle.balance (h : Cycle C P) (hx : x ∈ C) (p : ℕ) :
    (scaled P x).factorization p + x.factorization p =
      (denom P).factorization p + (a x).factorization p := by
  have he := congrArg (fun n : ℕ => n.factorization p) (h.scaled_eq hx)
  simpa only [Nat.factorization_mul (h.spos hx).ne' (h.pos _ hx).ne',
    Nat.factorization_mul (h.dpos (Subset.refl P)).ne' (h.pos _ (h.closed _ hx)).ne',
    Finsupp.add_apply] using he

theorem Cycle.drop (h : Cycle C P) (hx : x ∈ C) (hp : p ∈ x.primeFactors) :
    (a x).factorization p < x.factorization p := by
  have hp' := h.cover x hx hp
  have hd := ((h.prime hp').dvd_iff_one_le_factorization
    (h.dpos (Subset.refl P)).ne').mp (denom_dvd hp')
  have he := h.balance hx p
  rw [Nat.factorization_eq_zero_of_not_dvd (h.not_dvd_scaled hx hp)] at he
  omega

/-- The exponent peak occurs immediately after an absence of the prime. -/
theorem Cycle.peak (h : Cycle C P) (hx : x ∈ C) (hp : p ∈ P)
    (hs : P.card ≤ s) : p ^ x.factorization p ≤ s * denom P := by
  obtain ⟨y,hy,hmax⟩ := C.exists_max_image (fun n => n.factorization p) ⟨x,hx⟩
  obtain ⟨z,hz,rfl⟩ := h.pred y hy
  have hnd : ¬ p ∣ z := by
    intro hd
    exact (h.drop hz (Nat.mem_primeFactors.mpr
      ⟨h.prime hp, hd, (h.pos _ hz).ne'⟩)).not_ge (hmax z hz)
  have he := h.balance hz p
  rw [Nat.factorization_eq_zero_of_not_dvd hnd] at he
  have hle : x.factorization p ≤ (scaled P z).factorization p := by
    have hxy := hmax x hx
    change x.factorization p ≤ (a z).factorization p at hxy
    omega
  exact (Nat.le_of_dvd (h.spos hz) (((h.prime hp).pow_dvd_iff_le_factorization
    (h.spos hz).ne').mpr hle)).trans (h.sle hz hs)

theorem denom_le (hs : P.card ≤ s) (hM : 0 < M)
    (hmax : ∀ p ∈ P, p ≤ M) : denom P ≤ M ^ s :=
  (prod_le_pow_card P (fun t => t) M hmax).trans (Nat.pow_le_pow_right hM hs)

theorem self_le_pow {n b : ℕ} (hb : 2 ≤ b) : n ≤ b ^ n :=
  (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left hb n)

theorem scaled_split (P L : Finset ℕ) (x : ℕ) :
    scaled P x = tail P L x + small P L x :=
  (sum_filter_add_sum_filter_not x.primeFactors (· ∈ L) (fun p => denom P / p)).symm

theorem Cycle.small_dvd (h : Cycle C P) (hL : L ⊆ P) (hx : x ∈ C) :
    denom L ∣ small P L x := by
  apply dvd_sum
  intro p hp
  obtain ⟨hp',hn⟩ := mem_filter.mp hp
  rw [denom_div (h.cover x hx hp') (Nat.pos_of_mem_primeFactors hp')]
  apply prod_dvd_prod_of_subset
  intro q hq
  exact mem_erase.mpr ⟨fun he => hn (he ▸ hq), hL hq⟩

theorem Cycle.tail_pos (h : Cycle C P) (hx : x ∈ C)
    (hp : p ∈ x.primeFactors) (hpL : p ∈ L) : 0 < tail P L x := by
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨p, mem_filter.mpr ⟨hp,hpL⟩, ?_⟩
  rw [denom_div (h.cover x hx hp) (Nat.pos_of_mem_primeFactors hp)]
  exact h.dpos (erase_subset _ _)

theorem Cycle.error (h : Cycle C P) (hx : x ∈ C) (hs : P.card ≤ s)
    {q : ℕ} (hq : ∀ p ∈ L, q ≤ p) :
    q * scaled P x ≤ q * small P L x + s * denom P := by
  have ht : q * tail P L x ≤ s * denom P := by
    let R := x.primeFactors.filter (· ∈ L)
    have hc : R.card ≤ s :=
      (card_le_card (filter_subset _ _)).trans ((card_le_card (h.cover _ hx)).trans hs)
    unfold tail
    rw [mul_sum]
    calc
      _ ≤ ∑ _p ∈ R, denom P := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp',hpL⟩ := mem_filter.mp hp
        exact (Nat.mul_le_mul_right _ (hq p hpL)).trans
          (Nat.mul_div_cancel' (denom_dvd (h.cover _ hx hp'))).le
      _ = R.card * denom P := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  rw [scaled_split P L, mul_add]
  omega


/-- Valuations of the selected primes, with no information about the others. -/
def profile (L : Finset ℕ) (x : ℕ) : L → ℕ := fun p => x.factorization p.val

theorem Cycle.profile_active (h : Cycle C P) (hL : L ⊆ P) (hn : L.Nonempty) :
    ∃ x ∈ C, profile L x ≠ 0 := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨x,hx,hpx⟩ := h.used _ (hL hp)
  refine ⟨x,hx,fun he => ?_⟩
  have h1 := ((h.prime (hL hp)).dvd_iff_one_le_factorization (h.pos x hx).ne').mp
    (Nat.dvd_of_mem_primeFactors hpx)
  have h0 : x.factorization p = 0 := congrFun he ⟨p,hp⟩
  omega

theorem Cycle.profile_strict (h : Cycle C P) (hx : x ∈ C) (hL : L ⊆ P)
    (he : profile L x ≠ 0) : small P L x < scaled P x := by
  have hn : ∃ p : L, x.factorization p.val ≠ 0 := by
    by_contra! he'
    exact he (funext he')
  obtain ⟨p,hp⟩ := hn
  have hm : p.val ∈ x.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h.prime (hL p.property), Nat.dvd_of_factorization_pos hp,
      (h.pos _ hx).ne'⟩
  have hpos := h.tail_pos hx hm p.property
  rw [scaled_split P L]
  omega

/-- The selected profile permutation clears the entire large denominator
from a product of scaled sums. -/
theorem Cycle.cancel_large {ι : Type*} (h : Cycle C P) (hL : L ⊆ P)
    (R : Finset ι) (pick : ι → ℕ) (hpick : ∀ i ∈ R, pick i ∈ C)
    (hbal : ∀ w : (L → ℕ) → ℕ,
      (∑ i ∈ R, w (profile L (a (pick i)))) = ∑ i ∈ R, w (profile L (pick i))) :
    denom L ^ R.card ∣ ∏ i ∈ R, scaled P (pick i) := by
  have hd := h.dpos hL
  have hp : ∀ i ∈ R, 0 < scaled P (pick i) := fun i hi => h.spos (hpick i hi)
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hd.ne') (prod_pos hp).ne').mp
  intro p hprime
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_prod_apply (fun i hi => (hp i hi).ne')]
  by_cases hm : p ∈ L
  · have hb : (∑ i ∈ R, (a (pick i)).factorization p) =
        ∑ i ∈ R, (pick i).factorization p := hbal (fun v => v ⟨p,hm⟩)
    have ht : (∑ i ∈ R, ((scaled P (pick i)).factorization p +
          (pick i).factorization p)) =
        ∑ i ∈ R, ((denom P).factorization p + (a (pick i)).factorization p) :=
      sum_congr rfl fun i hi => h.balance (hpick i hi) p
    rw [sum_add_distrib, sum_add_distrib, hb, sum_const, smul_eq_mul] at ht
    have he := Nat.add_right_cancel ht
    rw [he]
    have hdvd : denom L ∣ denom P :=
      prod_dvd_prod_of_subset L P (fun t => t) hL
    exact Nat.mul_le_mul_left _ (((Nat.factorization_le_iff_dvd hd.ne'
      (h.dpos (Subset.refl P)).ne').mpr hdvd) p)
  · have hnd : ¬ p ∣ denom L := fun hdvd => hm (h.mem_of_dvd hL hprime hdvd)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, mul_zero]
    exact Nat.zero_le _

/-- Integer product gap after truncation. -/
theorem divisible_gap {m n D : ℕ} (hm : D ∣ m) (hn : D ∣ n) (hlt : m < n) :
    m + D ≤ n := by
  obtain ⟨a,rfl⟩ := hm
  obtain ⟨b,rfl⟩ := hn
  have hab := Nat.lt_of_mul_lt_mul_left hlt
  simpa [Nat.mul_succ] using Nat.mul_le_mul_left D (show a + 1 ≤ b from hab)

theorem Cycle.short_gap {ι : Type*} (h : Cycle C P)
    (hL : L ⊆ P) (hs : P.card ≤ s) {q : ℕ} (hq : ∀ p ∈ L, q ≤ p)
    (R : Finset ι) (pick : ι → ℕ) (hpick : ∀ i ∈ R, pick i ∈ C)
    (hact : ∃ i ∈ R, profile L (pick i) ≠ 0)
    (hbal : ∀ w : (L → ℕ) → ℕ,
      (∑ i ∈ R, w (profile L (a (pick i)))) = ∑ i ∈ R, w (profile L (pick i))) :
    q ≤ R.card * (s * denom (P \ L)) ^ R.card := by
  let u := fun i => small P L (pick i)
  let v := fun i => scaled P (pick i)
  have hu : ∀ i ∈ R, u i ≤ v i := by
    intro i _
    change small _ _ _ ≤ scaled _ _
    rw [scaled_split P L]
    omega
  have hlt : ∃ i ∈ R, u i < v i := by
    obtain ⟨i,hi,ha⟩ := hact
    exact ⟨i,hi,h.profile_strict (hpick i hi) hL ha⟩
  have hv : ∀ i ∈ R, 0 < v i := fun i hi => h.spos (hpick i hi)
  have hdu : denom L ^ R.card ∣ ∏ i ∈ R, u i := by
    rw [← prod_const]
    exact prod_dvd_prod_of_dvd _ _ (fun i hi => h.small_dvd hL (hpick i hi))
  have hdv : denom L ^ R.card ∣ ∏ i ∈ R, v i :=
    h.cancel_large hL R pick hpick hbal
  have hgap := divisible_gap hdu hdv (product_strict R u v hv hu hlt)
  have he := product_error R u v q (s * denom P)
    (fun i hi => h.sle (hpick i hi) hs) hu (fun i hi => h.error (hpick i hi) hs hq)
  have hg := (Nat.mul_le_mul_left q hgap).trans he
  rw [mul_add] at hg
  have hg' := Nat.le_of_add_le_add_left hg
  have hde : denom (P \ L) * denom L = denom P := prod_sdiff hL
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (h.dpos hL) R.card)
  rw [mul_assoc, ← mul_pow, mul_assoc s, hde]
  exact hg'

/-! ## Interface with ordinary iteration -/

def states (n k : ℕ) := (range k).image fun i => a^[i] n

def primeUnion (n k : ℕ) :=
  (range k).biUnion fun i => (a^[i] n).primeFactors

variable {n k : ℕ}

theorem mem_states (hk : 0 < k) (hr : a^[k] n = n) (i : ℕ) :
    a^[i] n ∈ states n k := by
  have hper : IsPeriodicPt a k n := hr
  exact mem_image.mpr ⟨i % k, mem_range.mpr (Nat.mod_lt i hk), hper.iterate_mod_apply i⟩

theorem iterate_zero (i : ℕ) : a^[i] 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', ih]; simp [a]

theorem orbit_cycle (hn : 0 < n) (hk : 0 < k) (hr : a^[k] n = n) :
    Cycle (states n k) (primeUnion n k) := by
  have hback : ∀ i < k, a^[k-i] (a^[i] n) = n := by
    intro i hi
    rw [← iterate_add_apply, Nat.sub_add_cancel hi.le, hr]
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_contra! hz
    have hb := hback i (mem_range.mp hi)
    rw [Nat.eq_zero_of_le_zero hz, iterate_zero] at hb
    exact hn.ne hb
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [← iterate_succ_apply' a]
    exact mem_states hk hr _
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    refine ⟨_, mem_states hk hr (i+k-1), ?_⟩
    rw [← iterate_succ_apply' a, show (i+k-1).succ = i+k by omega, iterate_add_apply, hr]
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact ⟨j+(k-i), by rw [iterate_add_apply, hback i (mem_range.mp hi)]⟩
  · intro x hx p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨i,hi,hp⟩
  · intro p hp
    obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hp
    exact ⟨_,mem_image_of_mem (fun i => a^[i] n) hi,hpi⟩

/-- Number of valuation patterns after restricting to L. -/
def width (C L : Finset ℕ) := (C.image (profile L)).card

/-- A coarse ceiling for the cost of adjoining one more valuation. -/
def base (s : ℕ) := 2*s+2

theorem base_two (s : ℕ) : 2 ≤ base s := by unfold base; omega

theorem width_insert {d : ℕ} (hd : ∀ x ∈ C, x.factorization p < d) :
    width C (insert p L) ≤ width C L * d := by
  let join (b : (L → ℕ) × ℕ) : ↥(insert p L : Finset ℕ) → ℕ :=
    fun i => if hi : i.val ∈ L then b.1 ⟨i.val, hi⟩ else b.2
  have sub : C.image (profile (insert p L)) ⊆
      ((C.image (profile L)) ×ˢ range d).image join := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    refine mem_image.mpr ⟨(profile L x,x.factorization p),
      mem_product.mpr ⟨mem_image_of_mem _ hx, mem_range.mpr (hd x hx)⟩, ?_⟩
    funext i
    dsimp only [join]
    split
    · rfl
    · rename_i hi
      exact congrArg (fun t => x.factorization t)
        ((mem_insert.mp i.property).resolve_right hi).symm
  unfold width
  exact (card_le_card sub).trans (card_image_le.trans (by rw [card_product,card_range]))

/-- Partial cancellation for a product containing any specified factor. -/
theorem Cycle.marked_peak_bound {ι : Type*} (h : Cycle C P)
    (hp : p ∈ P) (hL : L ⊆ P) (hn : p ∉ L)
    (hs : P.card ≤ s) (hu : ∀ t ∈ P \ L, t ≤ p)
    (R : Finset ι) (pick : ι → ℕ) (hw : ∀ i ∈ R, pick i ∈ C)
    (he : ∃ i ∈ R, pick i = x)
    (hb : ∀ w : (L → ℕ) → ℕ,
      (∑ i ∈ R, w (profile L (a (pick i)))) = ∑ i ∈ R, w (profile L (pick i))) :
    (scaled P x).factorization p ≤ (s+s)*R.card := by
  have pr := h.prime hp
  obtain ⟨i,hi,rfl⟩ := he
  have nd : ¬ p ∣ denom L := fun d => hn (h.mem_of_dvd hL pr d)
  have co := (pr.coprime_iff_not_dvd.mpr nd).pow
    ((scaled P (pick i)).factorization p) R.card
  have top : p^((scaled P (pick i)).factorization p) ∣ ∏ j ∈ R, scaled P (pick j) :=
    (Nat.ordProj_dvd _ _).trans (dvd_prod_of_mem _ hi)
  have div := co.mul_dvd_of_dvd_of_dvd top (h.cancel_large hL R pick hw hb)
  have prod := (Nat.le_of_dvd
    (prod_pos (fun j hj => h.spos (hw j hj))) div).trans
    (prod_le_pow_card R (fun j => scaled P (pick j)) (s * denom P)
      (fun j hj => h.sle (hw j hj) hs))
  have mul : denom (P \ L) * denom L = denom P := prod_sdiff hL
  rw [← mul, ← mul_assoc, mul_pow] at prod
  have bound := Nat.le_of_mul_le_mul_right prod (pow_pos (h.dpos hL) _)
  have small : s * denom (P \ L) ≤ p ^ (s+s) := by
    rw [pow_add]
    exact Nat.mul_le_mul (self_le_pow pr.two_le)
      (denom_le ((card_le_card sdiff_subset).trans hs) pr.pos hu)
  apply (Nat.pow_le_pow_iff_right pr.one_lt).mp
  rw [pow_mul]
  exact bound.trans (Nat.pow_le_pow_left small _)

/-- The maximum cost of one more prime depends only on the patterns
of the larger primes, even when the orbit is arbitrarily long. -/
theorem Cycle.cost (h : Cycle C P) (hp : p ∈ P) (hL : L ⊆ P) (hn : p ∉ L)
    (hs : P.card ≤ s) (hu : ∀ t ∈ P \ L, t ≤ p) (hx : x ∈ C) :
    x.factorization p < base s * width C L := by
  classical
  obtain ⟨y,hy,hmax⟩ := C.exists_max_image (fun n => n.factorization p) ⟨x,hx⟩
  obtain ⟨z,hz,rfl⟩ := h.pred y hy
  have hnd : ¬ p ∣ z := by
    intro hd
    exact (h.drop hz (Nat.mem_primeFactors.mpr
      ⟨h.prime hp, hd, (h.pos _ hz).ne'⟩)).not_ge (hmax z hz)
  obtain ⟨R,pick,hR,hw,he,hb⟩ := marked_sample a h.closed h.reach (profile L) hz
  have peak := h.marked_peak_bound hp hL hn hs hu R pick hw he hb
  have hi := h.balance hz p
  rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hi
  have hill : x.factorization p ≤ (scaled P z).factorization p := by
    have hx' : x.factorization p ≤ (a z).factorization p := hmax x hx
    omega
  have hpos : 0 < width C L :=
    card_pos.mpr ⟨_, mem_image_of_mem (profile L) hz⟩
  exact (hill.trans (peak.trans (Nat.mul_le_mul_left _ (card_le_card hR)))).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by unfold base; omega) hpos)

theorem Cycle.width_step (h : Cycle C P) (hp : p ∈ P) (hL : L ⊆ P) (hn : p ∉ L)
    (hs : P.card ≤ s) (hu : ∀ t ∈ P \ L, t ≤ p) :
    width C (insert p L) ≤ base s * (width C L)^2 := by
  apply (width_insert (L := L) (fun _ hx => h.cost hp hL hn hs hu hx)).trans
  exact le_of_eq (by ring)

/-- Comparison with an upper ray, including the cost of the omitted prime.
The power on the right is at most the base times the number of patterns. -/
theorem Cycle.denom_step (h : Cycle C P) (hs : P.card ≤ s)
    (hL : L ⊆ P) (hp : p ∈ L) (hmin : ∀ t ∈ L, p ≤ t) :
    base s * denom (P \ L.erase p) ≤
      (base s * denom (P \ L)) ^ (base s * width C L) := by
  classical
  obtain ⟨z,hz,hz'⟩ := h.profile_active hL ⟨p,hp⟩
  obtain ⟨R,pick,hR,hw,he,hb⟩ := marked_sample a h.closed h.reach
    (profile L) hz
  have hm : 0 < R.card := card_pos.mpr (by obtain ⟨i,hi,_⟩ := he; exact ⟨i,hi⟩)
  have hs' : 0 < s := (card_pos.mpr (show P.Nonempty from ⟨p,hL hp⟩)).trans_le hs
  let X := base s * denom (P \ L)
  have hX : 2 ≤ X := (base_two s).trans (Nat.le_mul_of_pos_right _ (h.dpos sdiff_subset))
  have hb' : s * denom (P \ L) ≤ X := Nat.mul_le_mul_right _ (by unfold base; omega)
  have act : ∃ i ∈ R, profile L (pick i) ≠ 0 := by
    obtain ⟨i,hi,hzv⟩ := he
    exact ⟨i,hi,by rwa [hzv]⟩
  have hg := h.short_gap hL hs hmin R pick hw act hb
  have gap : p ≤ X ^ (R.card + R.card) := by
    rw [pow_add]
    exact hg.trans (Nat.mul_le_mul (self_le_pow hX) (Nat.pow_le_pow_left hb' _))
  have size : R.card + R.card + 1 ≤ base s * width C L := by
    have le : R.card ≤ width C L := card_le_card hR
    exact (show R.card + R.card + 1 ≤ 3 * width C L by omega).trans
      (Nat.mul_le_mul_right _ (by unfold base; omega))
  have heq : P \ L.erase p = insert p (P \ L) := by
    have : p ∈ P := hL hp
    ext y
    simp only [mem_sdiff,mem_erase,mem_insert]
    grind
  have np : p ∉ P \ L := fun h => (mem_sdiff.mp h).2 hp
  have d : denom (P \ L.erase p) = p * denom (P \ L) := by
    simp only [heq,denom,prod_insert np]
  rw [d,mul_left_comm]
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < X) size)
  rw [pow_succ]
  exact Nat.mul_le_mul_right X gap

/-- Simultaneous control without an input bound on any prime or the period.
At each step the pattern bound squares and the denominator budget composes. -/
theorem Cycle.pack (h : Cycle C P) (hs : P.card ≤ s) (hL : L ⊆ P)
    (up : ∀ p ∈ L, ∀ t ∈ P, p < t → t ∈ L) :
    base s * width C L ≤ base s ^ (2^L.card) ∧
    (base s * denom P) ^ (base s ^ 2) ≤
      (base s * denom (P \ L)) ^ ((base s ^ (2^L.card)) ^ 2) := by
  classical
  have bp := base_two s
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with he | hn
    · subst L
      have hw : width C ∅ ≤ 1 := by
        apply card_le_one.mpr
        intro v _ w _
        exact funext fun t => (notMem_empty _ t.property).elim
      simp only [card_empty,pow_zero,pow_one,sdiff_empty]
      refine ⟨(Nat.mul_le_mul_left _ hw).trans (by simp), ?_⟩
      exact le_rfl
    let p := L.min' hn
    have hp : p ∈ L := min'_mem _ hn
    have hp' : p ∈ P := hL hp
    have hmin : ∀ t ∈ L, p ≤ t := fun t ht => min'_le _ _ ht
    have hl : L.erase p ⊆ P := (erase_subset _ _).trans hL
    have high : ∀ q ∈ L.erase p, ∀ t ∈ P, q < t → t ∈ L.erase p := by
      intro q hq t ht e
      have hm := (mem_erase.mp hq).2
      exact mem_erase.mpr ⟨((hmin q hm).trans_lt e).ne', up q hm t ht e⟩
    have sm : ∀ t ∈ P \ L.erase p, t ≤ p := by
      intro t ht
      obtain ⟨htP,htt⟩ := mem_sdiff.mp ht
      exact le_of_not_gt (fun e => htt (mem_erase.mpr ⟨e.ne',up p hp t htP e⟩))
    obtain ⟨w,d⟩ := ih (L.erase p) (erase_ssubset hp) hl high
    have cost := h.width_step hp' hl (notMem_erase _ _) hs sm
    rw [insert_erase hp] at cost
    have sqr : base s ^ (2^L.card) = (base s ^ (2^(L.erase p).card))^2 := by
      rw [← pow_mul,← pow_succ, card_erase_of_mem hp, Nat.sub_add_cancel (card_pos.mpr hn)]
    have w' : base s * width C L ≤ base s ^ (2^L.card) := by
      rw [sqr]
      exact (Nat.mul_le_mul_left _ cost).trans (by
        rw [show base s * (base s * width C (L.erase p) ^ 2) =
              (base s * width C (L.erase p)) ^ 2 by ring]
        exact Nat.pow_le_pow_left w 2)
    refine ⟨w', d.trans ?_⟩
    have pos := Nat.mul_pos (by omega : 0 < base s) (h.dpos (show P \ L ⊆ P from sdiff_subset))
    have j := (h.denom_step hs hL hp hmin).trans (Nat.pow_le_pow_right pos w')
    apply (Nat.pow_le_pow_left j _).trans
    rw [← pow_mul,← sqr,sq (base s ^ (2^L.card))]

/-- When the entire support is retained, the label distinguishes states. -/
theorem Cycle.width_eq (h : Cycle C P) : width C P = C.card := by
  unfold width
  apply card_image_iff.mpr
  intro x hx y hy eq
  have val (t : ℕ) : x.factorization t = y.factorization t := by
    by_cases ht : t ∈ P
    · exact congrFun eq ⟨t,ht⟩
    · have h0 (v) (hv : v ∈ C) : v.factorization t = 0 := by
        by_contra hne
        exact ht (h.cover v hv (by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hne))
      rw [h0 x hx,h0 y hy]
  exact Nat.eq_of_factorization_eq (h.pos _ hx).ne' (h.pos _ hy).ne' val

/-- The least period and height can be bounded before exhibiting any prime
in the cycle, even with repeated prime powers and an arbitrary return time. -/
theorem Cycle.uniform (h : Cycle C P) (hs : P.card ≤ s) :
    C.card ≤ base s ^ (2^s) ∧ ∀ x ∈ C, x ≤ base s ^ (base s ^ (2^(s+1))) := by
  have bp := base_two s
  have bp0 : 0 < base s := by omega
  obtain ⟨w,d⟩ := h.pack hs (Subset.refl P) (fun _ _ _ ht _ => ht)
  have pw := Nat.pow_le_pow_right bp0 (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
  rw [h.width_eq] at w
  refine ⟨(Nat.le_mul_of_pos_left _ bp0).trans (w.trans pw), ?_⟩
  intro x hx
  have hxs : x.primeFactors.card ≤ s := (card_le_card (h.cover _ hx)).trans hs
  have ge : s ≤ base s := by unfold base; omega
  have pos := Nat.mul_pos bp0 (h.dpos (Subset.refl P))
  have hd : (base s * denom P) ^ (base s ^ 2) ≤
      base s ^ (base s ^ (2^(s+1))) := by
    rw [show P \ P = ∅ by ext; simp, show denom ∅ = 1 by simp [denom], mul_one] at d
    rw [pow_succ 2 s, pow_mul (base s)]
    exact d.trans (Nat.pow_le_pow_right bp0 (Nat.pow_le_pow_left pw 2))
  apply le_trans _ hd
  calc
    x = ∏ i : x.primeFactors, i.val ^ x.factorization i.val :=
      Nat.prod_primeFactors_coe_pow_factorization (h.pos _ hx).ne'
    _ ≤ (base s * denom P) ^ (univ : Finset x.primeFactors).card :=
      prod_le_pow_card _ _ (base s * denom P) (fun i _ =>
        (h.peak hx (h.cover x hx i.property) hs).trans (Nat.mul_le_mul_right _ ge))
    _ = (base s * denom P) ^ x.primeFactors.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right pos (hxs.trans (ge.trans (by nlinarith)))

/-- Uniform bounds for all positive periodic points of the distinct-prime sum. -/
theorem periodic_box (hn : 0 < n) (hk : 0 < k) (hr : a^[k] n = n)
    (hs : (primeUnion n k).card ≤ s) :
    (0 < minimalPeriod a n ∧ minimalPeriod a n ≤ base s ^ (2^s)) ∧
    ∀ i : ℕ, a^[i] n ≤ base s ^ (base s ^ (2^(s+1))) := by
  have hper : IsPeriodicPt a k n := hr
  obtain ⟨hc,h⟩ := (orbit_cycle hn hk hr).uniform hs
  refine ⟨⟨hper.minimalPeriod_pos hk, le_trans ?_ hc⟩,fun i => h _ (mem_states hk hr i)⟩
  let f := fun i : ℕ => a^[i] n
  have hinj : Set.InjOn f ↑(range (minimalPeriod a n)) := by
    intro i hi j hj he
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := a) (x := n) (mem_range.mp hi) (mem_range.mp hj)).mp he
  have hsub : (range (minimalPeriod a n)).image f ⊆ states n k := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_states hk hr i
  simpa only [card_image_iff.mpr hinj,card_range] using card_le_card hsub

end CycleHeight

theorem Conjectures.Oeis.A069359PeriodicHeight : (by
  classical
  let a (x : ℕ) : ℕ := ∑ p ∈ x.primeFactors, x / p
  exact ∀ n k s : ℕ, 0 < n → 0 < k → a^[k] n = n →
    ((Finset.range k).biUnion fun i => (a^[i] n).primeFactors).card ≤ s →
    let b := 2*s + 2
    (0 < Function.minimalPeriod a n ∧ Function.minimalPeriod a n ≤ b ^ (2 ^ s)) ∧
    ∀ i : ℕ, a^[i] n ≤ b ^ (b ^ (2 ^ (s+1)))) := by
  exact fun n k s hn hk hr hs =>
    CycleHeight.periodic_box (n := n) (k := k) (s := s) hn hk hr hs
