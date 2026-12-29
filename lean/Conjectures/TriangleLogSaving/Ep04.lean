import Mathlib

noncomputable section
namespace DualGrid
open Finset

def grid (n U V : ℕ) := (range n).filter fun x => U ∣ x ∧ x ≡ n [MOD V]

private def box (n M r : ℕ) := (range n).filter fun x => x ≡ r [MOD M]

private lemma refine_box {M p : ℕ} (hc : M.Coprime p) (n r a : ℕ) :
    (box n M r).filter (fun x => x ≡ a [MOD p]) =
      box n (M*p) (Nat.chineseRemainder hc r a).val := by
  ext x
  simp only [box, mem_filter, and_assoc]
  refine and_congr_right fun _ => ⟨fun h => Nat.chineseRemainder_modEq_unique hc h.1 h.2, ?_⟩
  intro h
  exact ⟨(h.of_dvd (dvd_mul_right M p)).trans (Nat.chineseRemainder hc r a).prop.1,
    (h.of_dvd (dvd_mul_left p M)).trans (Nat.chineseRemainder hc r a).prop.2⟩

/-- Each full period contributes one point, with at most one further point. -/
private lemma count {M : ℕ} (hm : 0 < M) (n r : ℕ) :
    |((box n M r).card : ℝ) - (n : ℝ) / M| ≤ 1 := by
  let A := box n M r
  have ha (x : ℕ) : x ∈ A ↔ x < n ∧ x % M = r % M := by
    unfold A box
    rw [mem_filter, mem_range]
    rfl
  have hr := Nat.mod_lt r hm
  have hl : n / M ≤ A.card := by
    have hs : (range (n / M)).image (fun i => i * M + r % M) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      apply (ha _).mpr
      have hi' : (i + 1) * M ≤ n :=
        (Nat.le_div_iff_mul_le hm).mp (mem_range.mp hi)
      rw [Nat.add_mul, Nat.one_mul] at hi'
      exact ⟨by omega, by simp [Nat.add_mod]⟩
    have hi : Function.Injective (fun i : ℕ => i * M + r % M) := by
      intro i j h
      exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel h)
    simpa only [card_image_of_injective _ hi, card_range] using card_le_card hs
  have hu : A.card ≤ n / M + 1 := by
    have hs : A.image (fun x => x / M) ⊆ range (n / M + 1) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((ha x).mp hx).1.le))
    have hi : Set.InjOn (fun x => x / M) A := by
      intro x hx y hy h
      change x / M = y / M at h
      have h₁ := Nat.mod_add_div x M
      have h₂ := Nat.mod_add_div y M
      rw [((ha x).mp hx).2, h] at h₁
      rw [((ha y).mp hy).2] at h₂
      exact h₁.symm.trans h₂
    simpa only [card_image_of_injOn hi, card_range] using card_le_card hs
  have hl' : ((n / M : ℕ) : ℝ) ≤ A.card := by exact_mod_cast hl
  have hu' : (A.card : ℝ) ≤ ((n / M : ℕ) : ℝ) + 1 := by exact_mod_cast hu
  have hq : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / M := Nat.cast_div_le
  have ht : (n : ℝ) / M < ((n / M : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hm)]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (n / M))
  change |(A.card : ℝ) - _| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hl', hu', hq, ht]

private def avg (p : ℕ) (f : ℕ → ℝ) := (∑ a ∈ range p, f a) / p

/-- Independent residue coordinates, with the endpoint errors counted once per cell. -/
private lemma average {M : ℕ} (hm : 0 < M) (n r : ℕ) (S : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hs : ∀ p ∈ S, p.Prime ∧ p.Coprime M) (hf : ∀ p ∈ S, ∀ a, |f p a| ≤ 1) :
    |(∑ x ∈ box n M r, ∏ p ∈ S, f p (x % p)) -
      (n:ℝ)/M * ∏ p ∈ S, avg p (f p)| ≤ ↑(∏ p ∈ S, p) := by
  induction S using Finset.induction_on generalizing M r with
  | empty => simpa using count hm n r
  | @insert p S hp ih =>
    obtain ⟨pr,co⟩ := hs p (mem_insert_self ..)
    let R (a : ℕ) := (Nat.chineseRemainder co.symm r a).val
    let A (a : ℕ) := ∑ x ∈ box n (M*p) (R a), ∏ q ∈ S, f q (x % q)
    let C := (n:ℝ)/↑(M*p) * ∏ q ∈ S, avg q (f q)
    have err (a : ℕ) : |A a - C| ≤ ↑(∏ q ∈ S, q) := by
      refine ih (Nat.mul_pos hm pr.pos) (R a) ?_ (fun q hq => hf q (mem_insert_of_mem hq))
      intro q hq
      obtain ⟨hq',hq''⟩ := hs q (mem_insert_of_mem hq)
      exact ⟨hq', Nat.coprime_mul_iff_right.mpr ⟨hq'',
        (Nat.coprime_primes hq' pr).mpr (fun h => hp (h ▸ hq))⟩⟩
    have split : (∑ x ∈ box n M r, ∏ q ∈ insert p S, f q (x % q)) =
        ∑ a ∈ range p, f p a * A a := by
      have maps : ∀ x ∈ box n M r, x % p ∈ range p :=
        fun x _ => mem_range.mpr (Nat.mod_lt _ pr.pos)
      rw [← sum_fiberwise_of_maps_to (g := fun x => x % p) maps]
      refine sum_congr rfl fun a ha => ?_
      have same : (box n M r).filter (fun x => x % p = a) = box n (M*p) (R a) := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ha), R] using
          refine_box co.symm n r a
      unfold A
      rw [← same, mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [prod_insert hp, (mem_filter.mp hx).2]
    have main : (n:ℝ)/M * (∏ q ∈ insert p S, avg q (f q)) =
        ∑ a ∈ range p, f p a * C := by
      rw [prod_insert hp, ← sum_mul]
      simp only [avg, C, Nat.cast_mul]
      ring
    rw [split, main, ← sum_sub_distrib, prod_insert hp, Nat.cast_mul]
    refine (abs_sum_le_sum_abs ..).trans ?_
    trans ∑ _a ∈ range p, (↑(∏ q ∈ S, q) : ℝ)
    · refine sum_le_sum fun a _ => ?_
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul (hf p (mem_insert_self ..) a) (err a) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · simp

private def wave (n p a : ℕ) : ℝ :=
  2 / (p:ℝ) - if a ∈ ({0, n % p} : Finset ℕ) then 1 else 0

private lemma wave_bound {p : ℕ} (hp : p.Prime) (n a : ℕ) : |wave n p a| ≤ 1 := by
  have h : (2:ℝ)/p ≤ 1 := (div_le_one (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr
    (by exact_mod_cast hp.two_le)
  have z : (0:ℝ) ≤ 2 / p := by positivity
  rw [wave, abs_le]
  split <;> constructor <;> linarith

private lemma moments {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) :
    avg p (wave n p) = 0 ∧ avg p (fun a => wave n p a * wave n p a) ≤ (2:ℝ)/p := by
  let I (a : ℕ) : ℝ := if a ∈ ({0, n % p} : Finset ℕ) then 1 else 0
  have hI : (∑ a ∈ range p, I a) = 2 := by
    have sub : ({0, n % p} : Finset ℕ) ⊆ range p := by
      simp [insert_subset_iff, hp.pos, Nat.mod_lt _ hp.pos]
    have ne : 0 ≠ n % p := fun h => hn (Nat.dvd_iff_mod_eq_zero.mpr h.symm)
    unfold I
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, sum_pair ne]
    norm_num
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  constructor
  · change ((∑ a ∈ range p, ((2:ℝ)/p - I a)) / p) = 0
    rw [sum_sub_distrib, hI, sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ pp.ne',
      sub_self, zero_div]
  · have he (a) : wave n p a * wave n p a =
        ((2:ℝ)/p)^2 + (1 - 4/(p:ℝ)) * I a := by
      unfold wave I
      split <;> ring
    unfold avg
    simp_rw [he]
    rw [sum_add_distrib, ← mul_sum, hI, sum_const, card_range, nsmul_eq_mul]
    apply div_le_div_of_nonneg_right _ pp.le
    field_simp
    linarith

private def signal (n d x : ℕ) : ℝ := ∏ p ∈ d.primeFactors, wave n p (x % p)

private lemma weight {d : ℕ} (hd : Squarefree d) :
    (∏ p ∈ d.primeFactors, (2:ℝ) / p) = (2:ℝ)^d.primeFactors.card / d := by
  rw [prod_div_distrib, prod_const, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

private lemma signal_eq {n d x : ℕ} (hd : Squarefree d)
    (hx : ∀ p ∈ d.primeFactors, ¬ p ∣ x ∧ ¬ x ≡ n [MOD p]) :
    signal n d x = (2:ℝ)^d.primeFactors.card / d := by
  rw [← weight hd]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨h₁,h₂⟩ := hx p hp
  have no : x % p ∉ ({0, n % p} : Finset ℕ) := by
    rw [mem_insert, mem_singleton]
    exact not_or.mpr ⟨fun h => h₁ (Nat.dvd_iff_mod_eq_zero.mpr h), h₂⟩
  simp only [wave, no, ite_false, sub_zero]

private def joint (n d e p a : ℕ) : ℝ :=
  (if p ∈ d.primeFactors then wave n p a else 1) *
  (if p ∈ e.primeFactors then wave n p a else 1)

private lemma joint_eq (n d e x : ℕ) :
    (∏ p ∈ d.primeFactors ∪ e.primeFactors, joint n d e p (x % p)) =
    signal n d x * signal n e x := by
  unfold joint signal
  rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, inter_eq_right.mpr subset_union_left,
    inter_eq_right.mpr subset_union_right]

private lemma joint_bound {p : ℕ} (hp : p.Prime) (n d e a : ℕ) :
    |joint n d e p a| ≤ 1 := by
  rw [joint, abs_mul]
  refine (mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  all_goals split
  all_goals first | exact wave_bound hp _ _ | exact le_of_eq abs_one

private lemma diagonal {n d e : ℕ} (sd : Squarefree d) (se : Squarefree e)
    (hn : ∀ p ∈ d.primeFactors ∪ e.primeFactors, ¬ p ∣ n) :
    (∏ p ∈ d.primeFactors ∪ e.primeFactors, avg p (joint n d e p)) ≤
    if d = e then (2:ℝ)^d.primeFactors.card / d else 0 := by
  split
  next h =>
    subst e
    rw [union_idempotent, ← weight sd]
    have h (p : ℕ) (hp : p ∈ d.primeFactors) :
        joint n d d p = fun a => wave n p a * wave n p a := by
      funext a
      simp only [joint, hp, ite_true]
    refine prod_le_prod₀ ?_ ?_
    · intro p hp
      rw [h p hp, avg]
      exact div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)
    · intro p hp
      rw [h p hp]
      exact (moments (Nat.prime_of_mem_primeFactors hp) (hn p (mem_union_left _ hp))).2
  next h =>
    apply le_of_eq
    by_contra hne
    have same : d.primeFactors = e.primeFactors := by
      ext p
      constructor
      · intro hp
        by_contra hq
        have hu := mem_union_left e.primeFactors hp
        apply hne
        apply prod_eq_zero hu
        have z := (moments (Nat.prime_of_mem_primeFactors hp) (hn p hu)).1
        simpa only [avg, joint, hp, hq, ite_true, ite_false, mul_one] using z
      · intro hp
        by_contra hq
        have hu := mem_union_right d.primeFactors hp
        apply hne
        apply prod_eq_zero hu
        have z := (moments (Nat.prime_of_mem_primeFactors hp) (hn p hu)).1
        simpa only [avg, joint, hp, hq, ite_true, ite_false, one_mul] using z
    apply h
    calc
      d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree sd).symm
      _ = ∏ p ∈ e.primeFactors, p := by rw [same]
      _ = e := Nat.prod_primeFactors_of_squarefree se

private lemma covariance {n U V d e : ℕ} (hu : 0 < U) (hv : 0 < V) (hc : U.Coprime V)
    (sd : Squarefree d) (se : Squarefree e)
    (hd : d.Coprime (n*(U*V))) (he : e.Coprime (n*(U*V))) :
    ∑ x ∈ grid n U V, signal n d x * signal n e x ≤
      (n:ℝ)/((U:ℝ)*V) * (if d = e then (2:ℝ)^d.primeFactors.card / d else 0) + (d:ℝ)*e := by
  have facts (p) (hp : p ∈ d.primeFactors ∪ e.primeFactors) :
      p.Prime ∧ p.Coprime n ∧ p.Coprime (U*V) := by
    rw [← Nat.coprime_mul_iff_right]
    rcases mem_union.mp hp with h|h
    · exact ⟨Nat.prime_of_mem_primeFactors h, hd.coprime_dvd_left (Nat.dvd_of_mem_primeFactors h)⟩
    · exact ⟨Nat.prime_of_mem_primeFactors h, he.coprime_dvd_left (Nat.dvd_of_mem_primeFactors h)⟩
  have cells : (∏ p ∈ d.primeFactors ∪ e.primeFactors, p) ≤ d * e := by
    have pos : 0 < ∏ p ∈ d.primeFactors ∩ e.primeFactors, p := by
      exact prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).pos
    refine (Nat.le_mul_of_pos_right _ pos).trans_eq ?_
    rw [prod_union_inter, Nat.prod_primeFactors_of_squarefree sd, Nat.prod_primeFactors_of_squarefree se]
  have eq : grid n U V = box n (U*V) (Nat.chineseRemainder hc 0 n).val := by
    rw [← refine_box hc]
    ext x
    simp only [grid, box, mem_filter, and_assoc, Nat.modEq_zero_iff_dvd]
  have h := (abs_le.mp (average (Nat.mul_pos hu hv) n (Nat.chineseRemainder hc 0 n).val
    (d.primeFactors ∪ e.primeFactors) (joint n d e)
    (fun p hp => ⟨(facts p hp).1, (facts p hp).2.2⟩)
    (fun p hp a => joint_bound (facts p hp).1 n d e a))).2
  rw [← eq, Nat.cast_mul] at h
  simp_rw [joint_eq] at h
  refine (sub_le_iff_le_add'.mp h).trans (add_le_add ?_ (by exact_mod_cast cells))
  exact mul_le_mul_of_nonneg_left (diagonal sd se fun p hp =>
    (facts p hp).1.coprime_iff_not_dvd.mp (facts p hp).2.1) (by positivity)

private lemma second {n U V T : ℕ} (hu : 0 < U) (hv : 0 < V) (hc : U.Coprime V)
    (D : Finset ℕ)
    (hd : ∀ d ∈ D, (1 ≤ d ∧ d ≤ T^2) ∧ Squarefree d ∧ d.Coprime (n*(U*V))) :
    ∑ x ∈ grid n U V, (∑ d ∈ D, signal n d x)^2 ≤
      (n:ℝ) / ((U:ℝ)*V) * (∑ d ∈ D, (2:ℝ)^d.primeFactors.card / d) + (T:ℝ)^8 := by
  have dc : D.card ≤ T^2 := by
    simpa using card_le_card (show D ⊆ Icc 1 (T^2) from fun d h => mem_Icc.mpr (hd d h).1)
  trans ∑ d ∈ D, ∑ e ∈ D,
    ((n:ℝ)/((U:ℝ)*V) * (if d = e then (2:ℝ)^d.primeFactors.card / d else 0) + (T:ℝ)^2*T^2)
  · simp only [sq, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun d d' => ?_
    rw [sum_comm]
    refine sum_le_sum fun e e' => ?_
    obtain ⟨⟨_,dl⟩,sd,dc'⟩ := hd d d'
    obtain ⟨⟨_,el⟩,se,ec⟩ := hd e e'
    refine (covariance hu hv hc sd se dc' ec).trans (add_le_add le_rfl ?_)
    rw [sq] at dl el
    exact_mod_cast Nat.mul_le_mul dl el
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · congr 1
    exact sum_congr rfl fun d h => by simp [h]
  · have dc' : (D.card:ℝ) ≤ (T:ℝ)^2 := by exact_mod_cast dc
    calc
      _ ≤ (T:ℝ)^2*(T^2*(T^2*T^2)) := by gcongr
      _ = _ := by ring

theorem sieve {n U V T : ℕ} (hu : 0 < U) (hv : 0 < V) (hc : U.Coprime V)
    (size : T^8 * (U * V) ≤ n) (D : Finset ℕ) (one : 1 ∈ D)
    (hd : ∀ d ∈ D, (1 ≤ d ∧ d ≤ T^2) ∧ Squarefree d ∧ d.Coprime (n*(U*V)) ∧
      ∀ p ∈ d.primeFactors, p ≤ T)
    (X : Finset ℕ) (sub : X ⊆ grid n U V)
    (rough : ∀ x ∈ X, ∀ d ∈ D, ∀ p ∈ d.primeFactors, ¬ p ∣ x ∧ ¬ x ≡ n [MOD p]) :
    (X.card:ℝ) * (∑ d ∈ D, (2:ℝ)^d.primeFactors.card / d) ≤ 4 * ((n:ℝ) / ((U:ℝ)*V)) := by
  let H := ∑ d ∈ D, (2:ℝ)^d.primeFactors.card / d
  have h1 : 1 ≤ H := by
    simpa [H] using single_le_sum (f := fun d : ℕ => (2:ℝ)^d.primeFactors.card / d)
      (fun _ _ => by positivity) one
  have ht : (T:ℝ)^8 ≤ (n:ℝ) / ((U:ℝ)*V) := by
    rw [le_div_iff₀ (by positivity : 0 < (U:ℝ)*V)]
    exact_mod_cast size
  apply le_of_mul_le_mul_right _ (show 0 < H by linarith)
  calc
    _ = ∑ x ∈ X, (∑ d ∈ D, signal n d x)^2 := by
      trans ∑ _x ∈ X, H^2
      · rw [sum_const, nsmul_eq_mul, pow_two, ← mul_assoc]
      · refine sum_congr rfl fun x h => ?_
        exact congrArg (· ^ 2) (sum_congr rfl fun d h' =>
          (signal_eq (hd d h').2.1 (rough x h d h')).symm)
    _ ≤ ∑ x ∈ grid n U V, (∑ d ∈ D, signal n d x)^2 :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
    _ ≤ _ := by
      refine (second (n := n) (T := T) hu hv hc D fun d h =>
        ⟨(hd d h).1, (hd d h).2.1, (hd d h).2.2.1⟩).trans ?_
      have hm := ht.trans (le_mul_of_one_le_right (by positivity) h1)
      change (n:ℝ) / ((U:ℝ)*V) * H + _ ≤ 4 * _ * H
      linarith only [hm, show 0 ≤ (T:ℝ)^8 by positivity]

end DualGrid
end

noncomputable section
namespace DualHarm
open Finset

def ds (T Q : ℕ) := (Icc 1 (T^2)).filter fun d =>
  Squarefree d ∧ d.Coprime Q ∧ ∀ p ∈ d.primeFactors, p ≤ T

def mass (D : Finset ℕ) : ℝ := ∑ d ∈ D, (2:ℝ)^d.primeFactors.card / d

def D (T Q : ℕ) := (Icc 1 T).filter fun d => Squarefree d ∧ d.Coprime Q

/-- A multiplicative cover transfers harmonic mass, even when factors overlap. -/
theorem cover {ι : Type*} {S U : Finset ℕ} (I : Finset ι) (g : ι → ℕ)
    (h : ∀ x ∈ S, ∃ i ∈ I, ∃ y ∈ U, g i * y = x) :
    (∑ x ∈ S, (1 : ℝ) / x) ≤
      (∑ i ∈ I, (1 : ℝ) / g i) * ∑ y ∈ U, (1 : ℝ) / y := by
  let f : ι × ℕ → ℕ := fun z => g z.1 * z.2
  have hs : S ⊆ (I ×ˢ U).image f := by
    intro x hx
    obtain ⟨i, hi, y, hy, he⟩ := h x hx
    exact mem_image.mpr ⟨(i, y), mem_product.mpr ⟨hi, hy⟩, he⟩
  calc
    _ ≤ ∑ x ∈ (I ×ˢ U).image f, (1 : ℝ) / x :=
      sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ ≤ ∑ z ∈ I ×ˢ U, (1 : ℝ) / f z :=
      sum_image_le_of_nonneg (by intros; positivity)
    _ = _ := by
      rw [sum_product, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [f, Nat.cast_mul, one_div, mul_inv]

def R (T Q : ℕ) : ℝ := ∑ x ∈ D T Q, (1 : ℝ) / x

theorem R_nonneg (T Q : ℕ) : 0 ≤ R T Q := by
  unfold R
  positivity

theorem squares (T : ℕ) : (∑ i ∈ Icc 1 T, (1 : ℝ) / ↑(i ^ 2)) ≤ 2 := by
  have hi : Icc 1 T = Ioo 0 (T + 1) := by
    ext i
    simp only [mem_Icc, mem_Ioo]
    omega
  rw [hi]
  simpa [one_div] using (sum_Ioo_inv_sq_le (α := ℝ) 0 (T + 1))

theorem squarefree_mass (T : ℕ) :
    (∑ x ∈ Icc 1 T, (1 : ℝ) / x) ≤ 2 * R T 1 := by
  unfold R
  have bound := squares T
  refine le_trans (cover (Icc 1 T) (fun i => i ^ 2) ?_)
    (mul_le_mul_of_nonneg_right bound (by positivity))
  intro x hx
  obtain ⟨hx, hT⟩ := mem_Icc.mp hx
  obtain ⟨y, i, hy, hi, he, hsq⟩ := Nat.sq_mul_squarefree_of_pos hx
  have hyx : y ∣ x := he ▸ dvd_mul_left y (i ^ 2)
  have hix : i ∣ x := he ▸ dvd_trans (dvd_pow_self i (by decide : 2 ≠ 0))
    (dvd_mul_right (i ^ 2) y)
  refine ⟨i, mem_Icc.mpr ⟨hi, (Nat.le_of_dvd hx hix).trans hT⟩, y, ?_, he⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hy, (Nat.le_of_dvd hx hyx).trans hT⟩, hsq, by simp⟩

/-- A squarefree number containing the forbidden prime has a unique copy to delete. -/
theorem remove_prime (T Q : ℕ) {p : ℕ} (hp : p.Prime) :
    R T Q ≤ (1 + (1 : ℝ) / p) * R T (Q * p) := by
  unfold R
  have bound : (∑ i ∈ ({1, p} : Finset ℕ), (1 : ℝ) / i) ≤ 1 + (1 : ℝ) / p := by
    rw [sum_pair hp.ne_one.symm]
    simp
  refine le_trans (cover ({1, p} : Finset ℕ) (fun i => i) ?_)
    (mul_le_mul_of_nonneg_right bound (by positivity))
  intro x hx
  obtain ⟨hx, hsq, hQ⟩ := mem_filter.mp hx
  by_cases hpx : p ∣ x
  · obtain ⟨y, rfl⟩ := hpx
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hx
    have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
    have hyt := (Nat.le_of_dvd hpos (dvd_mul_left y p)).trans hle
    obtain ⟨hcop, _, hys⟩ := Nat.squarefree_mul_iff.mp hsq
    refine ⟨p, by simp, y, mem_filter.mpr ⟨mem_Icc.mpr ⟨hy, hyt⟩, hys, ?_⟩, rfl⟩
    exact Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_left.mp hQ).2, hcop.symm⟩
  · refine ⟨1, by simp, x, mem_filter.mpr ⟨hx, hsq, ?_⟩, one_mul x⟩
    exact Nat.coprime_mul_iff_right.mpr ⟨hQ, (hp.coprime_iff_not_dvd.mpr hpx).symm⟩

/-- Successive deletion charges the exact local factors. -/
theorem remove_many (T Q : ℕ) (I : Finset ℕ) (hi : ∀ p ∈ I, Nat.Prime p) :
    R T Q ≤ (∏ p ∈ I, (1 + (1 : ℝ) / p)) * R T (Q * ∏ p ∈ I, p) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert p I hp ih =>
    have h := ih (fun q hq => hi q (mem_insert_of_mem hq))
    have h' := remove_prime T (Q * ∏ q ∈ I, q) (hi p (mem_insert_self _ _))
    rw [prod_insert hp, prod_insert hp, mul_comm p (∏ q ∈ I, q), ← mul_assoc Q]
    refine h.trans ((mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq ?_)
    ring

theorem remove_set (T Q M : ℕ) (I : Finset ℕ) (hi : ∀ p ∈ I, Nat.Prime p)
    (hcov : ∀ p : ℕ, p.Prime → p ≤ T → p ∣ M → p ∣ Q ∨ p ∈ I)
    {C : ℝ} (hC : (∏ p ∈ I, (1 + (1 : ℝ) / p)) ≤ C) :
    R T Q ≤ C * R T (Q * M) := by
  refine (remove_many T Q I hi).trans (mul_le_mul hC ?_ (R_nonneg _ _)
    (le_trans (by positivity) hC))
  unfold R
  refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
  intro x hx
  obtain ⟨hx, hs, hc⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx, hs, Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_mul_iff_right.mp hc).1, Nat.coprime_of_dvd ?_⟩⟩
  intro p hp hpx hpm
  obtain ⟨hx1, hxT⟩ := mem_Icc.mp hx
  apply hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hpx)
  rcases hcov p hp ((Nat.le_of_dvd hx1 hpx).trans hxT) hpm with hd | hmem
  · exact dvd_mul_of_dvd_left hd _
  · exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p : ℕ => p) hmem) _

theorem remove_few (T Q : ℕ) {M : ℕ} (hm : 0 < M) (hM : M.primeFactors.card ≤ 3) :
    R T Q ≤ 8 * R T (Q * M) := by
  refine remove_set T Q M M.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp _ hd => Or.inr (Nat.mem_primeFactors.mpr ⟨hp, hd, hm.ne'⟩)) ?_
  calc
    _ ≤ ∏ _p ∈ M.primeFactors, (2 : ℝ) := by
      refine prod_le_prod₀ (by intros; positivity) fun p hp => ?_
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp1]
    _ = (2 : ℝ)^M.primeFactors.card := prod_const _
    _ ≤ 2^3 := pow_le_pow_right₀ (by norm_num) hM
    _ = 8 := by norm_num

theorem remove_n {n T : ℕ} {B : ℝ}
    (hs : (∏ l ∈ (Icc 3 T).filter (fun l => l.Prime ∧ l ∣ n),
      ((l:ℝ)-1)/((l:ℝ)-2)) ≤ B) :
    R T 2 ≤ B * R T (2 * n) := by
  refine remove_set T 2 n ((Icc 3 T).filter (fun l => l.Prime ∧ l ∣ n))
    (fun p hp => (mem_filter.mp hp).2.1) ?_ (le_trans ?_ hs)
  · intro p hp hpt hpn
    by_cases h : p = 2
    · exact Or.inl (by rw [h])
    · exact Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hp.two_le; omega, hpt⟩, hp, hpn⟩)
  · refine prod_le_prod₀ (by intros; positivity) fun p hp => ?_
    have h : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    have h0 : 0 < (p:ℝ) := by linarith
    have h2 : 0 < (p:ℝ) - 2 := by linarith
    field_simp
    linarith

theorem one_dim {n T U V : ℕ} {B : ℝ} (hT : 2 ≤ T) (hu : 0 < U) (hv : 0 < V)
    (hU : U.primeFactors.card ≤ 3) (hV : V.primeFactors.card ≤ 3) (hB : 1 ≤ B)
    (hs : (∏ l ∈ (Icc 3 T).filter (fun l => l.Prime ∧ l ∣ n),
      ((l:ℝ)-1)/((l:ℝ)-2)) ≤ B) :
    Real.log T ≤ 256 * B * R T (n*(U*V)) := by
  have hlog : Real.log T ≤ ∑ x ∈ Icc 1 T, (1 : ℝ) / x := by
    have hpos : 0 < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    refine le_trans (Real.log_le_log hpos (Nat.cast_le.mpr (Nat.le_succ T))) ?_
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      one_div] using log_add_one_le_harmonic T
  have h2 := remove_prime T 1 Nat.prime_two
  norm_num at h2
  have hinit : Real.log T ≤ 4 * R T 2 := by
    linarith only [hlog, squarefree_mass T, h2, R_nonneg T 2]
  have htail : R T (2*n) ≤ 64 * R T (n*(U*V)) := by
    have hsub : R T (2*n*U*V) ≤ R T (n*(U*V)) := by
      unfold R
      refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
      intro x hx
      obtain ⟨hx, hsq, hcop⟩ := mem_filter.mp hx
      rw [mul_assoc 2 n U, mul_assoc 2, mul_assoc n] at hcop
      exact mem_filter.mpr ⟨hx, hsq, (Nat.coprime_mul_iff_right.mp hcop).2⟩
    linarith only [remove_few T (2*n) hu hU, remove_few T (2*n*U) hv hV, hsub]
  have hB0 : 0 ≤ B := by linarith
  calc
    _ ≤ 4 * R T 2 := hinit
    _ ≤ 4 * (B * R T (2*n)) := mul_le_mul_of_nonneg_left (remove_n hs) (by norm_num)
    _ ≤ 4 * (B * (64 * R T (n*(U*V)))) := by gcongr
    _ = _ := by ring


theorem divisor_count {d : ℕ} (hd : Squarefree d) :
    d.divisors.card = 2 ^ d.primeFactors.card := by
  rw [Nat.card_divisors hd.ne_zero, ← prod_const]
  refine prod_congr rfl (fun p hp => ?_)
  rw [Nat.factorization_eq_one_of_squarefree hd (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]

theorem product_mem {T Q x y : ℕ} (hx : x ∈ D T Q) (hy : y ∈ D T Q)
    (hc : x.Coprime y) : x*y ∈ ds T Q := by
  obtain ⟨hx, hsx, hcx⟩ := mem_filter.mp hx
  obtain ⟨hy, hsy, hcy⟩ := mem_filter.mp hy
  obtain ⟨hx1, hxT⟩ := mem_Icc.mp hx
  obtain ⟨hy1, hyT⟩ := mem_Icc.mp hy
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hx1 hy1, by
    rw [sq]; exact Nat.mul_le_mul hxT hyT⟩, Nat.squarefree_mul_iff.mpr ⟨hc, hsx, hsy⟩,
    Nat.coprime_mul_iff_left.mpr ⟨hcx, hcy⟩, ?_⟩
  intro p hp
  rcases (Nat.prime_of_mem_primeFactors hp).dvd_mul.mp
      (Nat.dvd_of_mem_primeFactors hp) with h | h
  · exact (Nat.le_of_dvd hx1 h).trans hxT
  · exact (Nat.le_of_dvd hy1 h).trans hyT

theorem factor_mem {T Q a x : ℕ} (ha : a ∈ D T Q) (hd : x ∣ a) : x ∈ D T Q := by
  obtain ⟨ha, hs, hc⟩ := mem_filter.mp ha
  obtain ⟨ha1, haT⟩ := mem_Icc.mp ha
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd ha1,
    (Nat.le_of_dvd ha1 hd).trans haT⟩, hs.squarefree_of_dvd hd, hc.of_dvd_left hd⟩

/-- Splitting off the common divisor costs the convergent square sum.
The remaining pair is described by its squarefree product and one divisor. -/
theorem pairs (T Q : ℕ) : R T Q ^ 2 ≤ 2 * mass (ds T Q) := by
  let S := (Icc 1 T) ×ˢ ((ds T Q).sigma (α := fun _ : ℕ => ℕ) Nat.divisors)
  let f : ℕ × (Σ _d : ℕ, ℕ) → ℕ × ℕ := fun z =>
    (z.2.2 * z.1, (z.2.1 / z.2.2) * z.1)
  let w : ℕ × ℕ → ℝ := fun z => (1:ℝ) / z.1 * (1 / z.2)
  have cover_pairs : D T Q ×ˢ D T Q ⊆ S.image f := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨ha1, haT⟩ := mem_Icc.mp (mem_filter.mp ha).1
    obtain ⟨x,y,hcop,he,hf⟩ := Nat.exists_coprime a b
    have hx : x ∈ D T Q := factor_mem ha ⟨a.gcd b, he⟩
    have hy : y ∈ D T Q := factor_mem hb ⟨a.gcd b, hf⟩
    have hx1 : 0 < x := (mem_Icc.mp (mem_filter.mp hx).1).1
    have hy1 : 0 < y := (mem_Icc.mp (mem_filter.mp hy).1).1
    refine mem_image.mpr ⟨(a.gcd b, ⟨x*y,x⟩), mem_product.mpr ⟨mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left b ha1, (Nat.le_of_dvd ha1 (Nat.gcd_dvd_left _ _)).trans haT⟩,
      mem_sigma.mpr ⟨product_mem hx hy hcop, Nat.mem_divisors.mpr
        ⟨dvd_mul_right x y, (Nat.mul_pos hx1 hy1).ne'⟩⟩⟩, ?_⟩
    exact Prod.ext he.symm (by change x*y/x * a.gcd b = b; rw [Nat.mul_div_cancel_left y hx1, ← hf])
  calc
    R T Q ^ 2 = ∑ z ∈ D T Q ×ˢ D T Q, w z := by
      unfold R
      rw [sq, sum_mul_sum, sum_product]
    _ ≤ ∑ z ∈ S.image f, w z :=
      sum_le_sum_of_subset_of_nonneg cover_pairs (by intros; unfold w; positivity)
    _ ≤ ∑ z ∈ S, w (f z) := sum_image_le_of_nonneg (by intros; unfold w; positivity)
    _ = (∑ g ∈ Icc 1 T, (1:ℝ) / ↑(g^2)) * mass (ds T Q) := by
      unfold S mass
      rw [sum_product, sum_mul_sum]
      refine sum_congr rfl fun g _ => ?_
      rw [sum_sigma]
      refine sum_congr rfl fun d hd => ?_
      have hsq := (mem_filter.mp hd).2.1
      calc
        _ = ∑ _x ∈ d.divisors, (1:ℝ) / ↑(g^2) * (1 / d) := by
          refine sum_congr rfl fun x hx => ?_
          change (1:ℝ) / ↑(x * g) * (1 / ↑(d / x * g)) = _
          rw [div_mul_div_comm, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
          congr 2
          calc
            x * g * (d / x * g) = g^2 * (x * (d / x)) := by ring
            _ = _ := by rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hx).1]
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, divisor_count hsq, Nat.cast_pow, Nat.cast_ofNat]
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (squares T) (by unfold mass; positivity)

theorem lower {n T U V : ℕ} {B : ℝ} (hT : 2 ≤ T) (_hn : 0 < n) (hu : 0 < U) (hv : 0 < V)
    (hU : U.primeFactors.card ≤ 3) (hV : V.primeFactors.card ≤ 3) (hB : 1 ≤ B)
    (hs : (∏ l ∈ (Icc 3 T).filter (fun l => l.Prime ∧ l ∣ n),
      ((l:ℝ)-1)/((l:ℝ)-2)) ≤ B) :
    (Real.log T)^2 ≤ 100000000 * B^2 * mass (ds T (n*(U*V))) := by
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  have hmass : 0 ≤ mass (ds T (n*(U*V))) := by unfold mass; positivity
  calc
    _ ≤ (256 * B * R T (n*(U*V)))^2 :=
      pow_le_pow_left₀ hlog (one_dim hT hu hv hU hV hB hs) 2
    _ = 65536 * B^2 * R T (n*(U*V))^2 := by ring
    _ ≤ 65536 * B^2 * (2 * mass (ds T (n*(U*V)))) :=
      mul_le_mul_of_nonneg_left (pairs T _) (by positivity)
    _ = 131072 * B^2 * mass (ds T (n*(U*V))) := by ring
    _ ≤ _ := by gcongr; norm_num

end DualHarm
end

noncomputable section

namespace DualNarrow

open Finset

def pairs (T : ℕ) := (Icc 1 T ×ˢ Icc 1 T).filter fun z =>
  z.1.Prime ∧ z.2.Prime ∧ z.1 < z.2 ∧ T < z.1*z.2

def narrow (T : ℕ) (κ : ℝ) := (pairs T).filter fun z =>
  (z.1:ℝ)*z.2 ≤ (T:ℝ)^(1+κ)

def weight (P : Finset (ℕ × ℕ)) : ℝ := ∑ z ∈ P, (1:ℝ)/((z.1:ℝ)*z.2)

-- The dyadic argument and complementary-prime estimate adapt our ArmRecip bounds.
lemma log_two : 1/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

lemma cover {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, 0 < k ∧ x ≤ (2:ℝ)^k ∧ (k:ℝ) ≤ 2 * Real.log x + 1 := by
  let k := ⌊2 * Real.log x⌋₊ + 1
  have hx' := lt_of_lt_of_le zero_lt_one hx
  refine ⟨k, Nat.succ_pos _, ?_, ?_⟩
  · have h : 2 * Real.log x < k := by
      simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * Real.log x)
    rw [← Real.log_le_log_iff hx' (by positivity), Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left log_two.1 (Nat.cast_nonneg (α := ℝ) k)]
  · simp only [k, Nat.cast_add, Nat.cast_one, add_le_add_iff_right]
    exact Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg hx))

/-- A dyadic shell has bounded logarithmically weighted prime mass. -/
lemma shell {x : ℝ} (hx : 0 < x) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ 2*x) :
    ∑ p ∈ s, Real.log p / p ≤ 4 := by
  have hsub : s ⊆ (Ioc 0 ⌊2*x⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hP, _, hu⟩ := hs p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hP.pos,
      (Nat.le_floor_iff (by positivity)).mpr hu⟩, hP⟩
  have hθ : ∑ p ∈ s, Real.log p ≤ Chebyshev.theta (2*x) :=
    sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [log_two.2]
  apply (mul_le_mul_iff_right₀ hx).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, Real.log p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hP, h, _⟩ := hs p hp
      rw [← mul_div_assoc, div_le_iff₀ (hx.trans h), mul_comm]
      exact mul_le_mul_of_nonneg_left h.le (Real.log_nonneg (by exact_mod_cast hP.one_le))
    _ ≤ Real.log 4 * (2*x) := hθ.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h4 hx.le]

/-- Sum a shell estimate starting from an arbitrary positive scale. -/
lemma dyadic (x : ℝ) (f : ℕ → ℝ) (M : ℕ → ℝ)
    (h : ∀ j : ℕ, ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧
      x*2^j < (p:ℝ) ∧ (p:ℝ) ≤ 2*(x*2^j)) → ∑ p ∈ s, f p ≤ M j)
    (k : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ x*2^k) :
    ∑ p ∈ s, f p ≤ ∑ j ∈ range k, M j := by
  induction k generalizing s with
  | zero =>
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      have ht := hs p hp
      exact ht.2.1.not_ge (by simpa using ht.2.2)
    simp [he]
  | succ k ih =>
    rw [sum_range_succ, ← sum_filter_add_sum_filter_not s (fun p : ℕ => (p:ℝ) ≤ x*2^k)]
    refine add_le_add (ih _ ?_) (h k _ ?_)
    · intro p hp
      obtain ⟨hp,hu⟩ := mem_filter.mp hp
      exact ⟨(hs _ hp).1, (hs _ hp).2.1, hu⟩
    · intro p hp
      obtain ⟨hp,hl⟩ := mem_filter.mp hp
      refine ⟨(hs _ hp).1, lt_of_not_ge hl, (hs _ hp).2.2.trans_eq ?_⟩
      rw [pow_succ]
      ring

lemma log_mass {x : ℝ} (hx : 0 < x) (k : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ x*2^k) :
    ∑ p ∈ s, Real.log p / p ≤ 4 * k := by
  have h := dyadic x (fun p => Real.log p / p) (fun _ => 4)
    (fun _ => shell (by positivity)) k s hs
  simpa [mul_comm] using h

lemma log_band {x R : ℝ} (hx : 0 < x) (hR : 1 ≤ R) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ x*R) :
    ∑ p ∈ s, Real.log p / p ≤ 8 * Real.log R + 4 := by
  obtain ⟨k, _, hk, hkl⟩ := cover hR
  have hm := log_mass hx k s fun p hp =>
    ⟨(hs p hp).1, (hs p hp).2.1,
      (hs p hp).2.2.trans (mul_le_mul_of_nonneg_left hk hx.le)⟩
  linarith only [hm, hkl]

lemma log_initial {R : ℝ} (hR : 1 ≤ R) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ (p:ℝ) ≤ R) :
    ∑ p ∈ s, Real.log p / p ≤ 16 * Real.log R := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · rw [sum_empty]
    exact mul_nonneg (by norm_num) (Real.log_nonneg hR)
  have h2 : (2:ℝ) ≤ R := (show (2:ℝ) ≤ p by exact_mod_cast (hs p hp).1.two_le).trans
    (hs p hp).2
  have hm := log_band zero_lt_one hR s (by
    intro q hq
    obtain ⟨hq, hqR⟩ := hs q hq
    exact ⟨hq, by exact_mod_cast hq.one_lt, by simpa using hqR⟩)
  linarith only [hm, log_two.1, Real.log_le_log (by norm_num) h2]

/-- Fix the smaller prime. All complementary primes lie above the square
root of the product threshold. This supplies the large logarithm. -/
lemma complement {T u : ℕ} (hT : 0 < T) (hu : 0 < u) {R : ℝ} (hR : 1 ≤ R) (s : Finset ℕ)
    (hs : ∀ v ∈ s, v.Prime ∧ u < v ∧ T < u*v ∧ (u:ℝ)*v ≤ (T:ℝ)*R) :
    (∑ v ∈ s, (1:ℝ) / ((u:ℝ)*v)) * Real.log T ≤ (1:ℝ) / u * (16 * Real.log R + 8) := by
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  have hm := log_band (div_pos hT' hu') hR s (by
    intro v hv
    obtain ⟨hp,_,hl,hh⟩ := hs v hv
    refine ⟨hp, ?_, ?_⟩
    · rw [div_lt_iff₀ hu', mul_comm]
      exact_mod_cast hl
    · rw [div_mul_eq_mul_div, le_div_iff₀ hu', mul_comm]
      exact hh)
  rw [sum_mul]
  calc
    _ ≤ ∑ v ∈ s, (1:ℝ) / u * (2 * (Real.log v / v)) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨hp,huv,hl,_⟩ := hs v hv
      have hsq : (T:ℝ) ≤ (v:ℝ)^2 := by
        rw [sq]
        exact_mod_cast hl.le.trans (Nat.mul_le_mul_right _ huv.le)
      have hh := Real.log_le_log hT' hsq
      rw [Real.log_pow, Nat.cast_ofNat] at hh
      calc
        _ = (1:ℝ) / u * (Real.log T / v) := by ring
        _ ≤ _ := by
          rw [← mul_div_assoc (2:ℝ) (Real.log v) (v:ℝ)]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- For small first primes use the upper bound on the second prime.
For large first primes use the width of the product window. -/
lemma row_cost {T u : ℕ} (hT : 2 ≤ T) (hu : u.Prime) {t : ℝ} (ht : 0 < t)
    (hlarge : 1 ≤ t^2 * Real.log T) (s : Finset ℕ)
    (hs : ∀ v ∈ s, v.Prime ∧ u < v ∧ T < u*v ∧ v ≤ T ∧
        (u:ℝ)*v ≤ (T:ℝ)^(1+t^2)) :
    (∑ v ∈ s, (1:ℝ)/((u:ℝ)*v)) * Real.log T ≤
      (if (u:ℝ) ≤ (T:ℝ)^t then 32 * (Real.log u / u) else 0) +
        24*t * (Real.log u / u) := by
  have hT' : 1 < (T:ℝ) := by exact_mod_cast hT
  have hT0 : 0 < (T:ℝ) := zero_lt_one.trans hT'
  have hu2 : (2:ℝ) ≤ u := by exact_mod_cast hu.two_le
  have hu1 : (1:ℝ) ≤ u := by linarith
  have hlu := log_two.1.trans (Real.log_le_log (by norm_num) hu2)
  by_cases h : (u:ℝ) ≤ (T:ℝ)^t
  · rw [ite_eq_left h]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity)
      (div_nonneg (Real.log_nonneg hu1) (Nat.cast_nonneg u)))
    have hc := complement (by omega : 0 < T) hu.pos hu1 s (by
      intro v hv
      obtain ⟨hp, huv, hl, hvT, _⟩ := hs v hv
      refine ⟨hp, huv, hl, ?_⟩
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hvT) (Nat.cast_nonneg u))
    calc
      _ ≤ _ := hc
      _ ≤ (1:ℝ)/u * (32 * Real.log u) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlu]) (by positivity)
      _ = _ := by ring
  · rw [ite_eq_right h, zero_add]
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hT0 t) (le_of_not_ge h)
    rw [Real.log_rpow hT0] at hlog
    have hc := complement (by omega : 0 < T) hu.pos
      (Real.one_le_rpow hT'.le (sq_nonneg t)) s (by
        intro v hv
        obtain ⟨hp, huv, hl, _, hh⟩ := hs v hv
        rw [Real.rpow_add hT0, Real.rpow_one] at hh
        exact ⟨hp, huv, hl, hh⟩)
    rw [Real.log_rpow hT0] at hc
    calc
      _ ≤ _ := hc
      _ ≤ (1:ℝ)/u * (24*t * Real.log u) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hlarge, mul_le_mul_of_nonneg_left hlog ht.le]
      _ = _ := by ring

theorem narrow_le {T : ℕ} (hT : 2 ≤ T) {t : ℝ} (ht : 0 < t)
    (hlarge : 1 ≤ t^2 * Real.log T) : weight (narrow T (t^2)) ≤ 1024*t := by
  have hT' : 1 < (T:ℝ) := by exact_mod_cast hT
  have hlog := Real.log_pos hT'
  let A := (Icc 1 T).filter fun u : ℕ => u.Prime ∧ (u:ℝ) ≤ (T:ℝ)^t
  let B := (Icc 1 T).filter Nat.Prime
  have ha := log_initial (Real.one_le_rpow hT'.le ht.le) A fun _ hu => (mem_filter.mp hu).2
  rw [Real.log_rpow (zero_lt_one.trans hT')] at ha
  have hb := log_initial hT'.le B (by
    intro u hu
    obtain ⟨hu, hp⟩ := mem_filter.mp hu
    exact ⟨hp, Nat.cast_le.mpr (mem_Icc.mp hu).2⟩)
  have hsum : weight (narrow T (t^2)) * Real.log T ≤
      (∑ u ∈ A, 32 * (Real.log u / u)) + ∑ u ∈ B, 24*t * (Real.log u / u) := by
    dsimp only [A, B]
    rw [weight, narrow, pairs, filter_filter, sum_filter, sum_product, sum_filter, sum_filter,
      sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    by_cases hp : u.Prime
    · simp only [hp, true_and, ite_true]
      rw [← sum_filter]
      apply row_cost hT hp ht hlarge
      intro v hv
      obtain ⟨hv, ⟨hpv, huv, hl⟩, hh⟩ := mem_filter.mp hv
      exact ⟨hpv, huv, hl, (mem_Icc.mp hv).2, hh⟩
    · simp [hp]
  apply (mul_le_mul_iff_left₀ hlog).mp
  rw [← mul_sum, ← mul_sum] at hsum
  calc
    _ ≤ _ := hsum
    _ ≤ 32 * (16 * (t * Real.log T)) + 24*t * (16 * Real.log T) := by
      exact add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
        (mul_le_mul_of_nonneg_left hb (by positivity))
    _ ≤ _ := by linarith only [mul_pos ht hlog]

theorem total {T : ℕ} (hT : 2 ≤ T) : weight (pairs T) ≤ 100000 := by
  have h2 : (2:ℝ) ≤ T := by exact_mod_cast hT
  have h1 : (1:ℝ) ≤ T := by linarith
  have hlog := log_two.1.trans (Real.log_le_log (by norm_num) h2)
  have he : narrow T ((2:ℝ)^2) = pairs T := by
    apply filter_true_of_mem
    intro z hz
    obtain ⟨hu, hv⟩ := mem_product.mp (mem_filter.mp hz).1
    calc
      (z.1:ℝ)*z.2 ≤ (T:ℝ)*T :=
        mul_le_mul (Nat.cast_le.mpr (mem_Icc.mp hu).2) (Nat.cast_le.mpr (mem_Icc.mp hv).2)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (T:ℝ)^(2:ℝ) := by rw [Real.rpow_two, sq]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  rw [← he]
  exact (narrow_le hT (by norm_num : (0:ℝ) < 2) (by linarith only [hlog])).trans (by norm_num)

open Filter in
theorem small (ε : ℝ) (he : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ T : ℕ, N ≤ T → weight (narrow T κ) ≤ ε := by
  let t := min (1/2 : ℝ) (ε/1024)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1/2 := min_le_left _ _
  have htε : t ≤ ε/1024 := min_le_right _ _
  have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually_ge_atTop (1/t^2))
  refine ⟨t^2, by positivity, by nlinarith only [ht, ht1], max 2 N, le_max_left _ _, ?_⟩
  intro T hT
  have hlarge : 1 ≤ t^2 * Real.log T := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < t^2)).mp (hN T ((le_max_right _ _).trans hT))
  exact (narrow_le ((le_max_left _ _).trans hT) ht hlarge).trans (by linarith only [htε])

theorem primes_above {T : ℕ} (hT : 2 ≤ T) {κ : ℝ} (hk : 0 < κ) :
    (∑ p ∈ (Icc 1 (T^2)).filter (fun p => p.Prime ∧ T < p ∧ (p:ℝ) ≤ (T:ℝ)^(1+κ)),
      (1:ℝ)/p) ≤ 100*(κ+1/Real.log T) := by
  have hT' : 1 < (T:ℝ) := by exact_mod_cast hT
  have hT0 := zero_lt_one.trans hT'
  have hlog := Real.log_pos hT'
  let S := (Icc 1 (T^2)).filter fun p => p.Prime ∧ T < p ∧ (p:ℝ) ≤ (T:ℝ)^(1+κ)
  have hm := log_band hT0 (Real.one_le_rpow hT'.le hk.le) S (by
    intro p hp
    obtain ⟨_, hp, hl, hh⟩ := mem_filter.mp hp
    rw [Real.rpow_add hT0, Real.rpow_one] at hh
    exact ⟨hp, by exact_mod_cast hl, hh⟩)
  rw [Real.log_rpow hT0] at hm
  apply (mul_le_mul_iff_left₀ hlog).mp
  rw [sum_mul, mul_assoc (100:ℝ), add_mul, div_mul_cancel₀ _ hlog.ne']
  calc
    _ ≤ ∑ p ∈ S, Real.log p / p := by
      refine sum_le_sum fun p hp => ?_
      have hl : (T:ℝ) ≤ p := Nat.cast_le.mpr (mem_filter.mp hp).2.2.1.le
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right (Real.log_le_log hT0 hl) (Nat.cast_nonneg _)
    _ ≤ _ := by linarith only [hm, mul_pos hk hlog]

end DualNarrow
end

noncomputable section
namespace DualInc
open Finset DualGrid

abbrev Edge := ((ℕ × ℕ) × (ℕ × ℕ))

def sig (n u : ℕ) := (Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
def level (n : ℕ) := ((Icc 1 n).filter fun j => j^16 ≤ n).card
def col (n : ℕ) (e : Edge) := (sig n e.1.1, sig n e.1.2)
def coord (e : Edge) := e.1.1 * e.2.1
def code (s : ℕ × ℕ) : Finset ℕ := {1,s.1,s.2}
def prod2 (s : ℕ × ℕ) := s.1 * s.2
def fiber (n : ℕ) (F : Finset Edge) (s t : ℕ × ℕ) := F.filter fun e => col n e = (code s, code t)
def pair (s : ℕ × ℕ) := s.1.Prime ∧ s.2.Prime ∧ s.1 < s.2

structure Scale (n T : ℕ) : Prop where
  big : 2 ≤ T
  lo : T^16 ≤ n
  hi : n < (T+1)^16

lemma scale {n : ℕ} (hn : 2^16 ≤ n) : Scale n (level n) := by
  let S := (Icc 1 n).filter fun j => j^16 ≤ n
  have c (x : ℕ) (h : x^16 ≤ n) : x ≤ S.card := by
    have sub : Icc 1 x ⊆ S := by
      intro i hi
      obtain ⟨hi,hl⟩ := mem_Icc.mp hi
      have hi' := (Nat.pow_le_pow_left hl 16).trans h
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, (Nat.le_self_pow (by decide : 16 ≠ 0) i).trans hi'⟩,hi'⟩
    simpa using card_le_card sub
  have h2 := c 2 hn
  refine ⟨h2, ?_, lt_of_not_ge (fun h => (Nat.not_succ_le_self S.card) (c _ h))⟩
  by_contra! hb
  have sub : S ⊆ Icc 1 (S.card-1) := by
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    refine mem_Icc.mpr ⟨(mem_Icc.mp hi).1, Nat.le_sub_one_of_lt ?_⟩
    exact lt_of_not_ge fun hh => hb.not_ge ((Nat.pow_le_pow_left hh 16).trans hp)
  have h : S.card ≤ S.card - 1 := by simpa using card_le_card sub
  omega

variable {n T : ℕ} {e f : Edge} {s t : ℕ × ℕ}

lemma Scale.mem (sc : Scale n T) {x d : ℕ} :
    d ∈ sig n x ↔ 1 ≤ d ∧ d ≤ T ∧ d ∣ x := by
  simp only [sig,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨h,_⟩,d16,w⟩
    exact ⟨h,le_of_not_gt fun hh => sc.hi.not_ge ((Nat.pow_le_pow_left hh 16).trans d16),w⟩
  · rintro ⟨h,le,w⟩
    have p := (Nat.pow_le_pow_left le 16).trans sc.lo
    exact ⟨⟨h,(Nat.le_self_pow (by decide : 16 ≠ 0) d).trans p⟩,p,w⟩

lemma Scale.above (sc : Scale n T) {p : ℕ} (h : n < p^2) : T < p := by
  by_contra! le
  have ht := sc.big
  exact h.not_ge (((Nat.pow_le_pow_left le 2).trans
    (Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 2 ≤ 16))).trans sc.lo)

structure Raw (n : ℕ) (e : Edge) : Prop where
  left : 0 < e.1.1
  right : 0 < e.1.2
  balance : e.1.1 * e.2.1 + e.1.2 * e.2.2 = n
  p : e.2.1.Prime
  q : e.2.2.Prime
  pbig : n < e.2.1^2
  qbig : n < e.2.2^2

lemma unique_factor {u v p q : ℕ} (hu : 0 < u) (hp : p.Prime) (hq : q.Prime)
    (big : n < p^2) (bq : n < q^2) (h : u*p ≤ n) (eq : u*p = v*q) : (u,p) = (v,q) := by
  have hlt : n < p*q := by
    rcases le_total p q with e|e
    · exact big.trans_le (by rw [sq]; gcongr)
    · exact bq.trans_le (by rw [sq]; gcongr)
  have t : p ∣ v*q := eq ▸ dvd_mul_left p u
  rcases hp.dvd_mul.mp t with d|d
  · have vp := Nat.pos_of_ne_zero (left_ne_zero_of_mul (eq ▸ (Nat.mul_pos hu hp.pos).ne'))
    have h' := Nat.mul_le_mul_right q (Nat.le_of_dvd vp d)
    exact (hlt.not_ge (h'.trans (eq ▸ h))).elim
  · have pp := (Nat.prime_dvd_prime_iff_eq hp hq).mp d
    subst q
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hp.pos eq) rfl

lemma Raw.coord_lt (h : Raw n e) : coord e < n :=
  h.balance ▸ Nat.lt_add_of_pos_right (Nat.mul_pos h.right h.q.pos)

lemma raw_inj (h : Raw n e) (k : Raw n f) (same : coord e = coord f) : e = f := by
  have a := unique_factor h.left h.p k.p h.pbig k.pbig h.coord_lt.le same
  have b : e.1.2 * e.2.2 = f.1.2 * f.2.2 := by
    change e.1.1 * e.2.1 = f.1.1 * f.2.1 at same
    exact Nat.add_left_cancel (show f.1.1*f.2.1 + _ = _ from
      (congrArg (· + e.1.2 * e.2.2) same.symm).trans (h.balance.trans k.balance.symm))
  have c := unique_factor h.right h.q k.q h.qbig k.qbig
    (h.balance ▸ Nat.le_add_left _ _) b
  have aa := Prod.mk.inj a
  have cc := Prod.mk.inj c
  exact Prod.ext (Prod.ext aa.1 cc.1) (Prod.ext aa.2 cc.2)

structure Record (T : ℕ) (s : ℕ × ℕ) : Prop where
  same : pair s
  u : s.1 ≤ T
  v : s.2 ≤ T
  large : T < prod2 s

lemma pair.data (sc : Scale n T) (ps : pair s) {x : ℕ} (hx : sig n x = code s) :
    Record T s ∧ prod2 s ∣ x := by
  obtain ⟨u,v,w⟩ := ps
  have a := sc.mem.mp (show s.1 ∈ sig n x by rw [hx]; simp [code])
  have b := sc.mem.mp (show s.2 ∈ sig n x by rw [hx]; simp [code])
  have hc := u.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq u v).mp w.ne)
  have dv : prod2 s ∣ x := hc.mul_dvd_of_dvd_of_dvd a.2.2 b.2.2
  refine ⟨⟨⟨u,v,w⟩,a.2.1,b.2.1,?_⟩,dv⟩
  by_contra! h
  have lt : s.2 < prod2 s := by
    simpa only [prod2, one_mul] using Nat.mul_lt_mul_of_pos_right u.one_lt v.pos
  have p := sc.mem.mpr (show 1 ≤ prod2 s ∧ prod2 s ≤ T ∧ prod2 s ∣ x from
    ⟨Nat.mul_pos u.pos v.pos,h,dv⟩)
  rw [hx] at p
  have := u.one_lt
  simp only [code, mem_insert, mem_singleton] at p
  omega

lemma Record.small {p : ℕ} (r : Record T s) (hp : p.Prime) (d : p ∣ prod2 s) : p ≤ T := by
  rcases hp.dvd_mul.mp d with w|w
  · exact (Nat.le_of_dvd r.same.1.pos w).trans r.u
  · exact (Nat.le_of_dvd r.same.2.1.pos w).trans r.v

lemma Raw.sub_grid (h : Raw n e) {U V : ℕ} (a : U ∣ e.1.1) (b : V ∣ e.1.2) :
    coord e ∈ grid n U V := by
  refine mem_filter.mpr ⟨mem_range.mpr h.coord_lt, dvd_mul_of_dvd_left a _, ?_⟩
  have z : e.1.2 * e.2.2 ≡ 0 [MOD V] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left b _)
  rw [← h.balance]
  exact (Nat.add_zero (coord e)) ▸ (Nat.ModEq.refl (coord e)).add z.symm

lemma Record.pos (r : Record T s) : 0 < prod2 s := Nat.mul_pos r.same.1.pos r.same.2.1.pos

lemma Record.le (r : Record T s) : prod2 s ≤ T*T := Nat.mul_le_mul r.u r.v

lemma log_scale {n T : ℕ} (hT : 2 ≤ T) (hl : T^16 ≤ n) (hh : n < (T+1)^16) :
    0 < Real.log T ∧ Real.log T ≤ Real.log n ∧
      1 + Real.log n ≤ 34 * Real.log T := by
  have ht : (2:ℝ) ≤ T := by exact_mod_cast hT
  have ht' : (0:ℝ) < T := by linarith
  have ht₁ := ((show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans (Real.log_le_log (by norm_num) ht))
  have h₁ := Real.log_le_log (x := (T:ℝ)^16) (by positivity)
    (y := (n:ℝ)) (by exact_mod_cast hl)
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hl
  have h₂ := Real.log_le_log (x := (n:ℝ)) (by positivity)
    (y := ((T:ℝ)+1)^16) (by exact_mod_cast hh.le)
  have h₃ := Real.log_le_log (x := (T:ℝ)+1) (by positivity)
    (y := (T:ℝ)^2) (by nlinarith only [ht])
  rw [Real.log_pow, Nat.cast_ofNat] at h₁ h₂ h₃
  exact ⟨by linarith only [ht₁], by linarith only [h₁,ht₁], by linarith only [h₂,h₃,ht₁]⟩

lemma pair.factors (ps : pair s) : (prod2 s).primeFactors.card ≤ 2 := by
  have h : (prod2 s).primeFactors ⊆ {s.1, s.2} := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have hdiv := pp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp : p ∣ s.1 * s.2)
    simp only [mem_insert, mem_singleton]
    exact hdiv.imp (Nat.prime_dvd_prime_iff_eq pp ps.1).mp
      (Nat.prime_dvd_prime_iff_eq pp ps.2.1).mp
  exact (card_le_card h).trans (by simp [ps.2.2.ne])

lemma code_dvd {p : ℕ} (hp : p.Prime) (h : p ∈ code s) : p ∣ prod2 s := by
  simp only [code, mem_insert, mem_singleton, hp.ne_one, false_or] at h
  exact h.elim (fun w => w.symm ▸ dvd_mul_right _ _) (fun w => w.symm ▸ dvd_mul_left _ _)

/-- Both residue classes are forbidden away from the prime factors already
recorded by the progression. -/
lemma rough (sc : Scale n T) {U V d p : ℕ} (raw : Raw n e)
    (left : ∀ r ∈ sig n e.1.1, r.Prime → r ∣ U)
    (right : ∀ r ∈ sig n e.1.2, r.Prime → r ∣ V)
    (hd : d.Coprime (n*(U*V))) (hp : p ∈ d.primeFactors) (small : p ≤ T) :
    ¬ p ∣ coord e ∧ ¬ coord e ≡ n [MOD p] := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have forbidden : ¬ p ∣ U * V :=
    pp.coprime_iff_not_dvd.mp ((hd.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)).coprime_dvd_right
      (dvd_mul_left (U*V) n))
  constructor
  · intro h
    rcases pp.dvd_mul.mp h with ha | hq
    · exact forbidden (dvd_mul_of_dvd_left (left _ (sc.mem.mpr ⟨pp.pos,small,ha⟩) pp) _)
    · exact (Nat.prime_dvd_prime_iff_eq pp raw.p).mp hq |>.not_lt
        (small.trans_lt (sc.above raw.pbig))
  · intro h
    rw [← raw.balance] at h
    have hdv : p ∣ e.1.2 * e.2.2 := Nat.left_modEq_add_iff.mp h
    rcases pp.dvd_mul.mp hdv with hb | hq
    · exact forbidden (dvd_mul_of_dvd_right (right _ (sc.mem.mpr ⟨pp.pos,small,hb⟩) pp) _)
    · exact (Nat.prime_dvd_prime_iff_eq pp raw.q).mp hq |>.not_lt
        (small.trans_lt (sc.above raw.qbig))

/-- A uniform estimate allowing additional fixed prime factors, or an
additional power of a recorded prime, in either progression modulus. -/
theorem count {n T U V : ℕ} {B : ℝ} {F : Finset Edge}
    (sc : Scale n T) (hB : 1 ≤ B)
    (hs : (∏ l ∈ (Icc 3 T).filter (fun l => l.Prime ∧ l ∣ n), ((l:ℝ)-1)/((l:ℝ)-2)) ≤ B)
    (hu : 0 < U) (hv : 0 < V) (hc : U.Coprime V)
    (hU : U.primeFactors.card ≤ 3) (hV : V.primeFactors.card ≤ 3)
    (size : T^8 * (U * V) ≤ n)
    (hf : ∀ e ∈ F, Raw n e ∧ U ∣ e.1.1 ∧ V ∣ e.1.2 ∧
      (∀ p ∈ sig n e.1.1, p.Prime → p ∣ U) ∧ (∀ p ∈ sig n e.1.2, p.Prime → p ∣ V)) :
    (F.card:ℝ) * (1+Real.log n)^2 ≤ 1000000000000 * B^2 * n * ((1:ℝ)/U) * ((1:ℝ)/V) := by
  have ht := sc.big
  have ht' : 0 < T := by omega
  have hn : 0 < n := lt_of_lt_of_le (by positivity) sc.lo
  let X := F.image coord
  let D := DualHarm.ds T (n*(U*V))
  have one : 1 ∈ D := by
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ ht'.ne')⟩,
      squarefree_one,
      Nat.coprime_one_left _, by simp⟩
  have dh (d) (h : d ∈ D) :
      (1 ≤ d ∧ d ≤ T^2) ∧ Squarefree d ∧ d.Coprime (n*(U*V)) ∧
      ∀ p ∈ d.primeFactors, p ≤ T :=
    ⟨mem_Icc.mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  have hsub : X ⊆ grid n U V := by
    intro x h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨z,u,v,_⟩ := hf e he
    exact z.sub_grid u v
  have hrough (x) (hx : x ∈ X) (d) (hd : d ∈ D) (p) (hp : p ∈ d.primeFactors) :
      ¬ p ∣ x ∧ ¬ x ≡ n [MOD p] := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨z,_,_,u,v⟩ := hf e he
    exact rough sc z u v (dh d hd).2.2.1 hp ((dh d hd).2.2.2 p hp)
  have hcount : (X.card:ℝ) * DualHarm.mass D ≤ 4 * ((n:ℝ) / ((U:ℝ)*V)) :=
    DualGrid.sieve hu hv hc size D one dh X hsub hrough
  have eq : X.card = F.card := card_image_of_injOn
    (fun x hx y hy h => raw_inj (hf x hx).1 (hf y hy).1 h)
  have lower : (Real.log T)^2 ≤ 100000000 * B^2 * DualHarm.mass D :=
    DualHarm.lower sc.big hn hu hv hU hV hB hs
  have lg := log_scale sc.big sc.lo sc.hi
  have l2 : (1 + Real.log n)^2 ≤ 1156 * (Real.log T)^2 := by
    have z : 0 ≤ 1 + Real.log n := by linarith only [lg.1,lg.2.1]
    exact (pow_le_pow_left₀ z lg.2.2 2).trans_eq (by ring)
  rw [← eq]
  calc
    _ ≤ (X.card:ℝ) * (1156 * (100000000 * B^2 * DualHarm.mass D)) :=
      mul_le_mul_of_nonneg_left
        (l2.trans (mul_le_mul_of_nonneg_left lower (by norm_num))) (by positivity)
    _ = 115600000000 * B^2 * (X.card * DualHarm.mass D) := by ring
    _ ≤ 115600000000 * B^2 * (4 * ((n:ℝ) / ((U:ℝ)*V))) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = 462400000000 * B^2 * n * ((1:ℝ)/U) * ((1:ℝ)/V) := by ring
    _ ≤ _ := by gcongr; norm_num

end DualInc
end

noncomputable section
namespace DualColors
open Finset DualInc DualNarrow

def eligible (n : ℕ) (e : Edge) :=
  Raw n e ∧ (∃ s, pair s ∧ sig n e.1.1 = code s) ∧
  (∃ t, pair t ∧ sig n e.1.2 = code t) ∧
  Nat.Coprime n ((sig n e.1.1).lcm id * (sig n e.1.2).lcm id)

def factor (B : ℝ) := 1000000000000 * B^2

def sigma (n T : ℕ) : ℝ := ∏ l ∈ (Icc 3 T).filter (fun l => l.Prime ∧ l ∣ n),
  ((l:ℝ)-1)/((l:ℝ)-2)

variable {n T : ℕ} {B κ : ℝ} {F : Finset Edge} {s t : ℕ × ℕ} {e : Edge}

lemma rec_iff : s ∈ pairs T ↔ Record T s := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨_,u⟩,_,v⟩,p,q,h,k⟩
    exact ⟨⟨p,q,h⟩,u,v,k⟩
  · intro h
    exact ⟨⟨⟨h.same.1.pos,h.u⟩,h.same.2.1.pos,h.v⟩,h.same.1,h.same.2.1,h.same.2.2,h.large⟩

lemma decompose (sc : Scale n T) (he : eligible n e) :
    ∃ s ∈ pairs T, ∃ t ∈ pairs T, col n e = (code s, code t) := by
  obtain ⟨_,⟨s,ps,hs⟩,⟨t,pt,ht⟩,_⟩ := he
  exact ⟨s,rec_iff.mpr (ps.data sc hs).1,t,rec_iff.mpr (pt.data sc ht).1,Prod.ext hs ht⟩

lemma factors (sc : Scale n T) (r : Record T s) (z : Record T t)
    (h : e ∈ fiber n F s t) :
    sig n e.1.1 = code s ∧ sig n e.1.2 = code t ∧
    prod2 s ∣ e.1.1 ∧ prod2 t ∣ e.1.2 := by
  have he := Prod.mk.inj (show (sig n e.1.1, sig n e.1.2) = (code s,code t) from
    (mem_filter.mp h).2)
  exact ⟨he.1, he.2, (r.same.data sc he.1).2, (z.same.data sc he.2).2⟩

lemma separate (sc : Scale n T) (r : Record T s) (z : Record T t)
    (h : e ∈ fiber n F s t) (he : eligible n e) : (prod2 s).Coprime (prod2 t) := by
  obtain ⟨_,_,a,b⟩ := factors sc r z h
  apply Nat.coprime_of_dvd
  intro p hp u v
  have d : p ∣ n := he.1.balance ▸ dvd_add
    (dvd_mul_of_dvd_left (dvd_trans u a) _) (dvd_mul_of_dvd_left (dvd_trans v b) _)
  have m : p ∈ sig n e.1.1 := sc.mem.mpr ⟨hp.pos,r.small hp u,dvd_trans u a⟩
  have l : p ∣ (sig n e.1.1).lcm id := Finset.dvd_lcm (f := id) m
  exact hp.coprime_iff_not_dvd.mp (he.2.2.2.coprime_dvd_left d) (dvd_mul_of_dvd_left l _)

/-- Estimate one pair of signatures. Empty fibers are allowed. -/
theorem fiber_count (sc : Scale n T) (hB : 1 ≤ B) (hs : sigma n T ≤ B)
    (hf : ∀ e ∈ F, eligible n e) (r : Record T s) (z : Record T t) :
    ((fiber n F s t).card:ℝ) * (1+Real.log n)^2 ≤
      factor B * n * ((1:ℝ)/prod2 s) * ((1:ℝ)/prod2 t) := by
  by_cases ex : (fiber n F s t).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ex, card_empty, Nat.cast_zero, zero_mul]
    unfold factor
    positivity
  obtain ⟨e,he⟩ := ex
  have cp := separate sc r z he (hf e (mem_filter.mp he).1)
  have size : T^8 * (prod2 s * prod2 t) ≤ n := by
    have ht := sc.big
    calc
      _ ≤ T^8 * ((T*T)*(T*T)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul r.le z.le)
      _ = T^12 := by ring
      _ ≤ T^16 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ n := sc.lo
  apply DualInc.count sc hB hs r.pos z.pos cp (r.same.factors.trans (by decide))
    (z.same.factors.trans (by decide)) size
  intro y hy
  obtain ⟨a,b,u,v⟩ := factors sc r z hy
  refine ⟨(hf y (mem_filter.mp hy).1).1,u,v,?_,?_⟩
  · intro p hp pp
    exact code_dvd pp (a ▸ hp)
  · intro p hp pp
    exact code_dvd pp (b ▸ hp)

def exceptional (n T : ℕ) (κ : ℝ) (F : Finset Edge) :=
  (narrow T κ ×ˢ narrow T κ).biUnion fun z => fiber n F z.1 z.2

/-- The two narrow windows are summed independently. -/
lemma exceptional_bound (sc : Scale n T) (hB : 1 ≤ B) (hs : sigma n T ≤ B)
    (hf : ∀ e ∈ F, eligible n e) (κ : ℝ) :
    ((exceptional n T κ F).card:ℝ) * (1+Real.log n)^2 ≤
      factor B * n * (weight (narrow T κ))^2 := by
  let W := narrow T κ
  have cnt : (exceptional n T κ F).card ≤
      ∑ z ∈ W ×ˢ W, (fiber n F z.1 z.2).card := card_biUnion_le
  calc
    _ ≤ (∑ z ∈ W ×ˢ W, ((fiber n F z.1 z.2).card:ℝ)) * (1+Real.log n)^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (sq_nonneg _)
    _ = ∑ z ∈ W ×ˢ W, ((fiber n F z.1 z.2).card:ℝ) * (1+Real.log n)^2 := sum_mul ..
    _ ≤ ∑ z ∈ W ×ˢ W, factor B * n * ((1:ℝ)/prod2 z.1) * ((1:ℝ)/prod2 z.2) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨u,v⟩ := mem_product.mp hz
      exact fiber_count sc hB hs hf (rec_iff.mp (mem_filter.mp u).1)
        (rec_iff.mp (mem_filter.mp v).1)
    _ = _ := by
      rw [weight, sum_product, sq, ← mul_assoc, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      simp only [← mul_sum,prod2,Nat.cast_mul]
      ring

/-- Outside the two narrow windows at least one modulus is large by a fixed power. -/
lemma large (sc : Scale n T) (h : e ∈ F) (no : e ∉ exceptional n T κ F)
    (s0 : s ∈ pairs T) (t0 : t ∈ pairs T) (eq : col n e = (code s,code t)) :
    (T:ℝ)^(2+κ) ≤ (prod2 s:ℝ) * prod2 t := by
  have ht : (0:ℝ) < T := by exact_mod_cast (by have := sc.big; omega : 0 < T)
  have split : (T:ℝ)^(2+κ) = (T:ℝ)^(1+κ) * T := by
    rw [show (2:ℝ)+κ = 1+κ+1 by ring, Real.rpow_add_one ht.ne']
  have u : (T:ℝ) ≤ prod2 s := by exact_mod_cast (rec_iff.mp s0).large.le
  have v : (T:ℝ) ≤ prod2 t := by exact_mod_cast (rec_iff.mp t0).large.le
  rw [split]
  by_cases a : (prod2 s:ℝ) ≤ (T:ℝ)^(1+κ)
  · have b : (T:ℝ)^(1+κ) ≤ prod2 t := by
      by_contra! b
      apply no
      have x : s ∈ narrow T κ := mem_filter.mpr ⟨s0, by simpa [prod2] using a⟩
      have y : t ∈ narrow T κ := mem_filter.mpr ⟨t0, by simpa [prod2] using b.le⟩
      exact mem_biUnion.mpr ⟨(s,t),mem_product.mpr ⟨x,y⟩,mem_filter.mpr ⟨h,eq⟩⟩
    rw [mul_comm (prod2 s:ℝ)]
    exact mul_le_mul b u ht.le (by positivity)
  · exact mul_le_mul (le_of_not_ge a) v ht.le (by positivity)

lemma remaining (sc : Scale n T) (hB : 1 ≤ B) (hs : sigma n T ≤ B)
    (hf : ∀ e ∈ F, eligible n e) (κ : ℝ) :
    ((F \ exceptional n T κ F).card:ℝ) * (1+Real.log n)^2 * (T:ℝ)^(2+κ) ≤
      ((F.image (col n)).card:ℝ) * (factor B * n) := by
  let G := F \ exceptional n T κ F
  have gsub : G ⊆ F := sdiff_subset
  have fg (e) (he : e ∈ G) := hf e (gsub he)
  have pos : 0 ≤ factor B * n := by unfold factor; positivity
  have one (y) (hy : y ∈ G.image (col n)) :
      ((G.filter fun e => col n e = y).card:ℝ) * (1+Real.log n)^2 * (T:ℝ)^(2+κ) ≤
        factor B * n := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    obtain ⟨s,u,t,v,eq⟩ := decompose sc (fg _ he)
    obtain ⟨he1,he2⟩ := mem_sdiff.mp he
    have r := rec_iff.mp u
    have z := rec_iff.mp v
    have hx := fiber_count sc hB hs fg r z
    have hy := large sc he1 he2 u v eq
    have su := r.pos
    have tv := z.pos
    rw [eq]
    calc
      _ ≤ (factor B * n * ((1:ℝ)/prod2 s) * ((1:ℝ)/prod2 t)) *
          ((prod2 s:ℝ)*prod2 t) := mul_le_mul hx hy (by positivity) (by positivity)
      _ = _ := by field_simp
  have hcard : (G.image (col n)).card ≤ (F.image (col n)).card :=
    card_le_card (image_mono (col n) gsub)
  calc
    _ = ∑ y ∈ G.image (col n),
          ((G.filter fun e => col n e = y).card:ℝ) * (1+Real.log n)^2 * (T:ℝ)^(2+κ) := by
      change (G.card:ℝ) * _ * _ = _
      rw [card_eq_sum_card_image (col n) G, Nat.cast_sum, sum_mul, sum_mul]
    _ ≤ ∑ _ ∈ G.image (col n), factor B * n := sum_le_sum one
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) pos

/-- Discard both-small colors. The remaining loss from the constants is
absorbed by half of the extra exponent. -/
lemma growth {δ : ℝ} (sc : Scale n T) (hB : 1 ≤ B) (hs : sigma n T ≤ B)
    (hf : ∀ e ∈ F, eligible n e)
    (hsize : δ*n/(1+Real.log n)^2 ≤ (F.card:ℝ))
    (light : factor B * (weight (narrow T (κ+κ)))^2 ≤ δ/2)
    (absorb : factor B ≤ δ/2 * (T:ℝ)^κ) :
    (T:ℝ)^(2+κ) ≤ ((F.image (col n)).card:ℝ) := by
  let E := exceptional n T (κ+κ) F
  let G := F \ E
  have ht : 0 < T := by have := sc.big; omega
  have hn : 0 < n := lt_of_lt_of_le (by positivity) sc.lo
  have ha : 0 < factor B := by unfold factor; positivity
  have lg := log_scale sc.big sc.lo sc.hi
  have ln : 0 < 1+Real.log n := by linarith only [lg.1,lg.2.1]
  have size := (div_le_iff₀ (pow_pos ln 2)).mp hsize
  have he : (E.card:ℝ) * (1+Real.log n)^2 ≤ δ/2 * n :=
    (exceptional_bound sc hB hs hf (κ+κ)).trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right light (Nat.cast_nonneg _))
  have cnt : (F.card:ℝ) ≤ G.card + (E.card:ℝ) := by
    exact_mod_cast (show F.card ≤ G.card + E.card from card_le_card_sdiff_add_card)
  have lo : δ/2 * n ≤ (G.card:ℝ) * (1+Real.log n)^2 := by
    linarith only [he,size,mul_le_mul_of_nonneg_right cnt (sq_nonneg (1+Real.log n))]
  apply le_of_mul_le_mul_right _ (show 0 < factor B * n by positivity)
  calc
    _ ≤ (T:ℝ)^(2+κ) * (δ/2 * (T:ℝ)^κ * n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right absorb (Nat.cast_nonneg _)) (by positivity)
    _ = (δ/2 * n) * (T:ℝ)^(2+(κ+κ)) := by
      rw [← add_assoc (2:ℝ) κ κ, Real.rpow_add (by positivity : (0:ℝ) < T) (2+κ) κ]
      ring
    _ ≤ (G.card:ℝ) * (1+Real.log n)^2 * (T:ℝ)^(2+(κ+κ)) :=
      mul_le_mul_of_nonneg_right lo (by positivity)
    _ ≤ _ := remaining sc hB hs hf (κ+κ)

open Filter in
theorem threshold {δ : ℝ} (hB : 1 ≤ B) (hd : 0 < δ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    sigma n (level n) ≤ B → ∀ F : Finset Edge, (∀ e ∈ F, eligible n e) →
    δ*n/(1+Real.log n)^2 ≤ (F.card:ℝ) →
    (level n:ℝ)^(2+κ) ≤ ((F.image (col n)).card:ℝ) := by
  have ha : 0 < factor B := by unfold factor; positivity
  obtain ⟨η,hη,_,M,hM,window⟩ :=
    DualNarrow.small (Real.sqrt (δ/2 / factor B)) (by positivity)
  let κ := η/2
  have hk : 0 < κ := half_pos hη
  have h := (tendsto_rpow_atTop hk).comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.eventually_ge_atTop (factor B / (δ/2)))
  let J := max M K
  have b : 2^16 ≤ J^16 := Nat.pow_le_pow_left (hM.trans (le_max_left _ _)) _
  refine ⟨κ,hk,J^16,le_trans (by decide : 4 ≤ 2^16) b,?_⟩
  intro n hn hs F hf hsize
  have sc := scale (b.trans hn)
  have hj : J ≤ level n := by
    by_contra! hz
    exact sc.hi.not_ge ((Nat.pow_le_pow_left hz 16).trans hn)
  have small := window (level n) ((le_max_left _ _).trans hj)
  have large : factor B / (δ/2) ≤ (level n:ℝ)^κ :=
    hK (level n) ((le_max_right _ _).trans hj)
  refine growth sc hB hs hf hsize ?_ ((div_le_iff₀' (half_pos hd)).mp large)
  rw [show κ+κ = η from add_halves η, ← le_div_iff₀' ha]
  have nn : 0 ≤ weight (narrow (level n) η) := by unfold weight; positivity
  exact (pow_le_pow_left₀ nn small 2).trans_eq (Real.sq_sqrt (by positivity))

end DualColors
end

theorem Conjectures.TriangleLogSaving.Ep04 : (open scoped Classical in
∀ B δ : ℝ, 1 ≤ B → 0 < δ → ∃ κ : ℝ, 0 < κ ∧
 ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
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
let T := ((Finset.Icc 1 n).filter fun j => j^16 ≤ n).card
let σ : ℝ := ∏ l ∈ (Finset.Icc 3 T).filter (fun l => l.Prime ∧ l ∣ n),
 ((l:ℝ)-1)/((l:ℝ)-2)
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let pick := fun (H : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (f : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop) =>
 @Finset.filter _ f (fun _ => Classical.propDecidable _) H
let P := pick E fun e => Odd e.1.1 ∧ Odd e.1.2 ∧ pos e.1.1 ∧ pos e.1.2 ∧
 Nat.Coprime n ((sig e.1.1).lcm id * (sig e.1.2).lcm id)
let color := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (sig e.1.1, sig e.1.2)
σ ≤ B → ∀ F, F ⊆ P → δ*n/L^2 ≤ (F.card:ℝ) →
 (T:ℝ)^(2+κ) ≤ ((F.image color).card:ℝ)) := by
  classical
  intro B δ hB hd
  obtain ⟨κ,hκ,N,hN,h⟩ := DualColors.threshold hB hd
  refine ⟨κ,hκ,N,hN,?_⟩
  intro n hn _ L m J E c sig T σ pos pick P color hs F hf hsize
  refine h n hn hs F ?_ hsize
  intro e he
  have picked {G : Finset DualInc.Edge} {p : DualInc.Edge → Prop}
      {y : DualInc.Edge} (h : y ∈ pick G p) : y ∈ G ∧ p y := Finset.mem_filter.mp h
  obtain ⟨hE,_,_,ha,hb,hc⟩ := picked (hf he)
  obtain ⟨hJ,eq,_,p,q,pbig,qbig,_⟩ := Finset.mem_filter.mp hE
  obtain ⟨a,b⟩ := Finset.mem_product.mp (Finset.mem_product.mp hJ).1
  obtain ⟨u,v,pu,pv,uv,sa⟩ := ha.2
  obtain ⟨r,s,pr,ps,rs,sb⟩ := hb.2
  exact ⟨⟨(Finset.mem_Icc.mp a).1,(Finset.mem_Icc.mp b).1,eq,p,q,pbig,qbig⟩,
    ⟨(u,v),⟨pu,pv,uv⟩,sa⟩,⟨(r,s),⟨pr,ps,rs⟩,sb⟩,hc⟩
