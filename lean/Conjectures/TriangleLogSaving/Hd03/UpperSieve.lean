import Conjectures.TriangleLogSaving.Hd03.Factors
import Mathlib.Tactic.GCongr

-- BoxLift
section
open Finset Real ArithmeticFunction
open scoped Classical
noncomputable section
namespace HD03.Box

def Least (p n : ℕ) := ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q

theorem least_prime {p q : ℕ} (hq : q.Prime) (hpq : p ≤ q) : Least p q := by
  intro r hr hd
  rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp hd]
  exact hpq

theorem Least.mul {r p q : ℕ} (h : Least r p) (h' : Least r q) : Least r (p*q) := by
  intro s hs hd
  exact (hs.dvd_mul.mp hd).elim (h s hs) (h' s hs)

theorem Least.down {r p q : ℕ} (hp : r ≤ p) (h : Least p q) : Least r q :=
  fun s hs hd => hp.trans (h s hs hd)

theorem Least.unique {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ∣ n)
    (hd' : q ∣ n) (hl : Least p n) (hl' : Least q n) : p = q :=
  le_antisymm (hl _ hq hd') (hl' _ hp hd)

def liftP (P : Finset ℕ) (T : ℕ → Finset ℕ) := P.biUnion fun p => (T p).image (p * ·)

theorem mem_lift {P : Finset ℕ} {T : ℕ → Finset ℕ} {n : ℕ} :
    n ∈ liftP P T ↔ ∃ p ∈ P, ∃ q ∈ T p, p*q = n := by
  simp [liftP]

theorem card_lift {P : Finset ℕ} {T : ℕ → Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (ht : ∀ p ∈ P, ∀ q ∈ T p, Least p q) :
    ((liftP P T).card:ℝ) = ∑ p ∈ P, ((T p).card:ℝ) := by
  have hd : (P : Set ℕ).PairwiseDisjoint (fun p => (T p).image (p * ·)) := by
    intro p hm p' hm' h
    refine disjoint_left.mpr fun n hn hn' => ?_
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
    obtain ⟨q',hq',he⟩ := mem_image.mp hn'
    have hl := (least_prime (hp p hm) le_rfl).mul (ht p hm q hq)
    have hl' := (least_prime (hp p' hm') le_rfl).mul (ht p' hm' q' hq')
    rw [he] at hl'
    exact h (Least.unique (hp p hm) (hp p' hm') (dvd_mul_right _ _)
      (he ▸ dvd_mul_right _ _) hl hl')
  rw [liftP,card_biUnion hd,Nat.cast_sum]
  refine sum_congr rfl fun p h => ?_
  exact congrArg Nat.cast (card_image_iff.mpr (fun _ _ _ _ e =>
    Nat.eq_of_mul_eq_mul_left (hp _ h).pos e))

structure Layer (A : ℝ) (Z k : ℕ) (S : Finset ℕ) : Prop where
  sub : S ⊆ rough Z (interval A A)
  count : ∀ n ∈ S, cardFactors n = k

theorem Layer.disjoint {A : ℝ} {Z k l : ℕ} {S T : Finset ℕ}
    (hs : Layer A Z k S) (ht : Layer A Z l T) (h : k ≠ l) : Disjoint S T :=
  disjoint_left.mpr fun n h₁ h₂ => h ((hs.count n h₁).symm.trans (ht.count n h₂))

theorem combine {A : ℝ} {Z : ℕ} {P Q R : Finset ℕ}
    (hp : Layer A Z 1 P) (hq : Layer A Z 2 Q) (hr : Layer A Z 3 R) :
    (P.card:ℝ) + Q.card + R.card ≤ (rough Z (interval A A)).card := by
  have hd := hp.disjoint hq (by decide)
  have hd' : Disjoint (P ∪ Q) R :=
    disjoint_union_left.mpr ⟨hp.disjoint hr (by decide),hq.disjoint hr (by decide)⟩
  have hc := card_le_card (union_subset (union_subset hp.sub hq.sub) hr.sub)
  rw [card_union_of_disjoint hd',card_union_of_disjoint hd] at hc
  exact_mod_cast hc

def Leading (X : ℝ) (u : ℕ → ℝ) (i n : ℕ) :=
  ∃ p ∈ band X (u i) (u (i+1)), p ∣ n ∧ Least p n

theorem by_first {X : ℝ} (hx : 0 ≤ X) {u : ℕ → ℝ} (hu : Monotone u) {S : ℕ → Finset ℕ}
    {m : ℕ} (hs : ∀ i ∈ range m, ∀ n ∈ S i, Leading X u i n) :
    (((range m).biUnion S).card:ℝ) = ∑ i ∈ range m, ((S i).card:ℝ) := by
  have hd : (↑(range m) : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun n h h' => ?_
    obtain ⟨p,hp,hd,hl⟩ := hs i hi n h
    obtain ⟨q,hq,hd',hl'⟩ := hs j hj n h'
    obtain ⟨hp,hu₁,hu₂⟩ := mem_band.mp hp
    obtain ⟨hq,hv₁,hv₂⟩ := mem_band.mp hq
    obtain rfl := Least.unique hp hq hd hd' hl hl'
    rcases lt_or_gt_of_ne hij with hh | hh
    · exact hv₁.not_ge (hu₂.trans (mul_le_mul_of_nonneg_right (hu hh) hx))
    · exact hu₁.not_ge (hv₂.trans (mul_le_mul_of_nonneg_right (hu hh) hx))
  rw [card_biUnion hd,Nat.cast_sum]

theorem layer_union {A : ℝ} {Z k m : ℕ} {S : ℕ → Finset ℕ}
    (h : ∀ i ∈ range m, Layer A Z k (S i)) :
    Layer A Z k ((range m).biUnion S) := by
  constructor
  · intro n hn
    obtain ⟨i,hi,hn⟩ := mem_biUnion.mp hn
    exact (h i hi).sub hn
  · intro n hn
    obtain ⟨i,hi,hn⟩ := mem_biUnion.mp hn
    exact (h i hi).count n hn

end HD03.Box
end
end

-- BoxRegion
section
open Finset Real
open ArithmeticFunction (cardFactors cardFactors_apply_prime cardFactors_mul)
open scoped Classical
noncomputable section
namespace HD03.Box

structure Region (A : ℝ) (Z : ℕ) : Prop where
  apos : 0 < A
  zpos : 0 < Z
  low : 4.32 * log Z ≤ log A
  high : log A ≤ 4.34 * log Z
  nice : GoodLog (log A)

def tall (X : ℝ) := 1.000000001 * X

variable {A : ℝ} {Z : ℕ}

theorem GoodLog.pos {X : ℝ} (h : GoodLog X) : 0 < X := by linarith [h.big]

theorem GoodLog.log_mem (h : GoodLog (log A)) (ha : 0 < A) {n : ℕ}
    (hi : n ∈ interval A A) : log A ≤ log n ∧ log n ≤ tall (log A) := by
  obtain ⟨hl,hu⟩ := mem_interval.mp hi
  have hn := ha.trans_le hl
  have h' := log_le_log hn hu.le
  rw [show A + A = 2*A by ring,log_mul (by norm_num) ha.ne'] at h'
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold tall
  exact ⟨log_le_log ha hl,by linarith only [hh,h',h.big]⟩

theorem count_one (ha : 0 < A) (h : GoodLog (log A)) :
    0.99999 * A ≤ ((primes (interval A A)).card:ℝ) * log A := by
  have hs := h.dyad A ha (by linarith [h.big])
  have hu : (∑ p ∈ primes (interval A A), log p) ≤
      ((primes (interval A A)).card:ℝ) * tall (log A) := by
    refine (sum_le_sum fun p hp => (h.log_mem ha (mem_primes.mp hp).1).2).trans ?_
    rw [sum_const,nsmul_eq_mul]
  unfold tall at hu
  linarith only [ha,hs,hu]

theorem Region.above (h : Region A Z) {p : ℕ} (hp : p.Prime)
    (ht : 0.232 * log A ≤ log p) : Z < p := by
  by_contra! hh
  have hz := log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hh)
  linarith only [h.low,h.nice.big,ht,hz]

theorem Region.basic (h : Region A Z) : Layer A Z 1 (primes (interval A A)) := by
  constructor
  · intro p hp
    obtain ⟨hm,hp⟩ := mem_primes.mp hp
    have hu := (h.nice.log_mem h.apos hm).1
    have hz := h.above hp (by linarith only [h.nice.big,hu])
    exact mem_rough.mpr ⟨hm,fun q hq hd => hz.trans_le (least_prime hp le_rfl q hq hd)⟩
  · exact fun _ hp => cardFactors_apply_prime (mem_primes.mp hp).2

theorem nat_log_le {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (h : log p ≤ log q) : p ≤ q :=
  Nat.cast_le (α := ℝ) |>.mp (((log_le_log_iff (Nat.cast_pos.mpr hp)
    (Nat.cast_pos.mpr hq))).mp h)

def lastP (A : ℝ) (d : ℕ) := primes (interval (A/d) (A/d))

theorem mem_last {d p : ℕ} (hd : 0 < d) (hp : p ∈ lastP A d) :
    p.Prime ∧ d*p ∈ interval A A := by
  obtain ⟨hm,hp⟩ := mem_primes.mp hp
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  rw [mem_interval,← add_div,div_le_iff₀ hd',lt_div_iff₀ hd'] at hm
  rw [mem_interval,Nat.cast_mul,mul_comm (d:ℝ)]
  exact ⟨hp,hm⟩

theorem last_sum (h : Region A Z) {d : ℕ} (hd : 0 < d) (hm : log d ≤ 0.9*log A) :
    0.999999 * (A/d) ≤ ∑ r ∈ lastP A d, log r := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  refine h.nice.dyad _ (div_pos h.apos hd') ?_
  rw [log_div h.apos.ne' hd'.ne']
  linarith

theorem minlog {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : 0 < A)
    (hm : p*q ∈ interval A A) (hu : log p ≤ (1/2)*log A) : p ≤ q := by
  have hh := log_le_log ha (mem_interval.mp hm).1
  rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr hp.pos).ne' (Nat.cast_pos.mpr hq.pos).ne'] at hh
  exact nat_log_le hp.pos hq.pos (by linarith)

theorem pair_log_bound {a b t L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (h : a+b ≤ L) (ht : a ≤ t*L) (hu : t ≤ 1/2) :
    a*b ≤ t*(1-t)*L^2 := by
  have hw : 0 ≤ L - t*L - a := by linarith [mul_le_mul_of_nonneg_right hu hL]
  linarith only [mul_le_mul_of_nonneg_left h ha,mul_nonneg (sub_nonneg.mpr ht) hw]

theorem triple_log_bound {a b c L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a+b+c ≤ L) : 27*a*b*c ≤ L^3 := by
  have ht := pow_le_pow_left₀ (add_nonneg (add_nonneg ha hb) hc) h 3
  have hs := mul_nonneg (sq_nonneg (a+b-2*c)) (show 0 ≤ 4*(a+b)+c by positivity)
  have hu := mul_nonneg (sq_nonneg (a-b)) hc
  linarith only [ht,hs,hu]

end HD03.Box
end
end

-- BoxSemi
section
open Finset Real
open ArithmeticFunction (cardFactors cardFactors_apply_prime cardFactors_mul)
open scoped Classical
noncomputable section
namespace HD03.Box

def cuts (A : ℝ) (i : ℕ) := band (log A) (edge i) (edge (i+1))

def semi (A : ℝ) (i : ℕ) := liftP (cuts A i) (lastP A)

def second (A : ℝ) := (range 24).biUnion (semi A)

variable {A : ℝ} {Z i p q : ℕ}

theorem first_bounds (h : Region A Z) (hi : i ∈ range 24) (hp : p ∈ cuts A i) :
    p.Prime ∧ Z < p ∧ log p ≤ (1/2)*log A := by
  obtain ⟨ht,hl,hu⟩ := mem_band.mp hp
  have hs := edge_bounds hi
  exact ⟨ht,h.above ht ((mul_le_mul_of_nonneg_right hs.1 h.nice.pos.le).trans hl.le),
    hu.trans (mul_le_mul_of_nonneg_right hs.2 h.nice.pos.le)⟩

theorem ordered_two (h : Region A Z) (hi : i ∈ range 24) (hp : p ∈ cuts A i)
    (hq : q ∈ lastP A p) : Least p q := by
  obtain ⟨hp',_,hu⟩ := first_bounds h hi hp
  obtain ⟨hq',hm⟩ := mem_last hp'.pos hq
  exact least_prime hq' (minlog hp' hq' h.apos hm hu)

theorem secondary (h : Region A Z) (hi : i ∈ range 24) :
    Layer A Z 2 (semi A i) ∧ ∀ n ∈ semi A i, Leading (log A) edge i n := by
  have hf : ∀ n ∈ semi A i, n ∈ rough Z (interval A A) ∧
      cardFactors n = 2 ∧ Leading (log A) edge i n := by
    intro n hn
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_lift.mp hn
    obtain ⟨hp',hz,_⟩ := first_bounds h hi hp
    obtain ⟨hq',hm⟩ := mem_last hp'.pos hq
    have hl := (least_prime hp' le_rfl).mul (ordered_two h hi hp hq)
    refine ⟨mem_rough.mpr ⟨hm,fun r hr hd => hz.trans_le (hl _ hr hd)⟩,?_,
      p,hp,dvd_mul_right _ _,hl⟩
    rw [cardFactors_mul hp'.ne_zero hq'.ne_zero,cardFactors_apply_prime hp',
      cardFactors_apply_prime hq']
  exact ⟨⟨fun _ hn => (hf _ hn).1,fun n hn => (hf n hn).2.1⟩,fun n hn => (hf n hn).2.2⟩

theorem cuts_lower (h : Region A Z) (hi : i ∈ range 24) :
    0.999999 * A * ((67/6000-0.000000001)*log A) ≤
      ∑ p ∈ cuts A i, log p * ∑ q ∈ lastP A p, log q := by
  have hb := edge_bounds hi
  have ha := h.apos
  have hu := (h.nice.band (edge i) (edge (i+1)) (by linarith [hb.1])
    (by rw [edge_step];linarith) (by linarith [hb.2])).1
  rw [show edge (i+1) - edge i = 67/6000 by rw [edge_step];ring] at hu
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 0.999999 * A)).trans ?_
  rw [bandSum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp',_,hl⟩ := first_bounds h hi hp
  have ht := last_sum h hp'.pos (by linarith [h.nice.pos])
  exact (le_of_eq (show 0.999999 * A * (log p / p) =
    log p * (0.999999 * (A / p)) by ring)).trans
    (mul_le_mul_of_nonneg_left ht (log_nonneg (by exact_mod_cast hp'.pos)))

theorem cuts_upper (h : Region A Z) (hi : i ∈ range 24) :
    (quota i:ℝ) * (∑ p ∈ cuts A i, log p * ∑ q ∈ lastP A p, log q) ≤
      ((semi A i).card:ℝ) * (1000 * (tall (log A))^2) := by
  have hp0 : ∀ p ∈ cuts A i, p.Prime := fun _ hp => (mem_band.mp hp).1
  rw [semi,card_lift hp0 (fun _ hp _ hq => ordered_two h hi hp hq),mul_sum,sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [mul_sum,mul_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hp',_,hu⟩ := mem_band.mp hp
  obtain ⟨hq',hm⟩ := mem_last hp'.pos hq
  have hm' := (h.nice.log_mem h.apos hm).2
  rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr hp'.pos).ne'
    (Nat.cast_pos.mpr hq'.pos).ne'] at hm'
  have ht := edge_bounds hi
  have hd : 0 ≤ edge (i+1) := by rw [edge_step];linarith [ht.1]
  have he : log A ≤ tall (log A) := by unfold tall;linarith [h.nice.pos]
  have hw := pair_log_bound (log_nonneg (by exact_mod_cast hp'.pos))
    (h.nice.pos.le.trans he) hm' (hu.trans (mul_le_mul_of_nonneg_left he hd)) ht.2
  rw [← mul_assoc]
  calc
    _ = (quota i:ℝ) * (log p * log q) := by ring
    _ ≤ (quota i:ℝ) * (edge (i+1) * (1-edge (i+1)) * tall (log A)^2) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (quota_bound hi) (sq_nonneg _)

theorem semi_count (h : Region A Z) (hi : i ∈ range 24) :
    0.000011166 * (quota i:ℝ) * A ≤ ((semi A i).card:ℝ) * log A := by
  have hh := (mul_le_mul_of_nonneg_left (cuts_lower h hi)
    (Nat.cast_nonneg (quota i) : (0:ℝ) ≤ _)).trans (cuts_upper h hi)
  apply (mul_le_mul_iff_left₀ h.nice.pos).mp
  have hn := mul_nonneg (mul_nonneg (Nat.cast_nonneg (quota i) : (0:ℝ) ≤ _) h.apos.le)
    h.nice.pos.le
  unfold tall at hh
  linarith only [hh,hn]

theorem second_layer (h : Region A Z) : Layer A Z 2 (second A) :=
  layer_union fun _ hi => (secondary h hi).1

theorem second_count (h : Region A Z) : 1.188 * A ≤ ((second A).card:ℝ) * log A := by
  have he : Monotone edge := by
    intro i j hij
    unfold edge
    gcongr
  have hc := by_first h.nice.pos.le he (m := 24) (S := semi A)
    (fun _ hi => (secondary h hi).2)
  have ht := sum_le_sum (fun i hi => semi_count h hi)
  rw [← sum_mul,← mul_sum,← Nat.cast_sum,sum_quota,← sum_mul,← hc] at ht
  push_cast at ht
  unfold second
  linarith only [ht,h.apos]

end HD03.Box
end
end
