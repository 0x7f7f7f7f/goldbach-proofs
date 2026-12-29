import Conjectures.Goldbach.CosetBdhCalibration
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovMaximal

/- The row sieve and weighted progression estimates are adapted from TS03
   by gfhdhytghd. The frequency reduction uses Goldbach.CosetBdhCalibration. -/
namespace TwoSieve
open Finset
noncomputable section

def τ (n: ℕ): ℝ := n.divisors.card

theorem tau_nn (n: ℕ) : 0 ≤ τ n := by unfold τ; positivity

theorem tau_mul (a b: ℕ) : τ (a*b) ≤ τ a*τ b := by
  by_cases ha : a = 0
  · simp [ha,τ]
  by_cases hb : b = 0
  · simp [hb,τ]
  have inc : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1*p.2) := by
    intro d hd
    obtain ⟨x,y,hx,hy,e⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
    exact mem_image.mpr ⟨(x,y),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hx,ha⟩,Nat.mem_divisors.mpr ⟨hy,hb⟩⟩,e.symm⟩
  have h := (card_le_card inc).trans card_image_le
  rw [card_product] at h
  unfold τ
  exact_mod_cast h

def wt (k n: ℕ) := τ n^k/(n:ℝ)

theorem wt_nn (k n: ℕ) : 0 ≤ wt k n :=
  div_nonneg (pow_nonneg (tau_nn _) _) (Nat.cast_nonneg _)

theorem wt_step (k n: ℕ) : wt (k+1) n ≤ ∑ d ∈ n.divisors, wt k d*wt k (n/d) := by
  calc
    _ = ∑ _d ∈ n.divisors, wt k n := by
      rw [sum_const,nsmul_eq_mul,wt,wt,pow_succ',mul_div_assoc]; rfl
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      have e := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      have h := tau_mul d (n/d)
      rw [e] at h
      rw [wt,wt,wt,div_mul_div_comm,← Nat.cast_mul,e,← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nn n) h _) (Nat.cast_nonneg n)

theorem wt_bound (k n: ℕ) :
    (∑ i ∈ Icc 1 n, wt k i) ≤ (1+Real.log n)^(2^k: ℕ) := by
  induction k with
  | zero =>
    have h := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at h
    simpa [wt] using h
  | succ k ih =>
    let S := (Icc 1 n).sigma (fun i => i.divisors)
    let f := fun p : Σ _ : ℕ, ℕ => (p.2,p.1/p.2)
    have mf (p) (h : p ∈ S) :
        f p ∈ Icc 1 n ×ˢ Icc 1 n ∧ p.2*(p.1/p.2) = p.1 := by
      obtain ⟨hi,hd⟩ := mem_sigma.mp h
      obtain ⟨hp,hp'⟩ := mem_Icc.mp hi
      have hh := (Nat.mem_divisors.mp hd).1
      have hl := Nat.le_of_dvd hp hh
      have hk := Nat.pos_of_dvd_of_pos hh hp
      exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hl.trans hp'⟩,
        mem_Icc.mpr ⟨Nat.div_pos hl hk,(Nat.div_le_self ..).trans hp'⟩⟩,Nat.mul_div_cancel' hh⟩
    calc
      _ ≤ ∑ i ∈ Icc 1 n, ∑ d ∈ i.divisors, wt k d*wt k (i/d) :=
        sum_le_sum fun i _ => wt_step k i
      _ = ∑ p ∈ S.image f, wt k p.1*wt k p.2 := by
        rw [sum_image]
        · exact (sum_sigma' _ _ _)
        intro p hp q hq e
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        have eq : p.1 = q.1 := by
          rw [← (mf p hp).2,← (mf q hq).2]
          exact congrArg₂ (·*·) e1 e2
        exact Sigma.ext eq (heq_of_eq e1)
      _ ≤ ∑ p ∈ Icc 1 n ×ˢ Icc 1 n, wt k p.1*wt k p.2 := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact image_subset_iff.mpr fun p hp => (mf p hp).1
        · exact fun _ _ _ => mul_nonneg (wt_nn ..) (wt_nn ..)
      _ = (∑ i ∈ Icc 1 n, wt k i)^2 := by rw [sum_product,sq,sum_mul_sum]
      _ ≤ _ := by
        rw [pow_succ (2:ℕ),pow_mul]
        exact pow_le_pow_left₀ (sum_nonneg fun i _ => wt_nn k i) ih _
end
end TwoSieve
namespace TwoSieve
noncomputable section
open Finset

def pr (s: Finset ℕ) := ∏ p ∈ s, p
def sg (s: Finset ℕ): ℝ := (-1)^s.card
def primes (s: Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p

theorem primes.mono {s t: Finset ℕ} (hs : primes s) (ht : t ⊆ s) : primes t :=
  fun p hp => hs p (ht hp)

theorem primes.pos {s: Finset ℕ} (hs : primes s) : 0 < pr s :=
  prod_pos fun p hp => (hs p hp).pos

theorem primes.det {s: Finset ℕ} (hs : primes s) : (pr s).primeFactors = s :=
  Nat.primeFactors_prod hs

theorem pr_dvd {s t: Finset ℕ} (ht : t ⊆ s) : pr t ∣ pr s :=
  prod_dvd_prod_of_subset _ _ _ ht

theorem primes.rough {s: Finset ℕ} (hs : primes s) (x: ℕ) :
    x.Coprime (pr s) ↔ ∀ p ∈ s, ¬ p ∣ x := by
  rw [pr, Nat.coprime_prod_right_iff]
  exact forall_congr' fun p => forall_congr' fun hp =>
    Nat.coprime_comm.trans (hs p hp).coprime_iff_not_dvd

theorem primes.all {s: Finset ℕ} (hs : primes s) (x: ℕ) :
    pr s ∣ x ↔ ∀ p ∈ s, p ∣ x := by
  refine ⟨fun h p hp => dvd_trans (dvd_prod_of_mem (fun n: ℕ => n) hp) h,fun h => ?_⟩
  induction s using Finset.induction_on with
  | empty => simp [pr]
  | @insert a s ha ih =>
    have hsub := hs.mono (subset_insert a s)
    have cop : a.Coprime (pr s) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes (hs a (mem_insert_self ..)) (hsub q hq)).mpr
        (fun e => ha (e.symm ▸ hq))
    rw [pr,prod_insert ha]
    exact cop.mul_dvd_of_dvd_of_dvd (h a (mem_insert_self ..))
      (ih hsub (fun p hp => h p (mem_insert_of_mem hp)))

theorem abs_sg (s: Finset ℕ) : |sg s| = 1 := by simp [sg]

theorem primes.density {s: Finset ℕ} (hs : primes s) :
    (∑ t ∈ s.powerset, sg t/pr t) = (pr s).totient/(pr s:ℝ) := by
  have e : ((pr s).totient: ℝ) = (pr s: ℝ)*∏ p ∈ s, (1 - (p:ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) (Nat.totient_eq_mul_prod_factors (pr s))
    rw [hs.det] at h
    push_cast at h
    exact h
  rw [e,mul_div_cancel_left₀ _ (by exact_mod_cast hs.pos.ne')]
  simp_rw [sub_eq_add_neg]
  rw [prod_one_add]
  refine sum_congr rfl fun t _ => ?_
  rw [sg,pr,Nat.cast_prod,div_eq_mul_inv,prod_neg,prod_inv_distrib]

def rho (m: ℕ): ℝ := m/(m.totient: ℝ)
def away (s: Finset ℕ) (m: ℕ) := s.filter fun p => ¬ p ∣ m

theorem away_sub (s: Finset ℕ) (m: ℕ) : away s m ⊆ s := filter_subset _ _

theorem primes.copAway {s: Finset ℕ} (hs : primes s) (m: ℕ) :
    m.Coprime (pr (away s m)) := by
  have hp := hs.mono (away_sub s m)
  exact (hp.rough m).mpr fun _ h => (mem_filter.mp h).2

theorem rho_pos {m : ℕ} (hm : 0 < m) : 0 < rho m := by
  have : 0 < m.totient := Nat.totient_pos.mpr hm
  unfold rho
  positivity

theorem rho_stable {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) :
    rho (m*d) = rho m := by
  have hp := Nat.pos_of_dvd_of_pos hd hm
  unfold rho
  rw [mul_comm, Nat.totient_mul_of_dvd hd, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ (by positivity)]

theorem primes.splitRho {s: Finset ℕ} (hs : primes s) {m : ℕ} (hm : 0 < m) :
    rho (pr s*m) = rho m*rho (pr (away s m)) := by
  let u := away s m
  let v := s.filter fun p => p ∣ m
  have hu := hs.mono (away_sub s m)
  have hv : primes v := hs.mono (filter_subset _ _)
  have hv' := (hv.all m).mpr fun p h => (mem_filter.mp h).2
  have e : pr s*m = m*pr u*pr v := by
    have he : pr v*pr u = pr s := prod_filter_mul_prod_filter_not s (fun p => p ∣ m) _
    rw [← he]
    ring
  rw [e,rho_stable (Nat.mul_pos hm hu.pos) (dvd_mul_of_dvd_left hv' _)]
  unfold rho
  rw [Nat.totient_mul (hs.copAway m),Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

theorem primes.correct {s: Finset ℕ} (hs : primes s) {m : ℕ} (hm : 0 < m) (X: ℝ) :
    rho (pr s*m)*(∑ t ∈ (away s m).powerset, sg t*(X/((m:ℝ)*pr t))) =
      X/(m.totient:ℝ) := by
  have hu := hs.mono (away_sub s m)
  have ht := Nat.totient_pos.mpr hu.pos
  have h := hu.density
  have eq : (∑ t ∈ (away s m).powerset, sg t*(X/((m:ℝ)*pr t))) =
      X/(m:ℝ)*((pr (away s m)).totient/(pr (away s m):ℝ)) := by
    rw [← h,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq,hs.splitRho hm]
  have hp := hu.pos
  have hm' := Nat.totient_pos.mpr hm
  unfold rho
  field_simp
end
end TwoSieve

namespace TwoSieve
open Finset
noncomputable section

def ap (N m a: ℕ) := (Icc 1 N).filter (fun p => Nat.ModEq m p a)

theorem ap_card (N m a: ℕ) (hm : 0 < m) :
    |((ap N m a).card:ℝ) - (N:ℝ)/m| ≤ 1 := by
  have hu : (ap N m a).card ≤ N/m+1 := by
    rw [← card_range (N/m+1)]
    refine card_le_card_of_injOn (fun p => p/m) ?_ ?_
    · intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp
        (mem_filter.mp hp).1).2))
    · intro p hp q hq eq
      exact (Nat.ext_div_modEq_iff m _ _).mpr
        ⟨eq, (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm⟩
  obtain ⟨r,hr,hr',he⟩ : ∃ r, 1 ≤ r ∧ r ≤ m ∧ Nat.ModEq m r a := by
    by_cases e : a % m = 0
    · exact ⟨m,hm,le_rfl,by simp [Nat.ModEq,e]⟩
    · exact ⟨a % m, Nat.pos_of_ne_zero e,(Nat.mod_lt a hm).le,by simp [Nat.ModEq]⟩
  have hl : N/m ≤ (ap N m a).card := by
    rw [← card_range (N/m)]
    refine card_le_card_of_injOn (fun k => m*k+r) ?_ ?_
    · intro k hk
      have h := Nat.mul_le_mul_left m (mem_range.mp hk)
      rw [Nat.mul_succ] at h
      have h' := Nat.mul_div_le N m
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega,by dsimp only; omega⟩,?_⟩
      exact (Nat.ModEq.modulus_mul_add ..).trans he
    · intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel e)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  constructor
  · rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hm']
    have h : N < m*(N/m+1) := by rw [Nat.mul_succ]; have h0 := Nat.mod_add_div N m; have h1 := Nat.mod_lt N hm; omega
    rw [sub_neg_eq_add]
    exact_mod_cast (h.le.trans (Nat.mul_le_mul_left m (Nat.succ_le_succ hl))).trans_eq (mul_comm ..)
  · have e : (↑(N/m:ℕ):ℝ) ≤ (N:ℝ)/m := by
      rw [le_div_iff₀ hm']
      exact_mod_cast Nat.div_mul_le_self N m
    have u : ((ap N m a).card:ℝ) ≤ (↑(N/m:ℕ):ℝ)+1 := by exact_mod_cast hu
    linarith
end
noncomputable section

theorem congr_away {s: Finset ℕ} (hs : primes s) {m x : ℕ} (hx : x.Coprime m) :
    x.Coprime (pr s) ↔ x.Coprime (pr (away s m)) := by
  refine ⟨fun h => h.of_dvd_right (pr_dvd (away_sub s m)), ?_⟩
  rw [hs.rough, (hs.mono (away_sub s m)).rough]
  intro h p hp hpx
  exact h p (mem_filter.mpr ⟨hp,fun hpm =>
    (hs p hp).not_dvd_one (hx.gcd_eq_one ▸ Nat.dvd_gcd hpx hpm)⟩) hpx

theorem ap_crt (N m a d: ℕ) (hd : m.Coprime d) :
    ((ap N m a).filter (fun p => d ∣ p)) = ap N (m*d) (Nat.chineseRemainder hd a 0) := by
  ext p
  simp only [ap,mem_filter,← Nat.modEq_zero_iff_dvd, and_assoc]
  refine and_congr_right fun _ => ⟨fun h => Nat.chineseRemainder_modEq_unique hd h.1 h.2, ?_⟩
  intro h
  obtain ⟨ha,hb⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hd).mpr h
  exact ⟨ha.trans (Nat.chineseRemainder hd a 0).property.1,
    hb.trans (Nat.chineseRemainder hd a 0).property.2⟩


variable {s: Finset ℕ} {B Y : ℝ}
def light (s: Finset ℕ) (B: ℝ) := s.powerset.filter fun t => (pr t:ℝ) ≤ B
def rim (s: Finset ℕ) (B Y: ℝ) :=
  s.powerset.filter fun t => B < (pr t:ℝ) ∧ (pr t:ℝ) ≤ B*Y
lemma monoL (t: Finset ℕ) (h : t ⊆ s) (B: ℝ) : light t B ⊆ light s B :=
  filter_subset_filter _ (powerset_mono.mpr h)
set_option maxHeartbeats 1600000 in
lemma truncIE (hs : primes s) (hB : 1 ≤ B) (hy : ∀ p ∈ s, (p:ℝ) ≤ Y) (x: ℕ) :
    |(if x.Coprime (pr s) then (1:ℝ) else 0) -
      ∑ t ∈ light s B, if pr t ∣ x then sg t else 0| ≤
      ∑ t ∈ rim s B Y, if pr t ∣ x then (1:ℝ) else 0 := by
  let f := fun t => if (pr t:ℝ) ≤ B then (if pr t ∣ x then sg t else 0) else 0
  let g := fun t => if B < (pr t:ℝ) ∧ (pr t:ℝ) ≤ B*Y then
    (if pr t ∣ x then (1:ℝ) else 0) else 0
  rw [light,rim,sum_filter,sum_filter]
  simp only [hs.rough]
  change |(if ∀ p ∈ s, ¬p ∣ x then (1:ℝ) else 0) - ∑ t ∈ s.powerset, f t| ≤
    ∑ t ∈ s.powerset, g t
  have nn (t) : 0 ≤ g t := by unfold g; split_ifs <;> norm_num
  split
  next h =>
    have ee : (∑ t ∈ s.powerset, f t) = 1 := by
      rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
      · simp [f,pr,sg,hB]
      intro t ht ne
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr ne
      have hu : ¬ pr t ∣ x := fun hd => h p (mem_powerset.mp ht hp)
        (((hs.mono (mem_powerset.mp ht)).all x).mp hd p hp)
      simp [f,hu]
    rw [ee,sub_self,abs_zero]
    exact sum_nonneg fun _ _ => nn _
  next h =>
    push Not at h
    obtain ⟨p,hp,hx⟩ := h
    have splitS (v: Finset ℕ → ℝ) :
        (∑ t ∈ s.powerset, v t) = (∑ t ∈ (s.erase p).powerset, v t) +
        ∑ t ∈ (s.erase p).powerset, v (insert p t) := by
      simpa only [insert_erase hp] using sum_powerset_insert (notMem_erase p s) v
    rw [zero_sub,abs_neg,splitS f,splitS g,← sum_add_distrib,← sum_add_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun t ht => ?_)
    have ht' := mem_powerset.mp ht
    have hn : p ∉ t := fun hh => notMem_erase _ _ (ht' hh)
    have e : pr (insert p t) = p*pr t := prod_insert hn
    have em : pr (insert p t) ∣ x ↔ pr t ∣ x := by
      have ps := hs.mono (show insert p t ⊆ s from insert_subset_iff.mpr
        ⟨hp,ht'.trans (erase_subset ..)⟩)
      rw [ps.all,(hs.mono (ht'.trans (erase_subset ..))).all]
      simp [hx]
    have es : sg (insert p t) = -sg t := by simp [sg,card_insert_of_notMem hn,pow_succ]
    have lo : (pr t:ℝ) ≤ pr (insert p t) := by
      rw [e,Nat.cast_mul]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (hs p hp).one_le)
    refine le_add_of_nonneg_of_le (nn t) ?_
    by_cases ht0 : pr t ∣ x
    · by_cases he : (pr t:ℝ) ≤ B
      · by_cases hi : (pr (insert p t):ℝ) ≤ B
        · simpa only [f,ite_eq_left he,ite_eq_left hi,ite_eq_left ht0,ite_eq_left (em.mpr ht0),es,add_neg_cancel,
            abs_zero] using nn (insert p t)
        have hi' : (pr (insert p t):ℝ) ≤ B*Y := by
          rw [e,Nat.cast_mul,mul_comm]
          exact mul_le_mul he (hy p hp) (by positivity) (by linarith)
        simp only [f,g,ite_eq_left he,ite_eq_right hi,ite_eq_left ht0,ite_eq_left (em.mpr ht0),add_zero,abs_sg,
          ite_eq_left (And.intro (lt_of_not_ge hi) hi'),le_refl]
      · have hi := fun h' => he (lo.trans h')
        simp only [f,ite_eq_right he,ite_eq_right hi,add_zero,abs_zero]
        exact nn _
    · simp only [f,em,ite_eq_right ht0,ite_self,add_zero,abs_zero]
      exact nn _

set_option maxHeartbeats 1600000 in
lemma truncSum {α : Type} (J: Finset α) (r : α → ℕ) (f : α → ℝ) (hs : primes s)
    (hB : 1 ≤ B) (hy : ∀ p ∈ s, (p:ℝ) ≤ Y) :
    |(∑ i ∈ J.filter (fun i => (r i).Coprime (pr s)), f i) -
      ∑ t ∈ light s B, sg t*∑ i ∈ J.filter (fun i => pr t ∣ r i), f i| ≤
      ∑ t ∈ rim s B Y, ∑ i ∈ J.filter (fun i => pr t ∣ r i), |f i| := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm (s:=light s B),sum_comm (s:=rim s B Y),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  have h := mul_le_mul_of_nonneg_right (truncIE hs hB hy (r i)) (abs_nonneg (f i))
  rw [← abs_mul,sub_mul] at h
  simpa only [sum_mul,ite_mul,mul_ite,zero_mul,mul_zero,one_mul] using h

lemma sparse (hs : primes s) (V: Finset (Finset ℕ)) (h : V ⊆ light s B)
    (hb : 0 ≤ B) : (V.card:ℝ) ≤ B := by
  have inc (t) (ht : t ∈ V) := mem_filter.mp (h ht)
  refine (Nat.cast_le.mpr (card_le_card_of_injOn pr (t:=Icc 1 ⌊B⌋₊) ?_ ?_)).trans ?_
  · exact fun t ht => mem_Icc.mpr ⟨(hs.mono (mem_powerset.mp (inc t ht).1)).pos,
      Nat.le_floor (inc t ht).2⟩
  · exact fun t ht u hu e => (hs.mono (mem_powerset.mp (inc t ht).1)).det.symm.trans
      ((congrArg Nat.primeFactors e).trans (hs.mono (mem_powerset.mp (inc u hu).1)).det)
  · rw [Nat.card_Icc,Nat.add_sub_cancel]; exact Nat.floor_le hb


structure Sift (s: Finset ℕ) (B Y: ℝ) : Prop where
  hs : primes s
  hy : ∀ p ∈ s, (p:ℝ) ≤ Y
  h1 : 1 ≤ Y
  hb : Y ≤ B
  ht : ∀ u ⊆ s, (∑ t ∈ u.powerset with ¬ (pr t:ℝ) ≤ B, (1:ℝ)/pr t) ≤ 1/Y^8

lemma Sift.rimCost (z : Sift s B Y) {u: Finset ℕ} (hu : u ⊆ s) {X : ℝ} (hx : 0 ≤ X) :
    (∑ t ∈ rim u B Y, (X/pr t+1)) ≤ X/Y^8+B^2 := by
  have hB := z.h1.trans z.hb
  have hY := z.h1
  have hc : rim u B Y ⊆ light u (B*Y) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  have sub : rim u B Y ⊆ u.powerset.filter (fun t => ¬ (pr t:ℝ) ≤ B) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,not_le.mpr (mem_filter.mp h).2.1⟩
  have h := (sum_le_sum_of_subset_of_nonneg sub
    (fun t _ _ => show (0:ℝ) ≤ 1/pr t by positivity)).trans (z.ht _ hu)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  refine add_le_add ?_ ((sparse (z.hs.mono hu) _ hc (by positivity)).trans ?_)
  · simpa only [mul_sum,mul_one_div] using mul_le_mul_of_nonneg_left h hx
  · rw [sq]; exact mul_le_mul_of_nonneg_left z.hb (by positivity)

set_option maxHeartbeats 1600000 in
lemma rough_ap {x : ℝ} (z : Sift s B Y) (N m a: ℕ) (hm : 0 < m) (ha : a.Coprime m)
    (hn : (N:ℝ) ≤ x) :
    |rho (pr s*m)*(((ap N m a).filter (fun p => p.Coprime (pr s))).card:ℝ) -
      N/(m.totient:ℝ)| ≤ rho (pr s*m)*(2*(x/m/Y^8+B^2)) := by
  let u := away s m
  have hs := z.hs
  have hu := hs.mono (away_sub s m)
  have hB := z.h1.trans z.hb
  let c := fun t: Finset ℕ => (((ap N m a).filter (fun p => pr t ∣ p)).card:ℝ)
  let f := fun t: Finset ℕ => (N:ℝ)/(m* (pr t:ℝ))
  have step (t) (ht : t ∈ u.powerset) : |c t - f t| ≤ 1 := by
    have ht' := (hs.copAway m).of_dvd_right (pr_dvd (mem_powerset.mp ht))
    have hpos := (hu.mono (mem_powerset.mp ht)).pos
    unfold c f
    rw [ap_crt _ _ _ _ ht',← Nat.cast_mul]
    exact ap_card _ _ _ (Nat.mul_pos hm hpos)
  have ee : (ap N m a).filter (fun p => p.Coprime (pr s)) =
      (ap N m a).filter (fun p => p.Coprime (pr u)) := by
    refine filter_congr fun p hp => congr_away hs ?_
    rw [Nat.Coprime, ((mem_filter.mp hp).2).gcd_eq]
    exact ha
  have h1 := truncSum (ap N m a) id (fun _ => (1:ℝ)) hu hB
    (fun p hp => z.hy p (away_sub _ _ hp))
  simp only [id_eq,abs_one,sum_const,nsmul_eq_mul,mul_one] at h1
  have h2 : (∑ t ∈ rim u B Y, c t) ≤ (N:ℝ)/m/Y^8+B^2 := by
    refine le_trans (sum_le_sum ?_) (z.rimCost (away_sub s m) (by positivity))
    intro t ht
    rw [show (N:ℝ)/m/pr t = (N:ℝ)/(m*(pr t:ℝ)) by ring]
    have h := (abs_le.mp (step t (mem_filter.mp ht).1)).2
    unfold f at h
    linarith
  have h3 : |(∑ t ∈ light u B, sg t*c t) - ∑ t ∈ light u B, sg t*f t| ≤ B^2 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans ?_)
    · intro t ht
      rw [← mul_sub,abs_mul,abs_sg,one_mul]
      exact step t (mem_filter.mp ht).1
    · rw [sum_const,nsmul_eq_mul,mul_one]
      exact (sparse hu _ (Subset.refl _) (by positivity)).trans (by nlinarith)
  have h4 : |(∑ t ∈ light u B, sg t*f t) - ∑ t ∈ u.powerset, sg t*f t| ≤
      (N:ℝ)/m/Y^8 := by
    unfold light
    rw [← sum_filter_add_sum_filter_not u.powerset (fun t => (pr t:ℝ) ≤ B),
      sub_add_cancel_left,abs_neg]
    refine (abs_sum_le_sum_abs ..).trans ?_
    have hh := mul_le_mul_of_nonneg_left (z.ht _ (away_sub s m)) (by positivity : 0 ≤ (N:ℝ)/m)
    simp only [mul_sum,mul_one_div] at hh
    refine le_trans (sum_le_sum ?_) hh
    intro t _
    rw [abs_mul,abs_sg,one_mul,abs_of_nonneg (by unfold f; positivity : 0 ≤ f t)]
    unfold f
    exact le_of_eq (by ring)
  rw [ee,← hs.correct hm N, ← mul_sub,abs_mul,abs_of_pos (rho_pos (Nat.mul_pos hs.pos hm))]
  refine mul_le_mul_of_nonneg_left ?_ (rho_pos (Nat.mul_pos hs.pos hm)).le
  have h5 := (abs_sub_le _ _ _).trans (add_le_add (h1.trans h2) ((abs_sub_le _ _ _).trans
    (add_le_add h3 h4)))
  have h6 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hn
    (Nat.cast_nonneg m)) (by positivity : 0 ≤ Y^8)
  refine h5.trans ?_
  linarith only [h6]
end
end TwoSieve
namespace TwoSieve
open Finset LixiangAnalyticNumberTheory.PrimeDistribution
noncomputable section

def F (p: ℕ): ℝ := if p.Prime then Real.log p else 0

def Ae (x: ℝ) (q: ℕ) := maximalPsiAPError x q+((Real.log 4+4)*3)*Real.sqrt x
def Cr (x L: ℝ) (q: ℕ) := (L+τ q)*(x/q)+L
def E (x L: ℝ) (q: ℕ) := min (Ae x q) (Cr x L q)

theorem rho_le_tau (q: ℕ) (hq : 0 < q) : rho q ≤ τ q := by
  have ht := Nat.totient_pos.mpr hq
  have h : q ≤ q.divisors.card*q.totient := by
    calc
      _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _d ∈ q.divisors, q.totient :=
        sum_le_sum fun d hd => Nat.le_of_dvd ht (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
      _ = _ := by simp
  rw [rho,div_le_iff₀ (by positivity),τ]
  exact_mod_cast h

theorem F_bound (p: ℕ) {L : ℝ} (hl : 0 ≤ L) (h : Real.log p ≤ L) : |F p| ≤ L := by
  unfold F
  split
  · next hp =>
    rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))]
    exact h
  · simpa using hl

theorem E_nn {x L : ℝ} {m : ℕ} (hx : 0 ≤ x) (hl : 0 ≤ L) (hm : 0 < m) :
    0 ≤ E x L m := by
  have hp := (maxPsiAPError_nonneg x m).trans (maxPsiAPError_le_maximalPsiAPError hx le_rfl hm)
  have ht := tau_nn m
  unfold E Ae Cr
  positivity

theorem thetaAP_ap (N m a: ℕ) :
    (∑ p ∈ ap N m a, F p) = thetaAP N m a := by
  unfold F ap thetaAP
  rw [← sum_filter,filter_filter,Nat.floor_natCast]
  simp only [and_comm]

theorem error_ap {x L : ℝ} {N m a : ℕ} (hn : (N:ℝ) ≤ x)
    (hL : Real.log x ≤ L) (hl : 0 ≤ L) (hm : 0 < m) (ha : a.Coprime m) :
    |(∑ p ∈ ap N m a, F p) - N/(m.totient:ℝ)| ≤ E x L m := by
  refine le_min ?_ ?_
  · rw [thetaAP_ap]
    exact abs_thetaAP_sub_le_maximalPsiAPError (by positivity) hn hm ha
  have hx := le_trans (Nat.cast_nonneg N) hn
  have hm' : (0:ℝ) < m := by positivity
  have u : ((ap N m a).card:ℝ) ≤ x/m+1 := by
    have h := (abs_le.mp (ap_card N m a hm)).2
    linarith [div_le_div_of_nonneg_right hn hm'.le]
  have e : (N:ℝ)/m.totient ≤ τ m*(x/m) := by
    calc
      _ ≤ x/m.totient := div_le_div_of_nonneg_right hn (by positivity)
      _ = rho m*(x/m) := by rw [rho]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (rho_le_tau m hm) (by positivity)
  have b : |∑ p ∈ ap N m a, F p| ≤ (x/m+1)*L := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => L) ?_).trans ?_)
    · intro p hp
      have hh := mem_Icc.mp (mem_filter.mp hp).1
      exact F_bound p hl ((Real.log_le_log (by exact_mod_cast hh.1) ((Nat.cast_le.mpr hh.2).trans hn)).trans hL)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right u hl
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ N/(m.totient:ℝ)),Cr]
  linarith
end
end TwoSieve

namespace TwoSieve
open Finset GoldbachMajorArc GoldbachBDH
noncomputable section

def den (q a: ℕ) := q/a.gcd q
def coeff (t q r a: ℕ) :=
  (star (diff t q a)*phase ((r:ℝ)*(a/(q:ℝ)))).re
def block (t r d: ℕ) := ∑ b ∈ num d, coeff t d r b
def project (t q r: ℕ) (w: ℕ → ℝ) :=
  ∑ a ∈ range q, w (den q a)*coeff t q r a

lemma scaled {q d b : ℕ} (hq : 0 < q) (hd : d ∈ q.divisors) (hb : b ∈ num d) :
    den q (b*(q/d)) = d ∧ ∀ t, diff t q (b*(q/d)) = diff t d b := by
  have hdq := Nat.dvd_of_mem_divisors hd
  have e := Nat.mul_div_cancel' hdq
  have hk := Nat.div_pos (Nat.le_of_dvd hq hdq) (Nat.pos_of_mem_divisors hd)
  constructor
  · have ec : (b*(q/d)).gcd q = q/d := by
      conv_lhs => rhs; rw [← e]
      rw [Nat.gcd_mul_right,(mem_filter.mp hb).2.gcd_eq_one,one_mul]
    rw [den,ec,Nat.div_div_self hdq hq.ne']
  · intro t
    have h := freq_reduce t d b (q/d) (Nat.pos_of_mem_divisors hd) hk
    rwa [e] at h

lemma reduced (t q r: ℕ) (w: ℕ → ℝ) (hq : 0 < q) :
    project t q r w = ∑ d ∈ q.divisors, w d*block t r d := by
  rw [project, all_frequencies q hq]
  refine sum_congr rfl fun d hd => ?_
  rw [block,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨e,h⟩ := scaled hq hd hb
  have hdq := Nat.dvd_of_mem_divisors hd
  have hd0 := Nat.pos_of_mem_divisors hd
  have hk := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
  have ed : (↑(b*(q/d)):ℝ)/q = (b:ℝ)/d := by
    rw [Nat.cast_mul,div_eq_div_iff (by positivity) (by positivity),mul_assoc,
      ← Nat.cast_mul,Nat.div_mul_cancel hdq]
  rw [e,coeff,h,ed]
  rfl

lemma orth (q r k: ℕ) (hq : 0 < q) (hk : k < q) :
    (∑ a ∈ range q, star (phase ((k:ℝ)*(a/(q:ℝ)))) *
      phase ((r:ℝ)*(a/(q:ℝ)))) = if k = r % q then (q:ℂ) else 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  let ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  have em : (r : ZMod q) = k ↔ k = r % q := by
    constructor
    · intro h
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hk] using (congrArg ZMod.val h).symm
    · intro h
      rw [h]
      simp
  calc
    _ = ∑ a : ZMod q, ψ (a*(r - (k : ZMod q))) := by
      apply sum_bij (fun (a: ℕ) _ => (a : ZMod q))
      · intros; exact mem_univ _
      · intro i hi j hj h
        simpa [ZMod.val_natCast_of_lt (mem_range.mp hi),
          ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val h
      · intro j _
        exact ⟨j.val,mem_range.mpr j.val_lt,ZMod.natCast_zmod_val _⟩
      · intro i _
        rw [phase_residue,phase_residue,Complex.star_def,← AddChar.map_neg_eq_conj,
          ← AddChar.map_add_eq_mul]
        unfold ψ
        congr 1
        ring
    _ = _ := by
      rw [AddChar.sum_mulShift _ (show ψ.IsPrimitive from ZMod.isPrimitive_stdAddChar q),
        ZMod.card]
      simp only [sub_eq_zero,em]
      split <;> simp

set_option maxHeartbeats 1600000 in
lemma inversion (t q r: ℕ) (hq : 0 < q) :
    project t q r (fun _ => 1) = (q:ℝ)*dev t q (r % q) := by
  have h : (∑ a ∈ range q, star (diff t q a)*phase ((r:ℝ)*(a/(q:ℝ)))) =
      (q:ℂ)*(dev t q (r % q): ℂ) := by
    simp_rw [transform t q _ hq, star_sum, sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ k ∈ range q, (dev t q k:ℂ)*(if k = r % q then (q:ℂ) else 0) := by
        refine sum_congr rfl fun k hk => ?_
        rw [← orth q r k hq (mem_range.mp hk),mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [star_mul,Complex.star_def,Complex.conj_ofReal]
        ring
      _ = _ := by simp [mul_ite,Nat.mod_lt r hq,mul_comm]
  simpa [project,coeff,Complex.re_sum] using congrArg Complex.re h

def apdev (t r q: ℕ) := (q:ℝ)*dev t q (r % q)

lemma unstack (t r d: ℕ) (hd : 0 < d) :
    block t r d = ∑ e ∈ d.divisors,
       (ArithmeticFunction.moebius (d/e):ℝ)*apdev t r e := by
  have hh : ∀ q > 0, ∑ j ∈ q.divisors, block t r j = apdev t r q := by
    intro q hq
    have e := inversion t q r hq
    rw [reduced t q r _ hq] at e
    simpa [apdev] using e
  have h := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hh d hd
  rw [← h, Nat.sum_divisorsAntidiagonal' (fun i j => (ArithmeticFunction.moebius i:ℝ)*apdev t r j)]

def mask (R d: ℕ): ℝ := if R < d then 1 else 0
def tailVal (t R q r: ℕ) := |project t q r (mask R)|/(q:ℝ)

set_option maxHeartbeats 1600000 in
lemma tail_variance (t R q: ℕ) (hq : 0 < q) :
    (∑ r ∈ range q, (tailVal t R q r)^2) ≤
      (∑ d ∈ q.divisors, mask R d*freqEnergy t d)/(q:ℝ) := by
  let f := fun a => (mask R (den q a):ℂ)*star (diff t q a)
  have h (r) : project t q r (mask R) =
      (∑ a ∈ range q, f a*phase ((r:ℝ)*a/q)).re := by
    rw [Complex.re_sum,project]
    refine sum_congr rfl fun a _ => ?_
    simp only [f,coeff,mul_assoc,Complex.re_ofReal_mul,mul_div_assoc]
  have e : (∑ a ∈ range q, ‖f a‖^2) =
      ∑ d ∈ q.divisors, mask R d*freqEnergy t d := by
    rw [all_frequencies q hq]
    refine sum_congr rfl fun d hd => ?_
    rw [freqEnergy,mul_sum]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨he,hdiff⟩ := scaled hq hd hb
    simp only [f,he,hdiff,mask]
    split <;> simp
  simp only [tailVal,h,div_pow,← sum_div]
  refine (div_le_div_of_nonneg_right
    (sum_le_sum fun r _ => pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
    (by positivity : (0:ℝ) ≤ (q:ℝ)^2)).trans ?_
  change (∑ r ∈ range q, ‖∑ a ∈ range q, f a *
    Complex.exp (((2*Real.pi*((r:ℝ)*a/q):ℝ):ℂ)*Complex.I)‖^2)/(q:ℝ)^2 ≤ _
  rw [GoldbachBDH.parseval q f,e]
  apply le_of_eq
  field_simp

lemma sum_div_cost (Q: ℕ) (k: ℕ) (f: ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ q ∈ Icc 1 Q, wt k q*∑ d ∈ q.divisors, f d) ≤
      (∑ d ∈ Icc 1 Q, wt k d*f d)*∑ j ∈ Icc 1 Q, wt k j := by
  let S := (Icc 1 Q).sigma Nat.divisors
  let g := fun p : Σ _ : ℕ, ℕ => (p.2,p.1/p.2)
  have aux (p) (h : p ∈ S) : g p ∈ Icc 1 Q ×ˢ Icc 1 Q ∧ p.2*(p.1/p.2) = p.1 := by
    obtain ⟨hi,hd⟩ := mem_sigma.mp h
    obtain ⟨hp,hp'⟩ := mem_Icc.mp hi
    have hh := (Nat.mem_divisors.mp hd).1
    have hl := Nat.le_of_dvd hp hh
    have hk := Nat.pos_of_dvd_of_pos hh hp
    exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hl.trans hp'⟩,
      mem_Icc.mpr ⟨Nat.div_pos hl hk,(Nat.div_le_self ..).trans hp'⟩⟩,Nat.mul_div_cancel' hh⟩
  rw [sum_mul_sum]
  simp only [mul_sum]
  rw [sum_sigma',← sum_product']
  refine sum_le_sum_of_injOn g ?_ (image_subset_iff.mpr fun p hp => (aux p hp).1) ?_ ?_
  · intro p hp q hq e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    have eq : p.1 = q.1 := by
      rw [← (aux p hp).2,← (aux q hq).2]
      exact congrArg₂ (·*·) e1 e2
    exact Sigma.ext eq (heq_of_eq e1)
  · intro p hp
    change wt k p.1*f p.2 ≤ wt k p.2*f p.2*wt k (p.1/p.2)
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (hf _)
    unfold wt
    rw [div_mul_div_comm,← Nat.cast_mul,(aux p hp).2,← mul_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (tau_nn _) ((congrArg τ (aux p hp).2.symm).le.trans (tau_mul ..)) _

  · exact fun p _ _ => mul_nonneg (mul_nonneg (wt_nn ..) (hf _)) (wt_nn ..)

def lowCost (x L: ℝ) (R q: ℕ) := wt 1 q *
   ∑ d ∈ q.divisors, if d ≤ R then d*E x L d else 0

lemma dev_eq (t r q: ℕ) (hr : r.Coprime q) :
    dev t q (r % q) = (∑ p ∈ ap t q r, F p) - t/(q.totient:ℝ) := by
  have hc : (r % q).Coprime q := by
    rw [Nat.Coprime, ← Nat.gcd_rec q r, Nat.gcd_comm]
    exact hr
  rw [dev,ite_eq_left hc,classMass]
  apply congrArg (· - (t:ℝ)/q.totient)
  refine (sum_subset (f:=primeWeight) (s₁ := ap t q r) (s₂ := (range (t+1)).filter (fun k => k % q = r % q)) ?_ ?_).symm
  · simp only [ap,subset_iff,mem_filter,mem_range,Nat.ModEq]
    grind
  · intro p hp hn
    have h : p = 0 := by
      simp only [ap,mem_filter,mem_range,Nat.ModEq] at hp hn
      grind
    simp [h,primeWeight]

set_option maxHeartbeats 1600000 in
lemma dev_le {x L : ℝ} {t r q : ℕ} (R: ℕ) (ht : (t:ℝ) ≤ x)
    (hx : 0 ≤ x) (hl : 0 ≤ L) (hxL : Real.log x ≤ L) (hq : 0 < q) (hr : r.Coprime q) :
    |dev t q (r % q)| ≤ lowCost x L R q+tailVal t R q r := by
  let f := fun d: ℕ => if d ≤ R then d*E x L d else 0
  let U := ∑ d ∈ q.divisors, f d
  have hnn (e) (he : e ∈ q.divisors) : 0 ≤ f e := by
    have := E_nn hx hl (Nat.pos_of_mem_divisors he)
    dsimp [f]
    split <;> positivity
  have hu : 0 ≤ U := sum_nonneg hnn
  have step (d) (hd : d ∈ q.divisors) :
      |block t r d - mask R d*block t r d| ≤ U := by
    by_cases h : R < d
    · simpa [mask,h] using hu
    rw [mask, ite_eq_right h,zero_mul,sub_zero,unstack t r d (Nat.pos_of_mem_divisors hd)]
    have sub : d.divisors ⊆ q.divisors := fun e he => Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors he).trans (Nat.dvd_of_mem_divisors hd),hq.ne'⟩
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=f) ?_).trans
      (sum_le_sum_of_subset_of_nonneg sub fun i hi _ => hnn i hi))
    intro e he
    have hc := hr.of_dvd_right (Nat.dvd_of_mem_divisors (sub he))
    have he' : e ≤ R := (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd)
      (Nat.dvd_of_mem_divisors he)).trans (not_lt.mp h)
    rw [abs_mul,apdev,dev_eq _ _ _ hc,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) e)]
    refine (mul_le_of_le_one_left (by positivity) ?_).trans ?_
    · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d/e)
    · simpa only [f,ite_eq_left he'] using mul_le_mul_of_nonneg_left
        (error_ap ht hxL hl (Nat.pos_of_mem_divisors he) hc) (Nat.cast_nonneg (α:=ℝ) e)
  have hdiff : |project t q r (fun _ => 1) - project t q r (mask R)| ≤ τ q*U := by
    rw [reduced _ _ _ _ hq,reduced _ _ _ _ hq,← sum_sub_distrib]
    simp only [one_mul]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum step).trans_eq (by simp [τ]))
  have ha := (abs_sub_le (project t q r (fun _ => 1)) (project t q r (mask R)) 0)
  rw [sub_zero,sub_zero] at ha
  have hh := ha.trans (add_le_add hdiff le_rfl)
  rw [inversion _ _ _ hq,abs_mul,abs_of_pos (by positivity : (0:ℝ)<q)] at hh
  change _ ≤ (τ q)^1/q*U+|project t q r (mask R)|/(q:ℝ)
  rw [pow_one,div_mul_eq_mul_div,← add_div,le_div_iff₀ (by positivity),mul_comm]
  exact hh
end
noncomputable section

def clean (N m a: ℕ) (s: Finset ℕ) :=
  (ap N m a).filter (fun p => p.Coprime (pr s))

def slice (u v m a: ℕ) (s: Finset ℕ) :=
  (clean v m a s).filter (fun p => u < p)

theorem ap_mono (u v m a: ℕ) (h : u ≤ v) : ap u m a ⊆ ap v m a :=
  fun _ hp => mem_filter.mpr ⟨Icc_subset_Icc_right h (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

theorem slice_card (u v m a: ℕ) (s: Finset ℕ) (h : u ≤ v) :
    ((slice u v m a s).card:ℝ) = ((clean v m a s).card:ℝ) - ((clean u m a s).card:ℝ) := by
  have e : slice u v m a s = clean v m a s \ clean u m a s := by
    ext p
    simp only [slice,clean,ap,mem_sdiff,mem_filter,mem_Icc]
    grind
  have sub : clean u m a s ⊆ clean v m a s :=
    fun _ hp => mem_filter.mpr ⟨ap_mono _ _ _ _ h (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  rw [e,card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]

theorem slice_sum {u v m a : ℕ} {s: Finset ℕ} (hs : primes s) (h : u ≤ v)
    (cut : ∀ p ∈ s, p ≤ u) :
    ∑ p ∈ slice u v m a s, F p = (∑ p ∈ ap v m a, F p) - ∑ p ∈ ap u m a, F p := by
  rw [← sum_sdiff_eq_sub (ap_mono _ _ _ _ h)]
  refine sum_subset ?_ ?_
  · intro p hp
    simp only [slice,clean,ap,mem_sdiff,mem_filter,mem_Icc] at hp ⊢
    grind
  · intro p hp hnot
    unfold F
    apply ite_eq_right
    intro hpr
    obtain ⟨hv,hu⟩ := mem_sdiff.mp hp
    have hpu : u < p := by
      simp only [ap,mem_filter,mem_Icc] at hv hu
      grind
    apply hnot
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,(hs.rough p).mpr ?_⟩,hpu⟩
    intro q hq hqp
    exact (hpr.eq_one_or_self_of_dvd q hqp).elim (hs q hq).ne_one
      (fun e => hpu.not_ge (e ▸ cut q hq))
end
noncomputable section

theorem tau_one {d : ℕ} (hd : 0 < d) : 1 ≤ τ d := by
  unfold τ
  exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hd.ne'⟩⟩)

theorem tau_mono {a b : ℕ} (h : a ∣ b) (hb : 0 < b) : τ a ≤ τ b := by
  unfold τ
  exact Nat.cast_le.mpr (card_le_card (fun _ hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans h,hb.ne'⟩))
end
noncomputable section

def base (L: ℝ) := Real.exp ((L-1)/600)
def cap (L: ℝ) := ⌊base L^201⌋₊
def threshold (L: ℝ) := (base L^14)^14
lemma threshold_eq (L: ℝ) : threshold L = base L^196 := by rw [threshold,← pow_mul]
def small (L: ℝ) := ⌊base L^196⌋₊
def step (L: ℝ) := ⌈base L^396⌉₊
def index (L: ℝ) := Finset.range (⌊base L^54⌋₊+1)
def energy (L: ℝ) (q r: ℕ) := ∑ j ∈ index L, (tailVal (j*step L) (small L) q r)^2
def hits (L: ℝ) (q A N: ℕ) :=
  (range q).filter fun r => q ≤ cap L ∧ threshold L < (q:ℝ) ∧ r.Coprime q ∧ Nat.ModEq q (A*r) N
def fine (L: ℝ) (q A N: ℕ) := ∑ r ∈ hits L q A N, energy L q r
def loss (L: ℝ) (q A N: ℕ) := base L^190+fine L q A N/base L^190
def cheap (x L: ℝ) (q: ℕ) :=
  min (E x L q) (if q ≤ cap L then lowCost x L (small L) q+4*L*step L*wt 1 q else E x L q)
lemma bp (L: ℝ) : 0 < base L := Real.exp_pos _
lemma en (L: ℝ) (q r: ℕ) : 0 ≤ energy L q r := sum_nonneg fun _ _ => sq_nonneg _
lemma fnn (L: ℝ) (q A N: ℕ) : 0 ≤ fine L q A N := sum_nonneg fun _ _ => en ..
lemma lnn (L: ℝ) (q A N: ℕ) : 0 ≤ loss L q A N := by
  have hp := bp L
  have := fnn L q A N
  unfold loss
  positivity
lemma cheap_nn {x L : ℝ} {q : ℕ} (hx : 0 ≤ x) (hl : 0 ≤ L) (hq : 0 < q) :
    0 ≤ cheap x L q := by
  refine le_min (E_nn hx hl hq) ?_
  split
  · refine add_nonneg (mul_nonneg (wt_nn ..) (sum_nonneg fun d hd => ?_))
      (mul_nonneg (by positivity) (wt_nn ..))
    split
    · exact mul_nonneg (by positivity) (E_nn hx hl (Nat.pos_of_mem_divisors hd))
    · exact le_rfl
  · exact E_nn hx hl hq

set_option maxHeartbeats 1600000 in
lemma grid_cost {x L : ℝ} {t q r A N : ℕ} (hm : Nat.ModEq q (A*r) N) (ht : (t:ℝ) ≤ x)
    (hu : x ≤ base L^450) (hxL : Real.log x ≤ L) (hl : 1 ≤ L)
    (hb : 1 ≤ base L) (hq : 0 < q) (hr : r.Coprime q) :
    |(∑ p ∈ ap t q r, F p) - t/(q.totient:ℝ)| ≤ cheap x L q+loss L q A N := by
  have hl0 : 0 ≤ L := by linarith
  have hx := (Nat.cast_nonneg t).trans ht
  have h := (error_ap ht hxL hl0 hq hr).trans (le_add_of_nonneg_right (lnn L q A N))
  rw [← sub_le_iff_le_add,cheap]
  refine le_min (sub_le_iff_le_add.mpr h) ?_
  rw [sub_le_iff_le_add]
  split
  case isFalse => exact h
  next hq' =>
    let j := t/step L
    let u := j*step L
    have hst : base L^396 ≤ (step L:ℝ) := Nat.le_ceil _
    have hp := bp L
    have hst0 : (0:ℝ) < step L := lt_of_lt_of_le (by positivity) hst
    have hj : j ∈ index L := by
      refine mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
      refine Nat.cast_div_le.trans ((div_le_iff₀ hst0).mpr ?_)
      exact (ht.trans hu).trans ((pow_add (base L) 54 396).le.trans
        (mul_le_mul_of_nonneg_left hst (by positivity)))
    have hqs : (q:ℝ) ≤ step L := ((Nat.le_floor_iff
      (by positivity : 0 ≤ base L^201)).mp hq').trans
        ((pow_le_pow_right₀ hb (by decide : 201 ≤ 396)).trans hst)
    have hut : u ≤ t := Nat.div_mul_le_self t _
    have hu' : (t:ℝ) ≤ u+(step L:ℝ) := by
      have hv := Nat.mod_add_div t (step L)
      have hv' := Nat.mod_lt t (show 0 < step L by exact_mod_cast hst0)
      rw [mul_comm] at hv
      exact_mod_cast (show t ≤ u+step L by unfold u j; omega)
    have hsub : ap u q r ⊆ ap t q r := ap_mono _ _ _ _ hut
    have hcnt : ((ap t q r \ ap u q r).card:ℝ) ≤ 3*(step L/(q:ℝ)) := by
      rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
      have ca := (abs_le.mp (ap_card t q r hq)).2
      have cb := (abs_le.mp (ap_card u q r hq)).1
      have ed := div_le_div_of_nonneg_right hu' (Nat.cast_nonneg (α:=ℝ) q)
      rw [add_div] at ed
      linarith only [ca,cb,ed,(one_le_div (by positivity : (0:ℝ)<q)).mpr hqs]
    have htau := tau_one hq
    have aa : |(∑ p ∈ ap t q r, F p) - ∑ p ∈ ap u q r, F p| ≤ 3*(step L/(q:ℝ))*L := by
      rw [← sum_sdiff_eq_sub hsub]
      refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => L) ?_).trans ?_)
      · intro p hh
        have hv := mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hh).1).1
        exact F_bound p hl0 ((Real.log_le_log (by exact_mod_cast hv.1)
          ((Nat.cast_le.mpr hv.2).trans ht)).trans hxL)
      · rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcnt hl0
    have bb : |(t:ℝ)/q.totient - (u:ℝ)/q.totient| ≤ τ q*(step L/(q:ℝ)) := by
      rw [← sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hut)) (by positivity))]
      refine (div_le_div_of_nonneg_right (show (t:ℝ)-u ≤ step L by linarith) (by positivity)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (rho_le_tau q hq) (by positivity))
      rw [rho]
      exact le_of_eq (by field_simp)
    have cc := dev_le (small L) ((Nat.cast_le.mpr hut).trans ht) hx hl0 hxL hq hr
    rw [dev_eq _ _ _ hr] at cc
    have dd : tailVal u (small L) q r ≤ loss L q A N := by
      have ee : tailVal u (small L) q r = tailVal u (small L) q (r % q) := by
        let : NeZero q := ⟨hq.ne'⟩
        simp [tailVal,project,coeff,GoldbachBDH.phase_residue]
      rw [ee, loss]
      by_cases sm : threshold L < (q:ℝ)
      case neg =>
        have hs : q ≤ small L := Nat.le_floor ((not_lt.mp sm).trans_eq (threshold_eq L))
        have ez : project u q (r % q) (mask (small L)) = 0 := by
          rw [reduced _ _ _ _ hq]
          refine sum_eq_zero fun d hd => ?_
          simp [mask,not_lt.mpr ((Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd)).trans hs)]
        rw [tailVal,ez,abs_zero,zero_div]
        have := fnn L q A N
        positivity
      have hi : r % q ∈ hits L q A N := by
        refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hq),hq',sm,?_,?_⟩
        · rw [Nat.Coprime, ← Nat.gcd_rec q r,Nat.gcd_comm]
          exact hr
        · exact ((show Nat.ModEq q (r % q) r from Nat.mod_mod _ _).mul_left A).trans hm
      have hh : (tailVal u (small L) q (r % q))^2 ≤ fine L q A N :=
        (single_le_sum (f:=fun i => tailVal (i*step L) (small L) q (r % q)^2)
          (fun _ _ => sq_nonneg _) hj).trans (single_le_sum (f:=energy L q) (fun _ _ => en ..) hi)
      generalize tailVal u (small L) q (r % q) = y at *
      rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
      nlinarith only [hh,sq_nonneg (y-base L^190),sq_nonneg y,sq_nonneg (base L^190)]
    have bound := abs_sub_le ((∑ p ∈ ap t q r, F p) - t/(q.totient:ℝ))
      ((∑ p ∈ ap u q r, F p) - u/(q.totient:ℝ)) 0
    rw [sub_zero,sub_zero,sub_sub_sub_comm] at bound
    have e1 := bound.trans (add_le_add ((abs_sub ..).trans (add_le_add aa bb))
      (cc.trans (add_le_add le_rfl dd)))
    have ee := mul_le_mul_of_nonneg_left
      (show 3*L+τ q ≤ 4*L*τ q by nlinarith only [hl,htau]) (by positivity : 0 ≤ (step L:ℝ)/q)
    rw [wt,pow_one]
    simp only [div_eq_mul_inv] at e1 ee ⊢
    linarith only [e1,ee]
end
end TwoSieve

namespace TwoSieve
open Finset GoldbachBDH Real
noncomputable section

variable {L : ℝ}

lemma rounded (x: ℝ) (h : 0 ≤ x) : (↑⌈x⌉₊:ℝ) ≤ x+1 :=
  (Nat.ceil_lt_add_one (a:=x) h).le
lemma masked_bound (X: ℝ) (hX : 0 < X) (d: ℕ) (v: ℝ) (hv : 0 ≤ v) :
    wt 0 d*(mask ⌊X⌋₊ d*v) ≤ v/X := by
  rw [wt,pow_zero,one_div,inv_mul_eq_div,mask]
  split
  next hd =>
    rw [one_mul]
    exact div_le_div_of_nonneg_left hv hX (Nat.lt_of_floor_lt (a:=X) hd).le
  · rw [zero_mul,zero_div]
    exact div_nonneg hv hX.le

lemma large_index (h : 100 ≤ base L) :
    (step L:ℝ) ≤ base L^397 ∧ ((index L).card:ℝ) ≤ base L^55 := by
  have h1 : 1 ≤ base L := by linarith
  constructor
  · unfold step
    refine (rounded (base L^396) (by positivity)).trans ?_
    rw [pow_succ (base L) 396]
    linarith only [one_le_pow₀ h1 (n:=396),mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ base L^396)]
  · rw [index,card_range,Nat.cast_add,Nat.cast_one]
    refine (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ base L^54)) 1).trans ?_
    rw [pow_succ (base L) 54]
    linarith only [one_le_pow₀ h1 (n:=54),mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ base L^54)]

set_option maxHeartbeats 1600000 in
lemma freq_bound (h : 100 ≤ base L) (hL : L ≤ base L)
    (hc : 1+Real.log (cap L) ≤ L) (t: ℕ) (ht : 1+(t:ℝ) ≤ base L^452)
    (ht' : Real.log t ≤ L) :
    (∑ d ∈ Icc 1 (cap L), freqEnergy t d) ≤ base L^910 := by
  have hp := bp L
  have hb : 1 ≤ base L := by linarith
  have hq : 0 < cap L := Nat.le_floor (by simpa using one_le_pow₀ hb (n:=201))
  have hq' : (cap L:ℝ) ≤ base L^201 := Nat.floor_le (by positivity)
  have htx : (t:ℝ) ≤ base L^452 := by linarith
  have hw : weightEnergy t ≤ base L^454 := by
    by_cases ht0 : t = 0
    · simp [ht0,weightEnergy,GoldbachMajorArc.primeWeight]; positivity
    refine (energy_bound t (by omega)).trans ?_
    have ht1 : 1 ≤ (t:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht0
    have h4 : Real.log 4 ≤ base L := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    calc
      _ ≤ base L*base L^452*base L :=
        mul_le_mul (mul_le_mul h4 htx (by positivity) hp.le) (ht'.trans hL)
          (Real.log_nonneg ht1) (by positivity)
      _ = _ := by ring
  have hcap : (t:ℝ)+1+(cap L:ℝ)^2 ≤ 2*base L^452 := by
    have e := pow_le_pow_left₀ (Nat.cast_nonneg _) hq' 2
    rw [← pow_mul] at e
    linarith only [ht,e.trans (pow_le_pow_right₀ hb (by decide : 201*2 ≤ 452))]
  have hlo : 0 ≤ 1+Real.log (cap L) := by
    linarith [Real.log_nonneg (show (1:ℝ) ≤ cap L by exact_mod_cast hq)]
  calc
    _ ≤ ∑ d ∈ Icc 1 (cap L), (2*spectrum t d+2*(t:ℝ)^2*(1/(d.totient:ℝ))) := by
      refine sum_le_sum fun d hd => ?_
      simpa only [mul_one_div] using high_frequency t d (mem_Icc.mp hd).1
    _ ≤ 2*(2*base L^452*base L^454)+2*(base L^452)^2*(base L)^2 := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      have hspec := (bounded_spectrum t _ hq).trans
        (mul_le_mul hcap hw (show 0 ≤ weightEnergy t from sum_nonneg fun _ _ => sq_nonneg _)
          (by positivity))
      have hi := (GoldbachEstermann.sum_inv_totient_le (cap L)).trans
        (pow_le_pow_left₀ hlo (hc.trans hL) 2)
      exact add_le_add (mul_le_mul_of_nonneg_left hspec (by norm_num)) (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) htx 2) (by norm_num))
        hi (sum_nonneg fun _ _ => by positivity) (by positivity))
    _ ≤ _ := by
      have e := pow_le_pow_right₀ hb (by decide : 907 ≤ 910)
      refine le_trans ?_ e
      refine le_trans (le_of_eq (show _ = 6*base L^906 by ring)) ?_
      rw [pow_succ' (base L) 906]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

set_option maxHeartbeats 1600000 in
lemma high_bound (h : 100 ≤ base L) (hL : L ≤ base L) (hc : 1+Real.log (cap L) ≤ L)
    (ht : ∀ j ∈ index L, Real.log (j*step L: ℕ) ≤ L) :
    (∑ q ∈ Icc 1 (cap L), ∑ r ∈ range q, energy L q r) ≤ base L^770 := by
  have hp := bp L
  have hb : 1 ≤ base L := by linarith
  have hi := large_index h
  have hj (j: ℕ) (hj : j ∈ index L) :
      1+(↑(j*step L):ℝ) ≤ base L^452 := by
    have hj' := (Nat.le_floor_iff (by positivity : 0 ≤ base L^54)).mp
      (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [Nat.cast_mul]
    have hh := mul_le_mul hj' hi.1 (by positivity) (by positivity)
    rw [← pow_add] at hh
    have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ base L^451)
    rw [← pow_succ,show 451+1=452 by decide] at h2
    rw [show 54+397=451 by decide] at hh
    linarith only [hh,h2,one_le_pow₀ hb (n:=451)]
  have aux (j: ℕ) (hm : j ∈ index L) :
      (∑ q ∈ Icc 1 (cap L), ∑ r ∈ range q, (tailVal (j*step L) (small L) q r)^2) ≤
        base L^715 := by
    let t := j*step L
    let f := fun d => mask (small L) d*freqEnergy t d
    have nn (d) : 0 ≤ freqEnergy t d := sum_nonneg fun _ _ => sq_nonneg _
    have hf (d) : 0 ≤ f d := by
      dsimp [f,mask]
      split <;> simp [nn]
    have hc' : (∑ d ∈ Icc 1 (cap L), wt 0 d*f d) ≤ base L^714 := by
      calc
        _ ≤ ∑ d ∈ Icc 1 (cap L), freqEnergy t d/base L^196 := by
          refine sum_le_sum fun d _ => ?_
          exact masked_bound (base L^196) (by positivity) d _ (nn d)
        _ ≤ _ := by
          rw [← sum_div,div_le_iff₀ (by positivity),← pow_add]
          exact freq_bound h hL hc _ (hj j hm) (ht j hm)
    calc
      _ ≤ ∑ q ∈ Icc 1 (cap L), wt 0 q*∑ d ∈ q.divisors, f d := by
        refine sum_le_sum fun q hq => ?_
        rw [wt,pow_zero,one_div,inv_mul_eq_div]
        exact tail_variance _ _ _ (mem_Icc.mp hq).1
      _ ≤ _ := by
        refine (sum_div_cost _ _ _ hf).trans ?_
        have he := wt_bound 0 (cap L)
        simp only [pow_zero,pow_one] at he
        exact (mul_le_mul hc' (he.trans (hc.trans hL)) (sum_nonneg fun _ _ => wt_nn ..)
          (by positivity)).trans_eq (pow_succ _ 714).symm
  unfold energy
  conv_lhs =>
    arg 2
    ext q
    rw [sum_comm]
  rw [sum_comm]
  refine (sum_le_sum aux).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hi.2 (by positivity)).trans_eq (pow_add _ 55 715).symm
end
noncomputable section

def winY (L: ℝ) := Real.exp (L^((1:ℝ)/10))
lemma yPos (L: ℝ) : 0 < winY L := Real.exp_pos _
theorem slice_bound {x L : ℝ} {A N : ℕ} {u v m a : ℕ} {s: Finset ℕ} (hs : primes s) (h : u ≤ v)
    (cut : ∀ p ∈ s, p ≤ u) (hv : (v:ℝ) ≤ x)
    (hL : Real.log x ≤ L) (_hl : 0 ≤ L) (hm : 0 < m) (ha : a.Coprime m)
    (hu : x ≤ base L^450) (hl1 : 1 ≤ L) (hb : 1 ≤ base L) (he : Nat.ModEq m (A*a) N)
    (sz : Sift s (base L) (winY L)) :
    |∑ p ∈ slice u v m a s, (F p - rho (pr s*m))| ≤
      2*(cheap x L m+loss L m A N)+2*rho (pr s*m)*(2*(x/m/(winY L)^8+base L^2)) := by
  have diff (t: ℕ) (ht : t ≤ v) :
      |(∑ p ∈ ap t m a, F p) - ((clean t m a s).card:ℝ)*rho (pr s*m)| ≤
          cheap x L m+loss L m A N+rho (pr s*m)*(2*(x/m/(winY L)^8+base L^2)) := by
    rw [mul_comm]
    have f := grid_cost he ((Nat.cast_le.mpr ht).trans hv) hu hL hl1 hb hm ha
    have g := rough_ap sz t m a hm ha ((Nat.cast_le.mpr ht).trans hv)
    rw [abs_sub_comm] at g
    exact (abs_sub_le _ _ _).trans (add_le_add f g)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,slice_card _ _ _ _ _ h,slice_sum hs h cut]
  have b := (abs_sub ..).trans (add_le_add (diff v le_rfl) (diff u h))
  convert b using 1
  · congr 1
    ring
  · ring
end
end TwoSieve
namespace TwoSieve
open Finset
noncomputable section

def row (n m a b: ℕ) (s: Finset ℕ): Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun z =>
    a*z.1+b*z.2 = n ∧ m < a*z.1 ∧ m < b*z.2 ∧ z.1 ≠ z.2 ∧
      n < z.1^2 ∧ n < z.2^2 ∧ z.1.Coprime (pr s)

def lo (n m a: ℕ) := max (m/a) n.sqrt
def hi (n m a b: ℕ) := (n - max (m+1) (b*(n.sqrt+1)))/a

theorem high {n m a b p : ℕ} (ha : 0 < a) (hp : 0 < p) :
    p ≤ hi n m a b ↔ a*p+max (m+1) (b*(n.sqrt+1)) ≤ n := by
  rw [hi,Nat.le_div_iff_mul_le ha,mul_comm p]
  have := Nat.mul_pos ha hp
  omega

theorem low {n m a p : ℕ} (ha : 0 < a) :
    lo n m a < p ↔ m < a*p ∧ n < p^2 := by
  rw [lo,max_lt_iff,Nat.div_lt_iff_lt_mul ha,mul_comm p,Nat.sqrt_lt']

variable {n m a b p q d g A w N : ℕ} {s: Finset ℕ}

theorem row_mem (ha : 0 < a) (hb : 0 < b) :
    (p,q) ∈ row n m a b s ↔
       a*p+b*q = n ∧ 0 < p ∧ lo n m a < p ∧ p ≤ hi n m a b ∧
       p.Coprime (pr s) ∧ (a+b)*p ≠ n := by
  have hbq : b*(n.sqrt+1) ≤ b*q ↔ n < q^2 := by
    rw [mul_le_mul_iff_right₀ hb,Nat.succ_le_iff,Nat.sqrt_lt']
  have he (h : a*p+b*q = n) : (a+b)*p ≠ n ↔ p ≠ q := by
    rw [add_mul,← h,ne_eq,Nat.add_left_cancel_iff,Nat.mul_right_inj hb.ne']
  have hp' := Nat.le_mul_of_pos_left p ha
  have hq' := Nat.le_mul_of_pos_left q hb
  simp only [row,mem_filter,mem_product,mem_Icc]
  constructor
  · rintro ⟨⟨⟨hp,_⟩,_⟩,e,h1,h2,ne,h3,h4,hc⟩
    exact ⟨e,hp,(low ha).mpr ⟨h1,h3⟩,(high ha hp).mpr
      ((Nat.add_le_add_left (max_le h2 (hbq.mpr h4)) _).trans_eq e),hc,(he e).mpr ne⟩
  · rintro ⟨e,hp,h1,h2,hc,ne⟩
    obtain ⟨h3,h4⟩ := (low ha).mp h1
    have h5 := (high ha hp).mp h2
    have h6 := h5.trans_eq e.symm
    rw [Nat.add_le_add_iff_left,max_le_iff] at h6
    have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) ((mul_le_mul_iff_right₀ hb).mp h6.2)
    exact ⟨⟨⟨hp,by omega⟩,⟨hq,by omega⟩⟩,e,h3,h6.1,(he e).mp ne,h4,hbq.mp h6.2,hc⟩

structure Factors (a b n g A w N: ℕ) : Prop where
  hg : 0 < g
  hA : 0 < A
  hw : 0 < w
  ea : g*A = a
  eb : g*w = b
  en : g*N = n
  cp : A.Coprime w

namespace Factors
variable (z : Factors a b n g A w N)
include z
theorem apos : 0 < a := z.ea ▸ Nat.mul_pos z.hg z.hA
theorem bpos : 0 < b := z.eb ▸ Nat.mul_pos z.hg z.hw

theorem equation : a*p+b*q = n ↔ A*p+w*q = N := by
  rw [← z.ea,← z.eb,← z.en,mul_assoc,mul_assoc,← mul_add,Nat.mul_right_inj z.hg.ne']

theorem rem (he : a*p+b*q = n) (hd : d ∣ q) : Nat.ModEq (w*d) (A*p) N := by
  rw [← (z.equation).mp he,Nat.modEq_iff_dvd' (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  exact Nat.mul_dvd_mul_left _ hd

theorem recover (hle : a*p ≤ n) (hr : Nat.ModEq (w*d) (A*p) N) :
    ∃ q, a*p+b*q=n ∧ d ∣ q := by
  rw [← z.ea,← z.en,mul_assoc,mul_le_mul_iff_right₀ z.hg] at hle
  obtain ⟨t,h⟩ := (Nat.modEq_iff_exists_eq_add hle).mp hr
  exact ⟨d*t,z.equation.mpr (by rw [h,mul_assoc]),dvd_mul_right ..⟩

end Factors
end
end TwoSieve
namespace TwoSieve
open Finset
noncomputable section
variable {n m a b p q d g A w N : ℕ} {s: Finset ℕ}

def part (n m a b: ℕ) (s: Finset ℕ) (d: ℕ) :=
  (row n m a b s).filter fun z => d ∣ z.2

namespace Factors
variable (z : Factors a b n g A w N)
include z

theorem fiber (h0 : (p,q) ∈ part n m a b s d) (hd : A.Coprime d) (f: ℕ → ℝ) :
    (∑ v ∈ part n m a b s d, f v.1) =
     ∑ r ∈ (slice (lo n m a) (hi n m a b) (w*d) p s).filter (fun r => (a+b)*r ≠ n), f r := by
  obtain ⟨hrow,hq⟩ := mem_filter.mp h0
  have hr := z.rem ((row_mem z.apos z.bpos).mp hrow).1 hq
  have cp := (Nat.coprime_mul_iff_right.mpr ⟨z.cp,hd⟩).symm
  refine sum_bij (fun v _ => v.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_filter.mp h
    obtain ⟨e,hx',l,u,hc,hne⟩ := (row_mem z.apos z.bpos).mp hx
    have he := Nat.ModEq.cancel_left_of_coprime cp ((z.rem e hy).trans hr.symm)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hx',u⟩,he⟩,hc⟩,l⟩,hne⟩
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' e
    change x = x' at e
    subst x'
    have h1 := ((row_mem z.apos z.bpos).mp (mem_filter.mp h).1).1
    have h2 := ((row_mem z.apos z.bpos).mp (mem_filter.mp h').1).1
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left z.bpos (Nat.add_left_cancel (h1.trans h2.symm)))
  · intro x hx
    simp only [slice,clean,ap,mem_filter,mem_Icc] at hx
    obtain ⟨⟨⟨⟨⟨hx,hx'⟩,he⟩,hc⟩,l⟩,hne⟩ := hx
    have hle := (Nat.le_add_right ..).trans ((high z.apos hx).mp hx')
    obtain ⟨y,e,hy⟩ := z.recover hle ((he.mul_left A).trans hr)
    exact ⟨(x,y),mem_filter.mpr ⟨(row_mem z.apos z.bpos).mpr ⟨e,hx,l,hx',hc,hne⟩,hy⟩,rfl⟩

theorem rcop (he : a*p+b*q=n) : p.Coprime w ↔ N.Coprime w := by
  have hr := z.rem he (one_dvd q)
  rw [mul_one] at hr
  rw [← show (A*p).Coprime w ↔ N.Coprime w by rw [Nat.Coprime,Nat.Coprime,hr.gcd_eq],
    Nat.coprime_mul_iff_left, and_iff_right z.cp]

theorem qcop {x y : ℕ} (e : a*p+b*q=n) (e' : a*x+b*y=n)
    (hy : y.Coprime (pr s)) (hs : primes s) :
    q.Coprime (pr s) ↔ q.Coprime (pr (away s A)) := by
  refine ⟨fun h => h.of_dvd_right (pr_dvd (away_sub _ _)),?_⟩
  rw [hs.rough,(hs.mono (away_sub s A)).rough]
  intro h r hr hd
  have hA : r ∣ A := by_contra fun hn => h r (mem_filter.mpr ⟨hr,hn⟩) hd
  have hn : r ∣ N := by
    rw [← z.equation.mp e]
    exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_right hd _)
  rw [← z.equation.mp e'] at hn
  have hwy := (Nat.dvd_add_right (dvd_mul_of_dvd_left hA x)).mp hn
  rcases (hs r hr).dvd_mul.mp hwy with hw|hh
  · exact (hs r hr).not_dvd_one (z.cp.gcd_eq_one ▸ Nat.dvd_gcd hA hw)
  exact (hs.rough y).mp hy r hr hh

end Factors
end
end TwoSieve
namespace TwoSieve
open Finset
noncomputable section

variable {n m a b p q d g A w N : ℕ} {s: Finset ℕ} {x L : ℝ}

def keep (n m a b: ℕ) (s: Finset ℕ) :=
  (row n m a b s).filter fun z => z.2.Coprime (pr s)


def offset (s: Finset ℕ) (x L: ℝ) (w d: ℕ) :=
  2*rho (pr s*w)*(2*(x/(↑(w*d):ℝ)/(winY L)^8+base L^2))+(L+rho (pr s*w))
def toll (s: Finset ℕ) (x L: ℝ) (w: ℕ) :=
  (x/w/(winY L)^8+base L^2)*(L+rho (pr s*w))

def bill (s: Finset ℕ) (x L: ℝ) (w: ℕ) :=
  (∑ t ∈ light s (base L), (2*cheap x L (w*pr t)+offset s x L w (pr t)))+toll s x L w

def extra (s: Finset ℕ) (L: ℝ) (w A N: ℕ) :=
  ∑ t ∈ light s (base L), 2*loss L (w*pr t) A N

theorem charge_nn (hs : primes s) (hx : 0 ≤ x) (hl : 0 ≤ L) (hw : 0 < w)
    {t: Finset ℕ} (ht : t ∈ s.powerset) :
    0 ≤ 2*cheap x L (w*pr t)+offset s x L w (pr t) := by
  have he := cheap_nn hx hl (Nat.mul_pos hw (hs.mono (mem_powerset.mp ht)).pos)
  have hr := rho_pos (Nat.mul_pos hs.pos hw)
  unfold offset
  positivity

theorem bill_nn (hs : primes s) (hx : 0 ≤ x) (hl : 0 ≤ L) (hw : 0 < w) :
    0 ≤ bill s x L w := by
  refine add_nonneg (sum_nonneg fun _ ht => charge_nn hs hx hl hw (mem_filter.mp ht).1) ?_
  have hr := rho_pos (Nat.mul_pos hs.pos hw)
  unfold toll
  positivity

theorem omit_point (V: Finset ℕ) (r: ℕ) (hr : 0 < r) (n: ℕ) (f: ℕ → ℝ) (B: ℝ)
    (hb : 0 ≤ B) (hf : ∀ p ∈ V, |f p| ≤ B) :
    |∑ p ∈ V.filter (fun p => r*p ≠ n), f p| ≤ |∑ p ∈ V, f p|+B := by
  let T := V.filter (fun p => r*p = n)
  have e : (∑ p ∈ V.filter (fun p => r*p ≠ n), f p) =
      (∑ p ∈ V, f p) - ∑ p ∈ T, f p := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact sum_filter_add_sum_filter_not V (fun p => r*p = n) f
  rw [e]
  refine (abs_sub ..).trans (add_le_add le_rfl ?_)
  by_cases h : T.Nonempty
  · obtain ⟨p,hp⟩ := h
    have et : T = {p} := eq_singleton_iff_unique_mem.mpr ⟨hp,fun q hq =>
      Nat.eq_of_mul_eq_mul_left hr ((mem_filter.mp hq).2.trans (mem_filter.mp hp).2.symm)⟩
    rw [et,sum_singleton]
    exact hf _ (mem_filter.mp hp).1
  · simp [not_nonempty_iff_eq_empty.mp h,hb]

structure Window (n m a: ℕ) (s: Finset ℕ) (x L: ℝ) : Prop where
  hs : primes s
  cut : ∀ p ∈ s, p ≤ lo n m a
  hx : 0 ≤ x
  hv : (↑(n/a:ℕ):ℝ) ≤ x
  hL : Real.log x ≤ L
  hl : 0 ≤ L
  hl1 : 1 ≤ L
  hu : x ≤ base L^450
  hb : 1 ≤ base L
  sz : Sift s (base L) (winY L)

namespace Factors
variable (z : Factors a b n g A w N)
include z

set_option maxHeartbeats 1600000 in
theorem part_cost (win : Window n m a s x L) (hc : N.Coprime w)
    (t: Finset ℕ) (ht : t ∈ (away s A).powerset) :
    |∑ v ∈ part n m a b s (pr t), (F v.1 - rho (pr s*w))| ≤
      2*cheap x L (w*pr t)+offset s x L w (pr t)+2*loss L (w*pr t) A N := by
  have hsub := (mem_powerset.mp ht).trans (away_sub s A)
  have hd := (win.hs.mono hsub).pos
  have had := (win.hs.copAway A).of_dvd_right (pr_dvd (mem_powerset.mp ht))
  by_cases e : (part n m a b s (pr t)).Nonempty
  · obtain ⟨⟨p,q⟩,hp⟩ := e
    obtain ⟨he,_,hlo,hhi,hpc,_⟩ := (row_mem z.apos z.bpos).mp (mem_filter.mp hp).1
    have hcp := Nat.coprime_mul_iff_right.mpr
      ⟨(z.rcop he).mpr hc,hpc.of_dvd_right (pr_dvd hsub)⟩
    have hub : (hi n m a b: ℝ) ≤ x :=
      (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.sub_le n _))).trans win.hv
    have rr : rho (pr s*(w*pr t)) = rho (pr s*w) := by
      rw [← mul_assoc,rho_stable (Nat.mul_pos win.hs.pos z.hw) (dvd_mul_of_dvd_left (pr_dvd hsub) _)]
    have est := slice_bound win.hs (hlo.le.trans hhi) win.cut hub win.hL win.hl (Nat.mul_pos z.hw hd) hcp
      win.hu win.hl1 win.hb (z.rem he (mem_filter.mp hp).2) win.sz
    rw [rr] at est
    have hr := rho_pos (Nat.mul_pos win.hs.pos z.hw)
    have hl := win.hl
    rw [z.fiber hp had (fun i => F i - rho (pr s*w)),offset,← add_assoc]
    refine (omit_point _ _ (Nat.add_pos_left z.apos b) _ _ (L+rho (pr s*w)) (by positivity) ?_).trans
      ((add_le_add est le_rfl).trans_eq (by ring))
    intro r h
    have hh := mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    refine (abs_sub ..).trans (add_le_add ?_ (abs_of_pos hr).le)
    exact F_bound _ hl ((Real.log_le_log (by exact_mod_cast hh.1) ((Nat.cast_le.mpr hh.2).trans hub)).trans win.hL)
  · rw [not_nonempty_iff_eq_empty.mp e,sum_empty,abs_zero]
    exact add_nonneg (charge_nn win.hs win.hx win.hl z.hw (mem_powerset.mpr hsub))
      (mul_nonneg (by norm_num) (lnn ..))

set_option maxHeartbeats 1600000 in
theorem one_side (win : Window n m a s x L) (hw : w ≤ n.sqrt) :
    |(∑ v ∈ keep n m a b s, F v.1) - (keep n m a b s).card *
      (if N.Coprime w then rho (pr s*w) else 0)| ≤ bill s x L w+extra s L w A N := by
  have nn : 0 ≤ bill s x L w+extra s L w A N := add_nonneg (bill_nn win.hs win.hx win.hl z.hw)
    (sum_nonneg fun _ _ => mul_nonneg (by norm_num) (lnn ..))
  by_cases hc : N.Coprime w
  case neg =>
    have hf : ∀ v ∈ keep n m a b s, F v.1 = 0 := by
      rintro ⟨p,q⟩ hp
      have hrow := (mem_filter.mp hp).1
      obtain ⟨he,_,hl,_⟩ := (row_mem z.apos z.bpos).mp hrow
      have hwp : w < p := hw.trans_lt ((le_max_right ..).trans_lt hl)
      apply ite_eq_right
      intro hprime
      exact hc ((z.rcop he).mp (hprime.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt z.hw hwp)))
    rw [sum_eq_zero hf,ite_eq_right hc,mul_zero,sub_zero,abs_zero]
    exact nn
  rw [ite_eq_left hc]
  by_cases e : (keep n m a b s).Nonempty
  case neg => simpa [not_nonempty_iff_eq_empty.mp e] using nn
  obtain ⟨⟨p,q⟩,hp⟩ := e
  obtain ⟨hr,hq⟩ := mem_filter.mp hp
  have he := ((row_mem z.apos z.bpos).mp hr).1
  let f := fun v: ℕ × ℕ => F v.1 - rho (pr s*w)
  have hk : keep n m a b s =
      (row n m a b s).filter (fun v => v.2.Coprime (pr (away s A))) := by
    refine filter_congr fun v hv => z.qcop ((row_mem z.apos z.bpos).mp hv).1 he hq win.hs
  have hh := truncSum (row n m a b s) Prod.snd f (win.hs.mono (away_sub s A)) win.hb
    (fun p hp => win.sz.hy p (away_sub s A hp))
  rw [← hk] at hh
  have upper : (hi n m a b: ℝ) ≤ x :=
    (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.sub_le n _))).trans win.hv
  have hr0 := rho_pos (Nat.mul_pos win.hs.pos z.hw)
  have hl := win.hl
  have hj : (∑ t ∈ rim (away s A) (base L) (winY L),
      ∑ v ∈ part n m a b s (pr t), |f v|) ≤ toll s x L w := by
    have hj' := mul_le_mul_of_nonneg_right (win.sz.rimCost (away_sub s A)
      (div_nonneg win.hx (Nat.cast_nonneg w))) (add_nonneg hl hr0.le)
    rw [sum_mul] at hj'
    refine le_trans (sum_le_sum ?_) hj'
    intro t ht
    have hst := mem_powerset.mp (mem_filter.mp ht).1
    have had := (win.hs.copAway A).of_dvd_right (pr_dvd hst)
    have hd := (win.hs.mono (hst.trans (away_sub s A))).pos
    by_cases e' : (part n m a b s (pr t)).Nonempty
    · obtain ⟨⟨i,j⟩,hij⟩ := e'
      have e1 : (∑ v ∈ part n m a b s (pr t), |f v|) =
          ∑ v ∈ part n m a b s (pr t), |F v.1-rho (pr s*w)| := rfl
      rw [e1,z.fiber hij had (fun k => |F k-rho (pr s*w)|)]
      refine le_trans ?_ (b := (∑ _k ∈ ap (hi n m a b) (w*pr t) i, (L+rho (pr s*w)))) ?_
      · refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
          (fun k h => (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1)
          (fun _ _ _ => add_nonneg hl hr0.le))
        intro k h
        have hki := mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1).1
        refine (abs_sub ..).trans (add_le_add ?_ (abs_of_pos hr0).le)
        exact F_bound k hl ((Real.log_le_log (by exact_mod_cast hki.1)
          ((Nat.cast_le.mpr hki.2).trans upper)).trans win.hL)
      · rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (add_nonneg hl hr0.le)
        have hc' := (abs_le.mp (ap_card (hi n m a b) _ i (Nat.mul_pos z.hw hd))).2
        rw [Nat.cast_mul] at hc'
        have he' := div_le_div_of_nonneg_right upper (by positivity : 0 ≤ (w:ℝ)*pr t)
        rw [show x/w/pr t = x/((w:ℝ)*pr t) by ring]
        linarith
    · rw [not_nonempty_iff_eq_empty.mp e',sum_empty]
      have := win.hx
      positivity
  have ee : (∑ v ∈ keep n m a b s, F v.1) - (keep n m a b s).card*rho (pr s*w) =
      ∑ v ∈ keep n m a b s, f v := by simp [f,sum_sub_distrib]
  rw [ee,bill,extra,add_right_comm,← sum_add_distrib]
  have hh' := hh.trans hj
  have bd := abs_sub_le (∑ v ∈ keep n m a b s, f v)
    (∑ t ∈ light (away s A) (base L), sg t*∑ v ∈ part n m a b s (pr t), f v) 0
  rw [sub_zero,sub_zero] at bd
  rw [add_comm]
  refine bd.trans (add_le_add hh' ?_)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun t =>
    2*cheap x L (w*pr t)+offset s x L w (pr t)+2*loss L (w*pr t) A N) ?_).trans ?_)
  · intro t ht
    rw [abs_mul,abs_sg,one_mul]
    exact z.part_cost win hc t (mem_filter.mp ht).1
  · exact sum_le_sum_of_subset_of_nonneg (monoL _ (away_sub s A) _)
      (fun _ ht _ => add_nonneg (charge_nn win.hs win.hx win.hl z.hw (mem_filter.mp ht).1)
        (mul_nonneg (by norm_num) (lnn ..)))
end Factors
end
end TwoSieve
namespace TwoSieve
open Finset
noncomputable section

theorem rho_pr {s: Finset ℕ} (hs : primes s) {B : ℕ} (hB : 0 < B) (h : ∀ p ∈ s, p ≤ B) :
    rho (pr s) ≤ B := by
  induction B generalizing s with
  | zero => omega
  | succ B ih =>
    by_cases hn : B+1 ∈ s
    · have hp := hs (B+1) hn
      have hb : 0 < B := by have := hp.two_le; omega
      let t := s.erase (B+1)
      have ht := hs.mono (erase_subset (B+1) s)
      have hu := ih ht hb (by
        intro p hi
        obtain ⟨ne,hm⟩ := mem_erase.mp hi
        exact Nat.le_of_lt_succ (lt_of_le_of_ne (h p hm) ne))
      have hc : (B+1).Coprime (pr t) := Nat.coprime_prod_right_iff.mpr fun p hi =>
        (Nat.coprime_primes hp (ht p hi)).mpr (mem_erase.mp hi).1.symm
      have e : pr s = (B+1)*pr t := (mul_prod_erase s (fun i => i) hn).symm
      rw [e,rho,Nat.totient_mul hc,Nat.totient_prime hp,Nat.add_sub_cancel,Nat.cast_mul,
        Nat.cast_mul,← div_mul_div_comm]
      calc
        _ ≤ ((↑(B+1:ℕ):ℝ)/B)*B := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = _ := div_mul_cancel₀ _ (by positivity)
    · by_cases hb : 0 < B
      · refine (ih hs hb ?_).trans (Nat.cast_le.mpr (Nat.le_succ _))
        exact fun p hi => Nat.le_of_lt_succ (lt_of_le_of_ne (h p hi) (fun e => hn (show B.succ ∈ s from e ▸ hi)))
      · have h0 : B = 0 := by omega
        have em : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hi => by
          have := (hs p hi).two_le
          have := h p hi
          omega
        simp [h0,em,pr,rho]

theorem rho_cost {s: Finset ℕ} {w : ℕ} {L : ℝ} (hs : primes s) (hw : 0 < w)
    (hL : 1 ≤ L) (h : ∀ p ∈ s, (p:ℝ) ≤ L) :
    rho (pr s*w) ≤ τ w*L := by
  rw [hs.splitRho hw]
  refine mul_le_mul (rho_le_tau w hw) ?_ (rho_pos (hs.mono (away_sub s w)).pos).le (tau_nn w)
  have hl : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by simpa using hL)
  exact (rho_pr (hs.mono (away_sub s w)) hl fun p hp =>
    Nat.le_floor (h p (away_sub s w hp))).trans (Nat.floor_le (by linarith))

end
end TwoSieve

namespace TwoSieve
open Finset LixiangAnalyticNumberTheory.PrimeDistribution
noncomputable section

theorem wt_bound_up {n : ℕ} {L : ℝ} (h : 1+Real.log n ≤ L) (k: ℕ) :
    (∑ i ∈ Icc 1 n, wt k i) ≤ L^(2^k: ℕ) := by
  have hn : 0 ≤ Real.log n := by
    by_cases e : n = 0
    · simp [e]
    exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero e)
  exact (wt_bound k n).trans (pow_le_pow_left₀ (by linarith) h _)

theorem crude {x L : ℝ} {q : ℕ} (hl : 1 ≤ L) (hx : 0 ≤ x) (hq : 0 < q) :
    E x L q ≤ 2*L*τ q*(x/q)+L := by
  have hp := tau_one hq
  refine (min_le_right ..).trans (add_le_add_left ?_ _)
  have e : L+τ q ≤ 2*L*τ q := by nlinarith
  exact mul_le_mul_of_nonneg_right e (by positivity)

theorem wt_est {x L : ℝ} {q : ℕ} (hl : 1 ≤ L) (hx : (q:ℝ) ≤ x) (hq : 0 < q)
    {D : ℝ} (hd : 0 < D) :
    τ q^3*E x L q ≤ D*Ae x q+(3*L*x/D)*wt 7 q := by
  have hx0 := (Nat.cast_nonneg q).trans hx
  have hl0 : 0 ≤ L := by linarith
  have ht := tau_one hq
  have ht0 := tau_nn q
  have hm := E_nn hx0 hl0 hq
  have ha : 0 ≤ Ae x q := hm.trans (min_le_left ..)
  rcases le_total (τ q^3) D with h|h
  · exact (mul_le_mul h (min_le_left ..) hm hd.le).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (wt_nn ..)))
  refine le_add_of_nonneg_of_le (mul_nonneg hd.le ha) ?_
  have h1 : 1 ≤ x/q := (one_le_div (by positivity : 0 < (q:ℝ))).mpr hx
  have h2 : E x L q ≤ 3*L*τ q*(x/q) := by
    have e : 1 ≤ τ q*(x/q) := one_le_mul_of_one_le_of_one_le ht h1
    nlinarith only [crude hl hx0 hq,mul_le_mul_of_nonneg_left e hl0]
  calc
    _ ≤ τ q^3*(3*L*τ q*(x/q)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (3*L*x/τ q^3)*wt 7 q := by
      unfold wt
      have hp : 0 < τ q := by linarith
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hd h) (wt_nn ..)

theorem wt_bv {x L D Q : ℝ} (hl : 1 ≤ L) (hx : 2 ≤ x) (hd : 0 < D)
    (hq : 1 ≤ Q) (hu : Q ≤ x) (hlog : 1+Real.log x ≤ L) :
    (∑ q ∈ Icc 1 ⌊Q⌋₊, τ q^3*E x L q) ≤
      D*((∑ q ∈ Icc 1 ⌊Q⌋₊, maximalPsiAPError x q) +
        Q*(((Real.log 4+4)*3)*Real.sqrt x))+(3*L*x/D)*L^128 := by
  have hx0 : 0 ≤ x := by linarith
  have hl0 : 0 ≤ L := by linarith
  have hh : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa using hq)
  have hu' := Nat.floor_le (show 0 ≤ Q by linarith)
  have e := wt_bound_up (n:=⌊Q⌋₊) (L:=L)
    ((add_le_add_right (Real.log_le_log (by exact_mod_cast hh) (hu'.trans hu)) _).trans hlog) 7
  refine (sum_le_sum fun q h => wt_est hl ((Nat.cast_le.mpr (mem_Icc.mp h).2).trans (hu'.trans hu))
    (mem_Icc.mp h).1 hd).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  apply add_le_add _ (mul_le_mul_of_nonneg_left e (by positivity))
  apply mul_le_mul_of_nonneg_left _ hd.le
  unfold Ae
  rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu' (by positivity))
end
noncomputable section

variable {s: Finset ℕ} {x L D : ℝ} {z : ℕ}

theorem inside_bound (hs : primes s) (hx : 0 ≤ x) (hl : 0 ≤ L)   :
    (∑ w ∈ Icc 1 z, τ w*∑ t ∈ s.powerset with (pr t:ℝ) ≤ D, cheap x L (w*pr t)) ≤
      ∑ q ∈ Icc 1 ⌊z*D⌋₊, τ q^2*cheap x L q := by
  let V := s.powerset.filter fun t => (pr t:ℝ) ≤ D
  let M := (Icc 1 z) ×ˢ V
  let Q := ⌊z*D⌋₊
  let R := (Icc 1 Q).sigma Nat.divisors
  let f: ℕ × Finset ℕ → Σ _ : ℕ, ℕ := fun p => ⟨p.1*pr p.2,p.1⟩
  have good (p) (hp : p ∈ M) : f p ∈ R := by
    obtain ⟨hw,ht⟩ := mem_product.mp hp
    obtain ⟨hw,hw'⟩ := mem_Icc.mp hw
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht
    have h := Nat.mul_pos hw (hs.mono (mem_powerset.mp ht)).pos
    have h' : p.1*pr p.2 ≤ Q := Nat.le_floor (by
      rw [Nat.cast_mul]
      exact mul_le_mul (Nat.cast_le.mpr hw') ht' (by positivity) (by positivity))
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨h,h'⟩,Nat.mem_divisors.mpr ⟨dvd_mul_right ..,h.ne'⟩⟩
  have inj : Set.InjOn f M := by
    intro p hp q hq he
    have hp' := hs.mono (mem_powerset.mp (mem_filter.mp (mem_product.mp hp).2).1)
    have hq' := hs.mono (mem_powerset.mp (mem_filter.mp (mem_product.mp hq).2).1)
    have e : p.1 = q.1 := congrArg (fun t => t.2) he
    have e' : p.1*pr p.2 = q.1*pr q.2 := congrArg Sigma.fst he
    rw [← e] at e'
    have he' := Nat.eq_of_mul_eq_mul_left (mem_Icc.mp (mem_product.mp hp).1).1 e'
    exact Prod.ext e (hp'.det.symm.trans ((congrArg Nat.primeFactors he').trans hq'.det))
  calc
    _ ≤ ∑ p ∈ M, τ (f p).1*cheap x L (f p).1 := by
      unfold M
      rw [sum_product]
      refine sum_le_sum fun w hw => ?_
      rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      have hq := Nat.mul_pos (mem_Icc.mp hw).1 (hs.mono (mem_powerset.mp (mem_filter.mp ht).1)).pos
      exact mul_le_mul_of_nonneg_right (tau_mono (dvd_mul_right ..) hq) (cheap_nn hx hl hq)
    _ = ∑ p ∈ M.image f, τ p.1*cheap x L p.1 := by rw [sum_image inj]
    _ ≤ ∑ p ∈ R, τ p.1*cheap x L p.1 := by
      refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr good) ?_
      exact fun p hp _ => mul_nonneg (tau_nn _) (cheap_nn hx hl (mem_Icc.mp (mem_sigma.mp hp).1).1)
    _ = _ := by
      unfold R
      rw [sum_sigma]
      refine sum_congr rfl fun q _ => ?_
      simp only [sum_const,nsmul_eq_mul,τ,sq,mul_assoc]
end
end TwoSieve

namespace TwoSieve
open Finset
noncomputable section
variable {s: Finset ℕ} {L D : ℝ}


def rankBound (Y B β: ℝ) :=
  Real.exp (2*Y^β*(1+Real.log Y))/B^β

theorem euler_aux (beta: ℝ) (t: Finset ℕ) :
    (∏ p ∈ t, (2:ℝ)*(p:ℝ)^beta/p) =
      2^t.card*(pr t:ℝ)^beta/pr t := by
  induction t using Finset.induction_on with
  | empty => simp [pr]
  | @insert p t hp ih =>
    rw [prod_insert hp,ih,card_insert_of_notMem hp,pow_succ,
      show pr (insert p t) = p*pr t from prod_insert hp,Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]
    ring

theorem rank_bound (beta: ℝ) (beta_pos : 0 < beta) (hs : primes s) (hl : 1 ≤ L) (h : ∀ p ∈ s, (p:ℝ) ≤ L) (hd : 0 < D) :
    (∑ t ∈ s.powerset with ¬ (pr t:ℝ) ≤ D, (1:ℝ)/(pr t:ℝ)) ≤ rankBound L D beta := by
  let f := fun p: ℕ => (2:ℝ)*(p:ℝ)^beta/p
  have hl0 : 0 < L := by linarith
  have fbound : (∑ p ∈ s, f p) ≤ 2*L^beta*(1+Real.log L) := by
    have he : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by simpa using hl)
    have hsum := wt_bound_up (n:=⌊L⌋₊) (L:=1+Real.log L)
      (add_le_add_right (Real.log_le_log (by exact_mod_cast he) (Nat.floor_le hl0.le)) _) 0
    simp only [pow_zero,pow_one] at hsum
    apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by positivity))
    rw [mul_sum]
    have sub : s ⊆ Icc 1 ⌊L⌋₊ := fun p hp =>
      mem_Icc.mpr ⟨(hs p hp).one_le,Nat.le_floor (h p hp)⟩
    refine (sum_le_sum (g := fun p => 2*L^beta*wt 0 p) ?_).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => mul_nonneg (by positivity) (wt_nn ..)))
    intro p hp
    rw [wt,pow_zero,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (h p hp) beta_pos.le) (by positivity))
      (by positivity)
  rw [rankBound,le_div_iff₀ (by positivity),sum_mul]
  calc
    _ ≤ ∑ t ∈ s.powerset, ∏ p ∈ t, f p := by
      refine (sum_le_sum (g := fun t => ∏ p ∈ t, f p) ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
      · intro t ht
        obtain ⟨ht,hd'⟩ := mem_filter.mp ht
        have hm : (1:ℝ) ≤ 2^t.card := one_le_pow₀ (by norm_num)
        have hw := Real.rpow_le_rpow hd.le (not_le.mp hd').le beta_pos.le
        rw [show (∏ p ∈ t, f p) = _ from euler_aux beta t,div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul hm hw (by positivity) (by positivity)) (by positivity)
      · exact fun _ _ _ => prod_nonneg (fun _ _ => by unfold f; positivity)
    _ = ∏ p ∈ s, (1+f p) := (prod_one_add s).symm
    _ ≤ ∏ p ∈ s, Real.exp (f p) := by
      refine prod_le_prod₀ (fun _ _ => by unfold f; positivity) ?_
      intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr fbound

end
end TwoSieve

namespace TwoSieve
open Finset Real Filter
noncomputable section
def uexp (L: ℝ) := L^((3:ℝ)/50)
theorem smalllog (r c: ℝ) (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ L: ℝ in atTop, c*Real.log L ≤ L^r := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_atTop hr).bound (inv_pos.mpr hc)] with L hl h
  have hl0 : 0 ≤ L := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg hl),Real.norm_of_nonneg (by positivity : 0 ≤ L^r)]
    at h
  exact (le_inv_mul_iff₀ hc).mp h


def cutoff (L: ℝ) := base L
def rootY (L: ℝ) := L^((1:ℝ)/10)
def weightC: ℝ := 4*exp 1+8

structure Scale (L: ℝ) : Prop where
  large : 100 ≤ L
  ly : L ≤ winY L
  yb : winY L ≤ base L
  cond : 600*weightC*(rootY L)^2 ≤ L-1

lemma Scale.hl {L : ℝ} (e : Scale L) : L ≤ base L := e.ly.trans e.yb
lemma Scale.hb {L : ℝ} (e : Scale L) : 1 ≤ base L := by linarith [e.large,e.hl]
lemma Scale.cut {L : ℝ} (_e : Scale L) : cutoff L ≤ base L := le_rfl

lemma y_small (a: ℝ) (ha : 0 ≤ a) : ∀ᶠ L: ℝ in atTop, L^a ≤ winY L := by
  filter_upwards [eventually_ge_atTop (1:ℝ), smalllog (1/10) (a+1) (by norm_num)
    (by positivity)] with L h hl
  rw [Real.rpow_def_of_pos (by linarith : 0 < L),winY,exp_le_exp]
  linarith [Real.log_nonneg h]

set_option maxHeartbeats 1600000 in
theorem scales : ∀ᶠ L: ℝ in atTop, Scale L := by
  have hc : 1 ≤ weightC := by unfold weightC; linarith [exp_pos 1]
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 4/5)).eventually
    (eventually_ge_atTop (1200*weightC))
  filter_upwards [h,y_small 1 (by norm_num),eventually_ge_atTop (100:ℝ)] with L hv h1 hl
  rw [Real.rpow_one] at h1
  have hl' : 1 ≤ L := by linarith
  have hr : 1 ≤ rootY L := Real.one_le_rpow hl' (by norm_num)
  have hm := mul_le_mul_of_nonneg_right hv (sq_nonneg (rootY L))
  have eq : L^((4:ℝ)/5)*(rootY L)^2=L := by
    unfold rootY
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ L),← Real.rpow_add (by linarith : 0 < L)]
    norm_num
  rw [eq] at hm
  refine ⟨hl,h1,?_,by linarith⟩
  change exp (rootY L) ≤ _
  rw [base,exp_le_exp]
  nlinarith only [hr,hc,hl,hm,mul_le_mul_of_nonneg_right hc (sq_nonneg (rootY L))]

lemma cutoff_dominates (b: ℝ) (hb : 0 ≤ b) : ∀ᶠ L: ℝ in atTop, L^b ≤ cutoff L := by
  filter_upwards [scales,y_small b hb] with L e h
  exact h.trans e.yb

set_option maxHeartbeats 1600000 in
lemma Scale.sift {L : ℝ} {s: Finset ℕ} (e : Scale L) (hs : primes s)
    (hy : ∀ p ∈ s, (p:ℝ) ≤ winY L) : Sift s (base L) (winY L) := by
  have h1 : 1 ≤ L := by linarith [e.large]
  have hy1 := h1.trans e.ly
  refine ⟨hs,hy,hy1,e.yb,?_⟩
  intro u hu
  let J := rootY L
  have hj : 1 ≤ J := Real.one_le_rpow h1 (by norm_num)
  have hjp : 0 < J := by linarith
  refine (rank_bound (1/J) (by positivity) (hs.mono hu) hy1 (fun p h => hy p (hu h))
    (bp L)).trans ?_
  have hbp := bp L
  change exp (2*exp J^(1/J)*(1+log (exp J)))/base L^(1/J) ≤ 1/(exp J)^8
  rw [← Real.exp_mul, mul_one_div_cancel hjp.ne',Real.log_exp,div_le_div_iff₀
      (by positivity) (by positivity),one_mul,← Real.exp_nat_mul,← Real.exp_add,
      Real.rpow_def_of_pos (bp L),base,Real.log_exp,Real.exp_le_exp,← mul_div_assoc,
      mul_one,le_div_iff₀ hjp]
  have ht : 600*(4*exp 1+8)*J^2 ≤ L-1 := e.cond
  push_cast
  linarith only [ht,mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ exp 1*J)]
end
end TwoSieve

namespace TwoSieve
open Finset Real Filter
noncomputable section
lemma Scale.hlog {L : ℝ} {x : ℕ} (e : Scale L) (h : (x:ℝ) ≤ base L^600) :
    1+Real.log x ≤ L := by
  have hp := bp L
  by_cases h0 : (0:ℝ) < x
  · have he := Real.log_le_log h0 h
    rw [Real.log_pow,base,Real.log_exp] at he
    norm_num at he
    linarith
  · have hx := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg x)
    rw [hx,Real.log_zero]; linarith [e.large]

lemma Scale.hcap {L : ℝ} (e : Scale L) : 1+Real.log (cap L) ≤ L := by
  have hp := bp L
  exact e.hlog ((Nat.floor_le (by positivity : 0 ≤ base L^201)).trans
    (pow_le_pow_right₀ e.hb (by decide : 201 ≤ 600)))


end
end TwoSieve

namespace TwoSieve
open Finset Real
noncomputable section
variable {s: Finset ℕ} {x L : ℝ} {w z : ℕ}

lemma sum_light (e : Scale L) (hs : primes s) :
    (∑ t ∈ light s (base L), (1:ℝ)/pr t) ≤ L := by
  let V := light s (base L)
  have inc (t) (ht : t ∈ V) := mem_filter.mp ht
  have he : 1+Real.log ⌊base L⌋₊ ≤ L :=
    e.hlog ((Nat.floor_le (bp L).le).trans (le_self_pow₀ e.hb (by decide : (600:ℕ) ≠ 0)))
  have h := wt_bound_up he 0
  simp only [pow_zero,pow_one,wt] at h
  refine le_trans ?_ h
  refine sum_le_sum_of_injOn pr ?_ (image_subset_iff.mpr ?_) (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
  · exact fun t ht u hu e => (hs.mono (mem_powerset.mp (inc t ht).1)).det.symm.trans
      ((congrArg Nat.primeFactors e).trans (hs.mono (mem_powerset.mp (inc u hu).1)).det)
  · exact fun t ht => mem_Icc.mpr ⟨(hs.mono (mem_powerset.mp (inc t ht).1)).pos,
      Nat.le_floor (inc t ht).2⟩

set_option maxHeartbeats 1600000 in
theorem bill_point (hs : primes s) (e : Scale L) (h : ∀ p ∈ s, (p:ℝ) ≤ winY L)
    (hx : 0 ≤ x) (hw : 0 < w) (hw' : w ≤ z) :
    τ w*bill s x L w ≤
       2*(τ w*∑ t ∈ light s (base L), cheap x L (w*pr t)) +
       (6*x/(winY L)^6+8*(base L)^4*z)*wt 2 w := by
  let V := light s (base L)
  let r := rho (pr s*w)
  let B := base L
  let Y := winY L
  have he : 1 ≤ L := by linarith [e.large]
  have hb : 1 ≤ B := e.hb
  have hy : 1 ≤ Y := he.trans e.ly
  have ht := tau_one hw
  have ht' := tau_nn w
  have hr : 0 < r := rho_pos (Nat.mul_pos hs.pos hw)
  have hrc : r ≤ τ w*Y := rho_cost hs hw hy h
  have ha : L+r ≤ 2*τ w*Y := by nlinarith [e.ly]
  have hv : (V.card:ℝ) ≤ B := sparse hs _ (Subset.refl _) (bp L).le
  have hm : (∑ t ∈ V, (x/(↑(w*pr t):ℝ)/Y^8+B^2)) ≤ (x/w/Y^8)*Y+B^3 := by
    have hh := mul_le_mul_of_nonneg_left ((sum_light e hs).trans e.ly)
      (show 0 ≤ x/w/Y^8 by positivity)
    rw [mul_sum] at hh
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    refine add_le_add (le_trans ?_ hh) ?_
    · exact le_of_eq (sum_congr rfl fun t _ => by rw [Nat.cast_mul]; ring)
    · rw [pow_succ' B 2]
      exact mul_le_mul_of_nonneg_right hv (by positivity)
  have hn : (∑ t ∈ V, offset s x L w (pr t))+toll s x L w ≤
      6*τ w*(x/w)/Y^6+8*τ w*B^4 := by
    dsimp only [offset,toll]
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul]
    change 2*r*(2*_)+V.card*(L+r)+(x/w/Y^8+B^2)*(L+r) ≤ _
    refine (add_le_add (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hrc
      (by norm_num : (0:ℝ) ≤ 2)) (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) (by positivity)) (mul_le_mul hv ha (by positivity) (by positivity)))
      (mul_le_mul_of_nonneg_left ha (by positivity))).trans ?_
    have hB : Y ≤ B := e.yb
    have hB2 : B ≤ B^2 := by nlinarith
    have hB3 : B^2 ≤ B^3 := pow_le_pow_right₀ hb (by decide)
    have h₁ := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ τ w*B^3)
    have h₂ := mul_le_mul_of_nonneg_left (hB2.trans hB3) (by positivity : 0 ≤ τ w*Y)
    have h₃ := mul_le_mul_of_nonneg_left hB3 (by positivity : 0 ≤ τ w*Y)
    have h₄ := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ τ w*(x/w)/Y^7)
    have eq : 6*τ w*(x/w)/Y^6 = 6*(τ w*(x/w)/Y^7)*Y := by field_simp
    rw [eq]
    rw [show 2*(τ w*Y)*(2*(x/w/Y^8*Y+B^3))+B*(2*τ w*Y) +
        (x/w/Y^8+B^2)*(2*τ w*Y) =
        4*(τ w*(x/w)/Y^7)*Y+2*(τ w*(x/w)/Y^7)+4*τ w*B^3*Y+
        2*τ w*B*Y+2*τ w*B^2*Y by field_simp; ring]
    linarith only [h₁,h₂,h₃,h₄]
  rw [bill,sum_add_distrib,← mul_sum,add_assoc,mul_add]
  apply add_le_add
  · exact le_of_eq (by ring)
  refine (mul_le_mul_of_nonneg_left hn ht').trans ?_
  have hw0 : (0:ℝ) < w := by positivity
  have hh : τ w^2 ≤ z*wt 2 w := by
    rw [wt,← mul_div_assoc,le_div_iff₀ hw0,mul_comm (τ w^2)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw') (by positivity)
  have hhh := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8*B^4)
  unfold wt at hhh ⊢
  dsimp only [B,Y] at hhh ⊢
  simp only [div_eq_mul_inv] at hhh ⊢
  linarith only [hhh]

theorem bill_row (hs : primes s) (e : Scale L) (h : ∀ p ∈ s, (p:ℝ) ≤ winY L)
    (hx : 0 ≤ x) (hz : 1+Real.log z ≤ L) :
    (∑ w ∈ Icc 1 z, τ w*bill s x L w) ≤
      2*(∑ q ∈ Icc 1 ⌊z*base L⌋₊, τ q^2*cheap x L q) +
      (6*x/(winY L)^6+8*(base L)^4*z)*L^4 := by
  have hl : 0 ≤ L := by linarith [e.large]
  refine (sum_le_sum fun w hw =>
    bill_point hs e h hx (mem_Icc.mp hw).1 (mem_Icc.mp hw).2).trans ?_
  rw [sum_add_distrib, ← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (inside_bound hs hx hl) (by norm_num))
    (mul_le_mul_of_nonneg_left (wt_bound_up hz 2) (by positivity))

end
end TwoSieve
namespace TwoSieve
open Filter Real Finset LixiangAnalyticNumberTheory.PrimeDistribution
noncomputable section

set_option maxHeartbeats 1600000 in
theorem bv_row (k: ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L: ℝ in atTop, ∀ x : ℝ, 2 ≤ x → 1+Real.log x ≤ L →
      L/3 ≤ Real.log x → ∀ Q : ℝ, 1 ≤ Q → Q*cutoff L ≤ √x →
      (∑ q ∈ Icc 1 ⌊Q⌋₊, τ q^3*E x L q) ≤ C*x/L^k := by
  let Y := k+129+k
  obtain ⟨B,hB,C,hC,bv⟩ := bombieriVinogradov_maximal Y
  let T := (Real.log 4+4)*3
  have ht : 0 < T := by unfold T; have := Real.log_pos (show (1:ℝ)<4 by norm_num); positivity
  refine ⟨C*3^Y+T+3,by positivity,?_⟩
  filter_upwards [cutoff_dominates B hB,cutoff_dominates Y (by positivity),
    eventually_ge_atTop (1:ℝ)] with L hb hy hl
  intro x hx hx' hxl Q hq hh
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < L := by linarith
  have hxp := Real.log_pos (show 1<x by linarith)
  have hc : 1 ≤ cutoff L := Real.one_le_exp_iff.mpr (by linarith : 0 ≤ (L-1)/600)
  have hq' : 0 ≤ Q := by linarith
  have hqx : Q ≤ x := by
    have hqs : Q ≤ √x := (le_mul_of_one_le_right hq' hc).trans hh
    nlinarith [Real.sq_sqrt hx0.le]
  have hqb : Q ≤ √x/Real.log x^B := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hxp.le (by linarith : Real.log x ≤ L)
      hB).trans hb) hq').trans hh
  have hsum : (∑ q ∈ Icc 1 ⌊Q⌋₊, maximalPsiAPError x q) ≤ (C*3^Y)*x/L^Y := by
    refine (bv hx hq hqb).trans ?_
    rw [Real.rpow_natCast, div_le_div_iff₀ (by positivity) (by positivity)]
    have e := pow_le_pow_left₀ hl0.le (show L ≤ 3*Real.log x by linarith) Y
    rw [mul_pow] at e
    linarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C*x)]
  have hcost : Q*(T*√x) ≤ T*x/L^Y := by
    rw [Real.rpow_natCast] at hy
    apply (le_div_iff₀ (by positivity)).mpr
    have e := (mul_le_mul_of_nonneg_left hy hq').trans hh
    have ee := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ T*√x)
    linarith only [ee,congrArg (T*·) (Real.sq_sqrt hx0.le)]
  refine (wt_bv hl hx (by positivity : 0 < L^(k+129)) hq hqx hx').trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hsum hcost)
    (by positivity : 0 ≤ L^(k+129))) le_rfl).trans ?_
  unfold Y
  rw [pow_add (m:=k+129),pow_add]
  apply le_of_eq
  field_simp
  ring


lemma poly_small (k: ℕ) : ∀ᶠ L: ℝ in atTop, L^k ≤ base L := by
  filter_upwards [scales,cutoff_dominates k (by positivity)] with L e h
  rw [Real.rpow_natCast] at h
  exact h.trans e.cut

set_option maxHeartbeats 1600000 in
lemma cheap_sum {L x : ℝ} (e : Scale L) (hx : base L^400 ≤ x)
    {z : ℕ} (hz : (z:ℝ) ≤ base L^200) :
    (∑ q ∈ Icc 1 ⌊z*cutoff L⌋₊, τ q^2*cheap x L q) ≤
      ((∑ d ∈ Icc 1 (small L), τ d^3*E x L d)+4*L*step L)*L^8 := by
  let Q := ⌊z*cutoff L⌋₊
  have hp := bp L
  have hl : 0 ≤ L := by linarith [e.large]
  have hxx := (show 0 ≤ base L^400 by positivity).trans hx
  have hq : Q ≤ cap L := by
    exact Nat.floor_mono ((mul_le_mul hz e.cut (exp_pos _).le (by positivity)).trans_eq
      (pow_succ _ 200).symm)
  have hlog : 1+Real.log Q ≤ L :=
    e.hlog ((Nat.cast_le.mpr hq).trans ((Nat.floor_le (by positivity : 0 ≤ base L^201)).trans
      (pow_le_pow_right₀ e.hb (by decide : 201 ≤ 600))))
  let f := fun d: ℕ => if d ≤ small L then d*E x L d else 0
  have hf (d) : 0 ≤ f d := by
    by_cases hd : d = 0
    · simp [f,hd]
    have := E_nn hxx hl (Nat.pos_of_ne_zero hd)
    unfold f
    split <;> positivity
  have hh : (∑ d ∈ Icc 1 Q, wt 3 d*f d) ≤ ∑ d ∈ Icc 1 (small L), τ d^3*E x L d := by
    simp only [f,mul_ite,mul_zero,← sum_filter]
    refine le_trans (sum_le_sum (g:=fun d => τ d^3*E x L d) ?_) ?_
    · intro i hi
      have hi' := (mem_Icc.mp (mem_filter.mp hi).1).1
      rw [wt]
      exact le_of_eq (by field_simp)
    · apply sum_le_sum_of_subset_of_nonneg
      · exact fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
      · exact fun i hi _ => mul_nonneg (pow_nonneg (tau_nn _) _) (E_nn hxx hl (mem_Icc.mp hi).1)
  have ht : (∑ i ∈ Icc 1 Q, wt 3 i) ≤ L^8 := wt_bound_up hlog 3
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (wt 3 q*(∑ d ∈ q.divisors, f d)+(4*L*step L)*wt 3 q) := by
      refine sum_le_sum fun q h => ?_
      refine (mul_le_mul_of_nonneg_left (min_le_right ..) (sq_nonneg _)).trans ?_
      rw [ite_eq_left ((mem_Icc.mp h).2.trans hq),lowCost]
      unfold wt f
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,add_mul]
      exact add_le_add ((sum_div_cost Q 3 f hf).trans
        (mul_le_mul hh ht (sum_nonneg fun _ _ => wt_nn ..)
          ((sum_nonneg fun _ _ => mul_nonneg (wt_nn ..) (hf _)).trans hh)))
        (mul_le_mul_of_nonneg_left ht (by positivity))

def RowBound (k: ℕ) (C L: ℝ) :=
  ∀ (s: Finset ℕ), primes s → (∀ p ∈ s, (p:ℝ) ≤ winY L) →
    ∀ x : ℝ, 2 ≤ x → 1+Real.log x ≤ L → L/3 ≤ Real.log x →
    ∀ z : ℕ, 1 ≤ z → 1+Real.log z ≤ L → (z:ℝ) ≤ base L^200 → base L^400 ≤ x →
      (∑ w ∈ Icc 1 z, τ w*bill s x L w) ≤ C*x/L^k

set_option maxHeartbeats 1600000 in
theorem uniform (k: ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L: ℝ in atTop, RowBound k C L := by
  obtain ⟨C,hC,e⟩ := bv_row (k+8)
  refine ⟨2*(C+4)+14, by positivity,?_⟩
  filter_upwards [e,y_small ((k+4:ℕ):ℝ) (by positivity),scales,poly_small (k+9),poly_small (k+4)]
    with L hb hr he hk hk'
  intro s hs hp x hx hx' hxl z hz hz' hsep hxx
  have hh : 100 ≤ base L := he.large.trans he.hl
  have hx0 : 0 < x := by linarith
  have hl : 1 ≤ L := by linarith [he.large]
  have hl0 : 0 < L := by linarith
  have hbp := bp L
  have hd : 0 < cutoff L := bp L
  have hy := yPos L
  rw [Real.rpow_natCast] at hr
  have hhL : L^(k+4) ≤ (winY L)^6 :=
    hr.trans (le_self_pow₀ (hl.trans he.ly) (by decide))
  have hw : base L^4*z ≤ x/L^(k+4) := by
    apply (le_div_iff₀ (by positivity)).mpr
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hsep (by positivity : 0 ≤ base L^4))
      hk' (by positivity) (by positivity)).trans ?_
    rw [← pow_add,← pow_succ]
    exact (pow_le_pow_right₀ he.hb (by decide : 4+200+1 ≤ 400)).trans hxx
  have hcut : base L^196*cutoff L ≤ √x := by
    apply (Real.le_sqrt (by positivity) hx0.le).mpr
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left he.cut (by positivity : 0 ≤ base L^196)) 2).trans ?_
    rw [← pow_succ,← pow_mul]
    exact (pow_le_pow_right₀ he.hb (by decide : (196+1)*2 ≤ 400)).trans hxx
  have hstep : 4*L*step L ≤ 4*x/L^(k+8) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul (large_index hh).1 hk (by positivity) (by positivity)
    rw [← pow_succ] at h1
    have h2 := h1.trans ((pow_le_pow_right₀ he.hb (by decide : 397+1 ≤ 400)).trans hxx)
    rw [show k+9=k+8+1 by omega,pow_succ] at h2
    linarith only [h2]
  have hsum : (∑ q ∈ Icc 1 ⌊z*cutoff L⌋₊, τ q^2*cheap x L q) ≤ (C+4)*x/L^k := by
    refine (cheap_sum he hxx hsep).trans ?_
    refine (mul_le_mul_of_nonneg_right (add_le_add
      (hb x hx hx' hxl _ (one_le_pow₀ he.hb) hcut) hstep) (by positivity : 0 ≤ L^8)).trans ?_
    rw [pow_add]
    exact le_of_eq (by field_simp)
  refine (bill_row hs he hp hx0.le hz').trans ?_
  rw [mul_assoc (8:ℝ) (base L^4)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hsum (by norm_num))
    (mul_le_mul_of_nonneg_right
      (add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) hhL)
        (mul_le_mul_of_nonneg_left hw (by positivity))) (by positivity))).trans ?_
  apply le_of_eq
  rw [pow_add]
  field_simp
  ring

end
end TwoSieve
namespace TwoSieve
open Finset Real
noncomputable section
variable {s: Finset ℕ} {n m a b z k : ℕ} {x C L : ℝ}

theorem bundle (hs : primes s) (hx : 0 ≤ x) (hl : 0 ≤ L)
    (ha : 0 < a) (B: Finset ℕ) (hb : ∀ b ∈ B, 0 < b ∧ b ≤ z) :
    (∑ b ∈ B, τ b*bill s x L (b/a.gcd b)) ≤
      τ a^2*∑ w ∈ Icc 1 z, τ w*bill s x L w := by
  let f: ℕ → ℕ × ℕ := fun b => (a.gcd b,b/a.gcd b)
  let R := a.divisors ×ˢ Icc 1 z
  have e (b: ℕ) : (f b).1*(f b).2 = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have inj : Set.InjOn f B := by
    intro b _ c _ he
    exact (e b).symm.trans ((congrArg (fun p => p.1*p.2) he).trans (e c))
  have hw (b) (hh : b ∈ B) : 0 < (f b).2 :=
    Nat.div_pos (Nat.le_of_dvd (hb b hh).1 (Nat.gcd_dvd_right ..)) (Nat.gcd_pos_of_pos_left b ha)
  have inc : B.image f ⊆ R := by
    intro p hp
    obtain ⟨b,hh,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,ha.ne'⟩,
      mem_Icc.mpr ⟨hw b hh,(Nat.div_le_self ..).trans (hb b hh).2⟩⟩
  have ht := tau_nn a
  calc
    _ ≤ ∑ b ∈ B, τ a*(τ (f b).2*bill s x L (f b).2) := by
      refine sum_le_sum fun b hh => ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (bill_nn hs hx hl (hw b hh))
      calc
        _ = τ ((f b).1*(f b).2) := congrArg τ (e b).symm
        _ ≤ τ (f b).1*τ (f b).2 := tau_mul ..
        _ ≤ _ := mul_le_mul_of_nonneg_right (tau_mono (Nat.gcd_dvd_left ..) ha) (tau_nn _)
    _ = ∑ p ∈ B.image f, τ a*(τ p.2*bill s x L p.2) := by rw [sum_image inj]
    _ ≤ ∑ p ∈ R, τ a*(τ p.2*bill s x L p.2) :=
      sum_le_sum_of_subset_of_nonneg inc fun p hp _ =>
        mul_nonneg ht (mul_nonneg (tau_nn _) (bill_nn hs hx hl (mem_Icc.mp (mem_product.mp hp).2).1))
    _ = _ := by
      unfold R
      simp only [sum_product,sum_const,nsmul_eq_mul,← mul_sum,sq,mul_assoc,τ]

def mass (n m a b: ℕ) (s: Finset ℕ): ℝ :=
  |(∑ v ∈ keep n m a b s, F v.1) - (keep n m a b s).card *
      (if (n/a.gcd b).Coprime (b/a.gcd b) then rho (pr s*(b/a.gcd b)) else 0)|


def fee (L: ℝ) (n a b: ℕ) (s: Finset ℕ) :=
  extra s L (b/a.gcd b) (a/a.gcd b) (n/a.gcd b)

theorem mass_bound (win : Window n m a s x L) (ha : 0 < a) (hb : 0 < b)
    (hd : a.gcd b ∣ n) (hw : b ≤ n.sqrt) :
    mass n m a b s - fee L n a b s ≤ bill s x L (b/a.gcd b) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have h : Factors a b n (a.gcd b) (a/a.gcd b) (b/a.gcd b) (n/a.gcd b) :=
    ⟨hg,Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left ..)) hg,
     Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right ..)) hg,
     Nat.mul_div_cancel' (Nat.gcd_dvd_left ..), Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),
     Nat.mul_div_cancel' hd,Nat.coprime_div_gcd_div_gcd hg⟩
  exact sub_le_iff_le_add.mpr (h.one_side win ((Nat.div_le_self ..).trans hw))

end
end TwoSieve

namespace TwoSieve
open Finset Real
noncomputable section
variable {s: Finset ℕ} {n m a b z k : ℕ} {x C L : ℝ}

structure Admiss (n a b: ℕ) (L: ℝ) : Prop where
  ca : a^3 ≤ n
  cb : b^3 ≤ n
  hd : a.gcd b ∣ n
  lowA : base L^150 ≤ (a:ℝ)
  topA : (a:ℝ) ≤ base L^200
  topB : (b:ℝ) ≤ base L^200

theorem base_eq (hn : 0 < n) (hL : L = 1+Real.log n) :
    base L^600 = (n:ℝ) := by
  rw [base, ← Real.exp_nat_mul,hL]
  convert Real.exp_log (show (0:ℝ) < n by positivity) using 2
  push_cast
  ring

theorem admiss_pair (ha : 0 < a) (hb : 0 < b) (e : Scale L)
    (hL : L = 1+Real.log n) (h₀ : n < a^4)
    (h : (a:ℝ)*Real.exp (uexp L) < b) (hb' : b^3 ≤ n) (hd : a.gcd b ∣ n) :
    Admiss n a b L ∧ Admiss n b a L := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hb'
  have hpow := base_eq hn hL
  have hp := bp L
  have aa : base L^150 ≤ (a:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [← pow_mul,show 150*4=600 by decide,hpow]
    exact_mod_cast h₀.le
  have bb : (b:ℝ) ≤ base L^200 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [← pow_mul,show 200*3=600 by decide,hpow]
    exact_mod_cast hb'
  have hl := e.large
  have ab : (a:ℝ) ≤ b := (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr (by unfold uexp; positivity))).trans h.le
  have hab : a ≤ b := by exact_mod_cast ab
  have ca := (Nat.pow_le_pow_left hab 3).trans hb'
  exact ⟨⟨ca,hb',hd,aa,ab.trans bb,bb⟩,
    ⟨hb',ca,by rwa [Nat.gcd_comm],aa.trans ab,bb,ab.trans bb⟩⟩

theorem width (ha : 0 < a) (ca : a^3 ≤ n) (hl : 6 ≤ 1+Real.log n) :
    2 ≤ (n:ℝ)/a ∧ 1+Real.log ((n:ℝ)/a) ≤ 1+Real.log n ∧
      (1+Real.log n)/3 ≤ Real.log ((n:ℝ)/a) := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) ca
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h := Real.log_le_log (by positivity : 0 < (a:ℝ)^3)
    (by exact_mod_cast ca : (a:ℝ)^3 ≤ n)
  rw [Real.log_pow] at h
  norm_num at h
  have e := Real.log_div (by positivity : (n:ℝ) ≠ 0) (by positivity : (a:ℝ) ≠ 0)
  refine ⟨(Real.log_le_log_iff (by norm_num) (by positivity)).mp ?_,?_,?_⟩
  · linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  · linarith [Real.log_nonneg ha']
  · linarith

set_option maxHeartbeats 1600000 in
theorem line_bound (hL : L = 1+Real.log n) (hl : 6 ≤ L) (_hl' : L ≤ √(n:ℝ))
    (eL : Scale L) (hC : 0 < C) (hr : RowBound k C L) (hs : primes s) (hp : ∀ p ∈ s, (p:ℝ) ≤ winY L)
    (ha : 0 < a) (B: Finset ℕ) (hb : ∀ b ∈ B, b ∈ Icc 1 n ∧ Admiss n a b L) :
    (∑ b ∈ B, τ a*τ b*(mass n m a b s - fee L n a b s)) ≤ C*n/L^k*wt 3 a := by
  have hl0 : 0 < L := by linarith
  have hn := tau_nn a
  rcases B.eq_empty_or_nonempty with e|e
  · rw [e,sum_empty]; exact mul_nonneg (by positivity) (wt_nn ..)
  obtain ⟨z,hz,hmax⟩ := B.exists_max_image id e
  obtain ⟨hz',hz''⟩ := hb z hz
  obtain ⟨hx,hx',hxl⟩ := width ha hz''.ca (by linarith)
  rw [← hL] at hx' hxl
  have hx0 : 0 ≤ (n:ℝ)/a := by positivity
  have hzz := mem_Icc.mp hz'
  have hlog : 1+Real.log z ≤ L := by
    rw [hL]
    exact add_le_add_right (Real.log_le_log (by exact_mod_cast hzz.1)
      (by exact_mod_cast hzz.2)) _
  have hpow := base_eq (lt_of_lt_of_le (by positivity : 0 < a^3) hz''.ca) hL
  have hbp := bp L
  have ex : base L^400 ≤ (n:ℝ)/a := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hz''.topA (by positivity : 0 ≤ base L^400)).trans_eq
      ((pow_add _ 400 200).symm.trans hpow)
  have ex' : (n:ℝ)/a ≤ base L^450 := by
    rw [div_le_iff₀ (by positivity)]
    exact ((pow_add _ 450 150).symm.trans hpow).symm.le.trans
      (mul_le_mul_of_nonneg_left hz''.lowA (by positivity))
  have win : Window n m a s ((n:ℝ)/a) L := by
    refine ⟨hs,?_,hx0,Nat.cast_div_le,by linarith,hl0.le,by linarith,ex',eL.hb,eL.sift hs hp⟩
    intro p hh
    apply le_trans _ (le_max_right _ _)
    rw [Nat.le_sqrt']
    have he' := pow_le_pow_left₀ (Nat.cast_nonneg _) ((hp p hh).trans eL.yb) 2
    have he'' := he'.trans ((pow_le_pow_right₀ eL.hb (by decide : 2 ≤ 600)).trans_eq hpow)
    exact_mod_cast he''
  have hbb (b) (hh : b ∈ B) : 0 < b ∧ b ≤ z :=
    ⟨(mem_Icc.mp (hb b hh).1).1,hmax b hh⟩
  have bound := (bundle hs hx0 hl0.le ha B hbb).trans
    (mul_le_mul_of_nonneg_left (hr s hs hp _ hx hx' hxl z hzz.1 hlog hz''.topB ex) (by positivity))
  calc
    _ ≤ τ a*∑ b ∈ B, τ b*bill s ((n:ℝ)/a) L (b/a.gcd b) := by
      rw [mul_sum]
      refine sum_le_sum fun b hh => ?_
      rw [← mul_assoc]
      have bh := (hb b hh).2
      have hb0 := (hbb b hh).1
      exact mul_le_mul_of_nonneg_left (mass_bound win ha hb0 bh.hd
        (Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hb0 (by decide : 2 ≤ 3)).trans bh.cb)))
        (mul_nonneg hn (tau_nn _))
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left bound hn).trans ?_
      apply le_of_eq
      unfold wt
      ring

end
end TwoSieve

namespace TwoSieve
open Finset Real
noncomputable section
variable {s: Finset ℕ} {n m a b k : ℕ} {C L : ℝ}

def arena (n m a b: ℕ) (s: Finset ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun pq =>
    let p := pq.1
    let q := pq.2
    a*p+b*q = n ∧ m < a*p ∧ a*p+m < n ∧ p ≠ q ∧ n < p^2 ∧ n < q^2 ∧
      Nat.Coprime (p*q) (pr s)

theorem arena_keep : arena n m a b s = keep n m a b s := by
  ext ⟨p,q⟩
  simp only [arena,keep,row,mem_filter,Nat.coprime_mul_iff_left]
  constructor
  · rintro ⟨h,e,hp,hq,d,v,w,c,f⟩
    exact ⟨⟨h,e,hp,by omega,d,v,w,c⟩,f⟩
  · rintro ⟨⟨h,e,hp,hq,d,v,w,c⟩,f⟩
    exact ⟨h,e,hp,by omega,d,v,w,c,f⟩

theorem swap_keep {p: ℕ × ℕ} (h : p ∈ keep n m a b s) : p.swap ∈ keep n m b a s := by
  rcases p with ⟨p,q⟩
  simp only [keep,row,mem_filter,mem_product,Prod.swap_prod_mk] at *
  obtain ⟨⟨⟨i,j⟩,e,hp,hq,d,v,w,c⟩,f⟩ := h
  exact ⟨⟨⟨j,i⟩,by rw [add_comm,e],hq,hp,d.symm,w,v,f⟩,c⟩

def both (n m a b: ℕ) (s: Finset ℕ) :=
  let g := Nat.gcd a b
  let dens := fun d: ℕ => if Nat.Coprime (n/g) d then rho (pr s*d) else 0
  let V := arena n m a b s
  |(∑ pq ∈ V, F pq.1) - V.card*dens (b/g)|+|(∑ pq ∈ V, F pq.2) - V.card*dens (a/g)|

theorem split_mass : both n m a b s = mass n m a b s+mass n m b a s := by
  have e : keep n m b a s = (keep n m a b s).image Prod.swap := by
    ext p
    constructor
    · intro h
      exact mem_image.mpr ⟨p.swap,swap_keep h,Prod.swap_swap p⟩
    · intro h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact swap_keep hq
  have hi : Set.InjOn (@Prod.swap ℕ ℕ) (keep n m a b s) := Prod.swap_injective.injOn
  unfold both mass
  rw [arena_keep,e,card_image_of_injOn hi,sum_image hi,Nat.gcd_comm b a]
  rfl

theorem total_small (hL : L = 1+Real.log n) (hl : 6 ≤ L) (hl' : L ≤ √(n:ℝ))
    (eL : Scale L) (hC : 0 < C) (hr : RowBound k C L) (hs : primes s) (hp : ∀ p ∈ s, (p:ℝ) ≤ winY L)
    (P: Finset (ℕ × ℕ)) (hi : P ⊆ Icc 1 n ×ˢ Icc 1 n)
    (hh : ∀ p ∈ P, Admiss n p.1 p.2 L) :
    (∑ p ∈ P, τ p.1*τ p.2*(mass n m p.1 p.2 s - fee L n p.1 p.2 s)) ≤ C*n/L^k*L^8 := by
  have hl0 : 0 < L := by linarith
  have hp' : P = (Icc 1 n ×ˢ Icc 1 n).filter (· ∈ P) := by
    ext p; simp only [mem_filter]; exact ⟨fun h => ⟨hi h,h⟩,And.right⟩
  have ht := wt_bound_up (n:=n) (L:=L) hL.ge 3
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C*n/L^k))
  rw [hp',sum_filter,sum_product,mul_sum]
  refine sum_le_sum fun a ha => ?_
  let B := (Icc 1 n).filter fun b => (a,b) ∈ P
  have hb (b) (h : b ∈ B) : b ∈ Icc 1 n ∧ Admiss n a b L :=
    ⟨(mem_filter.mp h).1,hh _ (mem_filter.mp h).2⟩
  have bound := line_bound (m:=m) hL hl hl' eL hC hr hs hp (mem_Icc.mp ha).1 B hb
  unfold B at bound
  rw [sum_filter] at bound
  exact bound

end

end TwoSieve

namespace TwoSieve
open Finset Real
noncomputable section

def g (p: ℕ × ℕ) := p.1.gcd p.2
def a0 (p: ℕ × ℕ) := p.1/g p
def b0 (p: ℕ × ℕ) := p.2/g p
lemma ga (p: ℕ × ℕ) : g p*a0 p = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
lemma gb (p: ℕ × ℕ) : g p*b0 p = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
lemma sep_div (p: ℕ × ℕ) {L : ℝ} {d : ℕ} (hd : (d:ℝ) ≤ base L)
    (h : (p.1:ℝ) ≤ base L^200) (hm : threshold L < (↑(b0 p*d):ℝ)) :
    a0 p/b0 p ≤ ⌊base L^5⌋₊ := by
  have hp := bp L
  rw [Nat.cast_mul] at hm
  have hw : base L^195 ≤ (b0 p:ℝ) := by
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [← pow_succ]
    exact (threshold_eq L).symm.le.trans (hm.le.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
  have hv : (0:ℝ) < b0 p := lt_of_lt_of_le (by positivity) hw
  refine Nat.le_floor (Nat.cast_div_le.trans ((div_le_iff₀ (by positivity)).mpr ?_))
  refine ((Nat.cast_le.mpr (Nat.div_le_self ..)).trans h).trans ?_
  rw [show 200=5+195 by decide,pow_add]
  exact mul_le_mul_of_nonneg_left hw (by positivity)

lemma tag_inj {p v: ℕ × ℕ} {r d n : ℕ} {L : ℝ} (hd : 0 < d)
    (ep : r ∈ hits L (b0 p*d) (a0 p) (n/g p))
    (ev : r ∈ hits L (b0 v*d) (a0 v) (n/g v))
    (hg : g p = g v) (hm : b0 p*d = b0 v*d)
    (hj : a0 p/b0 p = a0 v/b0 v) : p = v := by
  have hw := Nat.eq_of_mul_eq_mul_right hd hm
  obtain ⟨_,_,_,hr,hp⟩ := mem_filter.mp ep
  have hv := (mem_filter.mp ev).2.2.2.2
  rw [hw,hg] at hp
  rw [hw] at hr hj
  have eq := hp.trans hv.symm
  rw [mul_comm _ r,mul_comm _ r] at eq
  have e : Nat.ModEq (b0 v) (a0 p) (a0 v) :=
    (Nat.ModEq.cancel_left_of_coprime hr.symm eq).of_dvd (dvd_mul_right ..)
  have ha : a0 p = a0 v := by
    have h := Nat.mod_add_div (a0 p) (b0 v)
    rw [show a0 p % b0 v = a0 v % b0 v from e,hj,Nat.mod_add_div] at h
    exact h.symm
  exact Prod.ext ((ga p).symm.trans ((congrArg₂ (·*·) hg ha).trans (ga v)))
    ((gb p).symm.trans ((congrArg₂ (·*·) hg hw).trans (gb v)))

variable {s: Finset ℕ} {n m k : ℕ} {C L : ℝ} {P: Finset (ℕ × ℕ)}

set_option maxHeartbeats 1600000 in
lemma pack (hn : 0 < n) (e : Scale L) (hn' : τ n ≤ base L)
    (hi : P ⊆ Icc 1 n ×ˢ Icc 1 n) (hh : ∀ p ∈ P, Admiss n p.1 p.2 L)
    (d: ℕ) (hd : 0 < d) (hd' : (d:ℝ) ≤ base L) :
    (∑ p ∈ P, fine L (b0 p*d) (a0 p) (n/g p)) ≤ base L^777 := by
  let U := fun p => hits L (b0 p*d) (a0 p) (n/g p)
  let S := P.sigma U
  let V := range (⌊base L^5⌋₊+1)
  let W := (Icc 1 (cap L)).sigma range
  let f : (Σ _: ℕ × ℕ, ℕ) → ℕ × ℕ × (Σ _ : ℕ, ℕ) :=
    fun x => (g x.1, a0 x.1/b0 x.1, ⟨b0 x.1*d,x.2⟩)
  have hi' : S.image f ⊆ n.divisors ×ˢ V ×ˢ W := by
    apply image_subset_iff.mpr
    rintro ⟨p,r⟩ hx
    obtain ⟨ha,hr⟩ := mem_sigma.mp hx
    have h := hh p ha
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hi ha)
    have pa := (mem_Icc.mp h₁).1
    have pb := (mem_Icc.mp h₂).1
    obtain ⟨hr',hq,hm,_⟩ := mem_filter.mp hr
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h.hd,hn.ne'⟩,
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (sep_div p hd' h.topA hm)),
      mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_range.mp hr'),hq⟩,hr'⟩⟩⟩
  have inj : Set.InjOn f S := by
    rintro ⟨p,r⟩ hp ⟨v,u⟩ hv he
    have er : r = u := congrArg (fun z => z.2.2.2) he
    subst u
    have eq : p = v := tag_inj hd (mem_sigma.mp hp).2 (mem_sigma.mp hv).2
      (congrArg Prod.fst he) (congrArg (fun z => z.2.2.1) he) (congrArg (fun z => z.2.1) he)
    subst v
    rfl
  have hp := bp L
  have hb := e.hb
  have hw : (∑ y ∈ W, energy L y.1 y.2) ≤ base L^770 := by
    unfold W
    rw [sum_sigma]
    refine high_bound (e.large.trans e.hl) e.hl e.hcap ?_
    intro j hj
    have h1 : (j:ℝ) ≤ base L^54 :=
      (Nat.le_floor_iff (by positivity : 0 ≤ base L^54)).mp (Nat.le_of_lt_succ (mem_range.mp hj))
    have h2 : (↑(j*step L):ℝ) ≤ base L^600 := by
      rw [Nat.cast_mul]
      refine (mul_le_mul h1 (large_index (e.large.trans e.hl)).1 (by positivity) (by positivity)).trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ hb (by decide)
    linarith only [e.hlog h2]
  have hv : (V.card:ℝ) ≤ base L^6 := by
    simp only [V, card_range,Nat.cast_add,Nat.cast_one]
    rw [pow_succ (base L) 5]
    linarith only [Nat.floor_le (by positivity : 0 ≤ base L^5),one_le_pow₀ hb (n:=5),
      mul_le_mul_of_nonneg_left (e.large.trans e.hl) (by positivity : 0 ≤ base L^5)]
  let F := fun z: ℕ × ℕ × (Σ _ : ℕ, ℕ) => energy L z.2.2.1 z.2.2.2
  calc
    _ = ∑ z ∈ S.image f, F z := by
      rw [sum_image inj]
      exact sum_sigma' _ _ _
    _ ≤ ∑ z ∈ n.divisors ×ˢ V ×ˢ W, F z :=
      sum_le_sum_of_subset_of_nonneg hi' (fun _ _ _ => en ..)
    _ = τ n*(V.card*∑ y ∈ W, energy L y.1 y.2) := by
      simp only [F,sum_product,sum_const,nsmul_eq_mul,τ]
    _ ≤ _ := by
      have hw0 : 0 ≤ ∑ y ∈ W, energy L y.1 y.2 := sum_nonneg fun _ _ => en ..
      refine (mul_le_mul hn' (mul_le_mul hv hw hw0 (by positivity)) (by positivity)
        hp.le).trans_eq ?_
      ring

lemma tau_cap (hn : 0 < n) (hL : L = 1+Real.log n)
    (h : L^(2^601:ℕ) ≤ base L) {a : ℕ} (ha : a ∈ Icc 1 n) : τ a ≤ base L := by
  have hp := bp L
  have ha0 := (mem_Icc.mp ha).1
  have h' : wt 601 a ≤ base L :=
    (single_le_sum (f:=wt 601) (fun _ _ => wt_nn ..) ha).trans ((wt_bound_up hL.ge 601).trans h)
  unfold wt at h'
  have ht := (div_le_iff₀ (by positivity : (0:ℝ) < a)).mp h'
  refine le_of_pow_le_pow_left₀ (by decide : 601 ≠ 0) hp.le (ht.trans ?_)
  rw [pow_succ',base_eq hn hL]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Icc.mp ha).2) hp.le

set_option maxHeartbeats 1600000 in
lemma total_fee (hn : 0 < n) (hL : L = 1+Real.log n)
    (e : Scale L) (ht : L^(2^601:ℕ) ≤ base L) (hs : primes s)
    (_hp : ∀ p ∈ s, (p:ℝ) ≤ winY L) (hi : P ⊆ Icc 1 n ×ˢ Icc 1 n)
    (hh : ∀ p ∈ P, Admiss n p.1 p.2 L) :
    (∑ p ∈ P, τ p.1*τ p.2*fee L n p.1 p.2 s) ≤ base L^595 := by
  have hb := bp L
  have h1 := e.hb
  have h2 := e.large.trans e.hl
  have hn' := tau_cap hn hL ht (mem_Icc.mpr ⟨hn,le_rfl⟩)
  have hc : (P.card:ℝ) ≤ base L^400 := by
    have hv : P ⊆ Icc 1 ⌊base L^200⌋₊ ×ˢ Icc 1 ⌊base L^200⌋₊ := by
      intro p hx
      obtain ⟨ha,hb'⟩ := mem_product.mp (hi hx)
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp ha).1,Nat.le_floor (hh p hx).topA⟩,
        mem_Icc.mpr ⟨(mem_Icc.mp hb').1,Nat.le_floor (hh p hx).topB⟩⟩
    refine (Nat.cast_le.mpr (card_le_card hv)).trans ?_
    rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
    have he := Nat.floor_le (by positivity : 0 ≤ base L^200)
    exact (mul_le_mul he he (by positivity) (by positivity)).trans_eq (pow_add _ 200 200).symm
  have hv : ((light s (base L)).card:ℝ) ≤ base L := sparse hs _ (Subset.refl _) hb.le
  have hcost (t) (h : t ∈ light s (base L)) :
      (∑ p ∈ P, 2*loss L (b0 p*pr t) (a0 p) (n/g p)) ≤ base L^591 := by
    unfold loss
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div]
    have h3 := pack hn e hn' hi hh (pr t) (hs.mono (mem_powerset.mp (mem_filter.mp h).1)).pos (mem_filter.mp h).2
    have h4 := div_le_div_of_nonneg_right h3 (by positivity : 0 ≤ base L^190)
    rw [show 777=587+190 by decide,pow_add,mul_div_cancel_right₀ _ (by positivity)] at h4
    have h5 := h4.trans (pow_le_pow_right₀ h1 (by decide : 587 ≤ 590))
    have h6 := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ base L^190)
    rw [← pow_add,show 400+190=590 by decide] at h6
    rw [pow_succ (base L) 590]
    refine (mul_le_mul_of_nonneg_left (add_le_add h6 h5) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← two_mul,← mul_assoc, mul_comm (base L^590)]
    exact mul_le_mul_of_nonneg_right (by linarith only [h2]) (by positivity)
  calc
    _ ≤ ∑ p ∈ P, base L^2*fee L n p.1 p.2 s := by
      refine sum_le_sum fun p hx => ?_
      obtain ⟨ha,hb'⟩ := mem_product.mp (hi hx)
      rw [sq]
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul (tau_cap hn hL ht ha) (tau_cap hn hL ht hb') (tau_nn _) hb.le) ?_
      exact sum_nonneg fun _ _ => mul_nonneg (by norm_num) (lnn ..)
    _ ≤ _ := by
      rw [← mul_sum]
      unfold fee extra
      rw [sum_comm]
      refine (mul_le_mul_of_nonneg_left (sum_le_sum hcost) (by positivity : 0 ≤ base L^2)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (by positivity))
        (by positivity : 0 ≤ base L^2)).trans ?_
      rw [← pow_succ',← pow_add]
      exact pow_le_pow_right₀ h1 (by decide)

set_option maxHeartbeats 1600000 in
theorem total_one (hL : L = 1+Real.log n) (hl : 6 ≤ L) (hl' : L ≤ √(n:ℝ))
    (hC : 0 < C) (hr : RowBound k C L) (hn : 0 < n) (eL : Scale L)
    (ht : L^(2^601:ℕ) ≤ base L) (hk : L^k ≤ base L)
    (hs : primes s) (hp : ∀ p ∈ s, (p:ℝ) ≤ winY L)
    (P: Finset (ℕ × ℕ)) (hi : P ⊆ Icc 1 n ×ˢ Icc 1 n)
    (hh : ∀ p ∈ P, Admiss n p.1 p.2 L) :
    (∑ p ∈ P, τ p.1*τ p.2*mass n m p.1 p.2 s) ≤ (C+1)*n/L^k*L^8 := by
  have h1 := total_small (m:=m) hL hl hl' eL hC hr hs hp P hi hh
  have h2 := total_fee hn hL eL ht hs hp hi hh
  have hbp := bp L
  have h3 : base L^595 ≤ n/(L^k: ℝ)*L^8 := by
    have hl0 : 0 < L := by linarith
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith : 1 ≤ L)))
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ base L^595)).trans ?_
    rw [← pow_succ,← base_eq hn hL]
    exact pow_le_pow_right₀ eL.hb (by decide)
  have h := add_le_add h1 (h2.trans h3)
  simp only [mul_sub,sum_sub_distrib,sub_add_cancel] at h
  exact h.trans_eq (by ring)

end
end TwoSieve

namespace TwoSieve
open Finset Real Filter
noncomputable section

def discrepancy (n: ℕ) :=
  let L := 1+Real.log n
  let m := ⌊(n:ℝ)/L^12⌋₊
  let U := Finset.Icc 1 n
  let s := U.filter (fun r => Nat.Prime r ∧ (r:ℝ) ≤ winY L)
  let P := (U ×ˢ U).filter fun ab =>
    n < ab.1^4 ∧ (ab.1:ℝ)*Real.exp (L^((3:ℝ)/50)) < ab.2 ∧ ab.2^3 ≤ n ∧
    Nat.gcd ab.1 ab.2 ∣ n
  ∑ p ∈ P, τ p.1*τ p.2*both n m p.1 p.2 s

set_option maxHeartbeats 1600000 in
theorem global_pair {n k : ℕ} {C L : ℝ} (hL : L = 1+Real.log n) (hl : 6 ≤ L)
    (hl' : L ≤ √(n:ℝ)) (hC : 0 < C) (hr : RowBound k C L)
    (hn : 0 < n) (eL : Scale L) (ht : L^(2^601:ℕ) ≤ base L) (hk : L^k ≤ base L) :
    discrepancy n ≤ 2*((C+1)*n/L^k*L^8) := by
  let m := ⌊(n:ℝ)/L^12⌋₊
  let U := Finset.Icc 1 n
  let s := U.filter (fun r => Nat.Prime r ∧ (r:ℝ) ≤ winY L)
  let P := (U ×ˢ U).filter fun ab =>
    n < ab.1^4 ∧ (ab.1:ℝ)*Real.exp (uexp L) < ab.2 ∧ ab.2^3 ≤ n ∧
    Nat.gcd ab.1 ab.2 ∣ n
  have hs : primes s := fun _ h => (mem_filter.mp h).2.1
  have hp : ∀ p ∈ s, (p:ℝ) ≤ winY L := fun _ h => (mem_filter.mp h).2.2
  have hi : P ⊆ U ×ˢ U := filter_subset _ _
  have hh (p) (h : p ∈ P) : Admiss n p.1 p.2 L ∧ Admiss n p.2 p.1 L := by
    obtain ⟨h1,h2⟩ := mem_product.mp (hi h)
    obtain ⟨_,h0,h3,h4,h5⟩ := mem_filter.mp h
    exact admiss_pair (mem_Icc.mp h1).1 (mem_Icc.mp h2).1 eL hL h0 h3 h4 h5
  have hi' : P.image Prod.swap ⊆ U ×ˢ U := by
    intro p h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact mem_product.mpr (mem_product.mp (hi hq)).symm
  have hh' (p) (h : p ∈ P.image Prod.swap) : Admiss n p.1 p.2 L := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact (hh q hq).2
  have e := total_one (m:=m) hL hl hl' hC hr hn eL ht hk hs hp P hi (fun p h => (hh p h).1)
  have e' := total_one (m:=m) hL hl hl' hC hr hn eL ht hk hs hp _ hi' hh'
  rw [sum_image Prod.swap_injective.injOn] at e'
  unfold discrepancy
  rw [← hL,two_mul]
  refine le_trans ?_ (add_le_add e e')
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  change τ p.1*τ p.2*both n m p.1 p.2 s ≤ _+τ p.2*τ p.1*mass n m p.2 p.1 s
  rw [split_mass,mul_add,mul_comm (τ p.2) (τ p.1)]

set_option maxHeartbeats 1600000 in
theorem eventual_pair (A: ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n: ℕ in atTop, discrepancy n ≤ C*n/(1+Real.log n)^A := by
  obtain ⟨C,hC,hr⟩ := uniform (⌈A⌉₊+8)
  refine ⟨2*(C+1),by positivity,?_⟩
  have hl : Tendsto (fun n: ℕ => 1+Real.log n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1:ℕ),hl.eventually scales,
    hl.eventually (poly_small (2^601:ℕ)),hl.eventually (poly_small (⌈A⌉₊+8)),hl.eventually hr,hl.eventually (eventually_ge_atTop 6),
    tendsto_natCast_atTop_atTop.eventually (smalllog (1/2) 2 (by norm_num) (by norm_num))]
    with n hn0 eL ht hk hh hn he
  let L := 1+Real.log n
  change 6 ≤ L at hn
  have hl0 : 0 < L := by linarith
  have hu : L ≤ √(n:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact le_trans (show L ≤ 2*Real.log n by unfold L at *; linarith) he
  have hpow : L^A ≤ L^⌈A⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil A)
  refine (global_pair rfl hn hu hC hh hn0 eL ht hk).trans ?_
  calc
    _ = 2*(C+1)*n/L^⌈A⌉₊ := by
      rw [pow_add]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < L^A) hpow

end
end TwoSieve


set_option maxHeartbeats 1600000 in
theorem tlsMaintt04 : (
open scoped Classical in
let F := fun p : ℕ => if Nat.Prime p then Real.log p else 0
let τ := fun a : ℕ => (a.divisors.card:ℝ)
∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n → Even n →
 let L := 1 + Real.log n
 let m := ⌊(n:ℝ)/L^12⌋₊
 let U := Finset.Icc 1 n
 let W := ∏ r ∈ U.filter (fun r => Nat.Prime r ∧ (r:ℝ) ≤ Real.exp (L^((1:ℝ)/10))), r
 let P := (U ×ˢ U).filter fun ab =>
   n < ab.1^4 ∧ (ab.1:ℝ)*Real.exp (L^((3:ℝ)/50)) < ab.2 ∧ ab.2^3 ≤ n ∧
   Nat.gcd ab.1 ab.2 ∣ n
 let H := fun a b : ℕ => (U ×ˢ U).filter fun pq =>
   let p := pq.1
   let q := pq.2
   a*p + b*q = n ∧ m < a*p ∧ a*p + m < n ∧ p ≠ q ∧ n < p^2 ∧ n < q^2 ∧
    Nat.Coprime (p*q) W
 let D := fun a b : ℕ =>
   let g := Nat.gcd a b
   let ρ := fun d : ℕ => if Nat.Coprime (n/g) d then ((W*d:ℕ):ℝ)/Nat.totient (W*d) else 0
   let E := H a b
   |(∑ pq ∈ E, F pq.1) - E.card * ρ (b/g)| + |(∑ pq ∈ E, F pq.2) - E.card * ρ (a/g)|
 (∑ ab ∈ P,τ ab.1 * τ ab.2 * D ab.1 ab.2) ≤ C*n/L^A
) := by
  intro _ _ A _
  obtain ⟨C,hC,h⟩ := TwoSieve.eventual_pair A
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp h
  let f := fun i : ℕ => |TwoSieve.discrepancy i * (1+Real.log i)^A / i|
  let M := ∑ i ∈ Finset.range N, f i
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C+M,by positivity,?_⟩
  intro n hn _
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0:ℝ) < n := by linarith
  have hl0 : 0 < 1 + Real.log n := by linarith [Real.log_nonneg hn']
  change TwoSieve.discrepancy n ≤ (C+M)*n/(1+Real.log n)^A
  by_cases he : N ≤ n
  · exact (hN n he).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hn0.le) (by positivity))
  · rw [le_div_iff₀ (by positivity),← div_le_iff₀ hn0]
    have hmn : f n ≤ M := Finset.single_le_sum (f:=f) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega : n < N))
    exact (le_abs_self _).trans (hmn.trans (by linarith))



theorem Conjectures.TriangleLogSaving.Tt04 : (open scoped Classical in
let F := fun p : ℕ => if Nat.Prime p then Real.log p else 0
let τ := fun a : ℕ => (a.divisors.card:ℝ)
∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n → Even n →
 let L := 1 + Real.log n
 let m := ⌊(n:ℝ)/L^12⌋₊
 let U := Finset.Icc 1 n
 let W := ∏ r ∈ U.filter (fun r => Nat.Prime r ∧ (r:ℝ) ≤ Real.exp (L^((1:ℝ)/10))), r
 let P := (U ×ˢ U).filter fun ab =>
   n < ab.1^4 ∧ (ab.1:ℝ)*Real.exp (L^((3:ℝ)/50)) < ab.2 ∧ ab.2^3 ≤ n ∧
   Nat.gcd ab.1 ab.2 ∣ n
 let H := fun a b : ℕ => (U ×ˢ U).filter fun pq =>
   let p := pq.1
   let q := pq.2
   a*p + b*q = n ∧ m < a*p ∧ a*p + m < n ∧ p ≠ q ∧ n < p^2 ∧ n < q^2 ∧
    Nat.Coprime (p*q) W
 let D := fun a b : ℕ =>
   let g := Nat.gcd a b
   let ρ := fun d : ℕ => if Nat.Coprime (n/g) d then ((W*d:ℕ):ℝ)/Nat.totient (W*d) else 0
   let E := H a b
   |(∑ pq ∈ E, F pq.1) - E.card * ρ (b/g)| + |(∑ pq ∈ E, F pq.2) - E.card * ρ (a/g)|
 (∑ ab ∈ P,τ ab.1 * τ ab.2 * D ab.1 ab.2) ≤ C*n/L^A) := by
  exact tlsMaintt04
