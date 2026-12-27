import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovMaximal

namespace TwoSieve
open Finset
noncomputable section

def τ (n : ℕ) : ℝ := n.divisors.card

theorem tau_nn (n : ℕ) : 0 ≤ τ n := by unfold τ; positivity

theorem tau_mul (a b : ℕ) : τ (a*b) ≤ τ a * τ b := by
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

def wt (k n : ℕ) := τ n ^ k / (n:ℝ)

theorem wt_nn (k n : ℕ) : 0 ≤ wt k n :=
  div_nonneg (pow_nonneg (tau_nn _) _) (Nat.cast_nonneg _)

theorem wt_step (k n : ℕ) : wt (k+1) n ≤ ∑ d ∈ n.divisors, wt k d * wt k (n/d) := by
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

theorem wt_bound (k n : ℕ) :
    (∑ i ∈ Icc 1 n, wt k i) ≤ (1 + Real.log n)^(2^k : ℕ) := by
  induction k with
  | zero =>
    have h := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at h
    simpa [wt] using h
  | succ k ih =>
    let S := (Icc 1 n).sigma (fun i => i.divisors)
    let f := fun p : Σ _ : ℕ, ℕ => (p.2,p.1/p.2)
    have mf (p) (h : p ∈ S) :
        f p ∈ Icc 1 n ×ˢ Icc 1 n ∧ p.2 * (p.1 / p.2) = p.1 := by
      obtain ⟨hi,hd⟩ := mem_sigma.mp h
      obtain ⟨hp,hp'⟩ := mem_Icc.mp hi
      have hh := (Nat.mem_divisors.mp hd).1
      have hl := Nat.le_of_dvd hp hh
      have hk := Nat.pos_of_dvd_of_pos hh hp
      exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hl.trans hp'⟩,
        mem_Icc.mpr ⟨Nat.div_pos hl hk,(Nat.div_le_self ..).trans hp'⟩⟩,Nat.mul_div_cancel' hh⟩
    calc
      _ ≤ ∑ i ∈ Icc 1 n, ∑ d ∈ i.divisors, wt k d * wt k (i/d) :=
        sum_le_sum fun i _ => wt_step k i
      _ = ∑ p ∈ S.image f, wt k p.1 * wt k p.2 := by
        rw [sum_image]
        · exact (sum_sigma' _ _ _)
        intro p hp q hq e
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        have eq : p.1 = q.1 := by
          rw [← (mf p hp).2,← (mf q hq).2]
          exact congrArg₂ (· * ·) e1 e2
        exact Sigma.ext eq (heq_of_eq e1)
      _ ≤ ∑ p ∈ Icc 1 n ×ˢ Icc 1 n, wt k p.1 * wt k p.2 := by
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

def pr (s : Finset ℕ) := ∏ p ∈ s, p
def sg (s : Finset ℕ) : ℝ := (-1)^s.card
def primes (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p

theorem primes.mono {s t : Finset ℕ} (hs : primes s) (ht : t ⊆ s) : primes t :=
  fun p hp => hs p (ht hp)

theorem primes.pos {s : Finset ℕ} (hs : primes s) : 0 < pr s :=
  prod_pos fun p hp => (hs p hp).pos

theorem primes.det {s : Finset ℕ} (hs : primes s) : (pr s).primeFactors = s :=
  Nat.primeFactors_prod hs

theorem pr_dvd {s t : Finset ℕ} (ht : t ⊆ s) : pr t ∣ pr s :=
  prod_dvd_prod_of_subset _ _ _ ht

theorem primes.rough {s : Finset ℕ} (hs : primes s) (x : ℕ) :
    x.Coprime (pr s) ↔ ∀ p ∈ s, ¬ p ∣ x := by
  rw [pr, Nat.coprime_prod_right_iff]
  exact forall_congr' fun p => forall_congr' fun hp =>
    Nat.coprime_comm.trans (hs p hp).coprime_iff_not_dvd

theorem primes.all {s : Finset ℕ} (hs : primes s) (x : ℕ) :
    pr s ∣ x ↔ ∀ p ∈ s, p ∣ x := by
  refine ⟨fun h p hp => dvd_trans (dvd_prod_of_mem (fun n : ℕ => n) hp) h,fun h => ?_⟩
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

theorem abs_sg (s : Finset ℕ) : |sg s| = 1 := by simp [sg]

theorem primes.mobius {s : Finset ℕ} (hs : primes s) (x : ℕ) :
    (if x.Coprime (pr s) then (1:ℝ) else 0) =
      ∑ t ∈ s.powerset, if pr t ∣ x then sg t else 0 := by
  let f := fun p : ℕ => if p ∣ x then (-1:ℝ) else 0
  calc
    _ = ∏ p ∈ s, (1+f p) := by
      simp only [hs.rough]
      split
      · next h => exact (prod_eq_one fun p hp => by simp [f,h p hp]).symm
      · next h =>
        push Not at h
        obtain ⟨p,hp,hx⟩ := h
        exact (prod_eq_zero hp (by simp [f,hx])).symm
    _ = _ := by
      rw [prod_one_add]
      refine sum_congr rfl fun t ht => ?_
      have hh := hs.mono (mem_powerset.mp ht)
      simp only [hh.all]
      split
      · next h =>
        simp only [f]
        rw [prod_congr rfl (g := fun _ => (-1:ℝ)) (fun p hp => ite_eq_left (h p hp)),prod_const]
        rfl
      · next h =>
        push Not at h
        obtain ⟨p,hp,hx⟩ := h
        exact prod_eq_zero hp (by simp [f,hx])

theorem primes.density {s : Finset ℕ} (hs : primes s) :
    (∑ t ∈ s.powerset, sg t / pr t) = (pr s).totient / (pr s:ℝ) := by
  have e : ((pr s).totient : ℝ) = (pr s : ℝ) * ∏ p ∈ s, (1 - (p:ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) (Nat.totient_eq_mul_prod_factors (pr s))
    rw [hs.det] at h
    push_cast at h
    exact h
  rw [e,mul_div_cancel_left₀ _ (by exact_mod_cast hs.pos.ne')]
  simp_rw [sub_eq_add_neg]
  rw [prod_one_add]
  refine sum_congr rfl fun t _ => ?_
  rw [sg,pr,Nat.cast_prod,div_eq_mul_inv,prod_neg,prod_inv_distrib]

def rho (m : ℕ) : ℝ := m / (m.totient : ℝ)
def away (s : Finset ℕ) (m : ℕ) := s.filter fun p => ¬ p ∣ m

theorem away_sub (s : Finset ℕ) (m : ℕ) : away s m ⊆ s := filter_subset _ _

theorem primes.copAway {s : Finset ℕ} (hs : primes s) (m : ℕ) :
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

theorem primes.splitRho {s : Finset ℕ} (hs : primes s) {m : ℕ} (hm : 0 < m) :
    rho (pr s*m) = rho m * rho (pr (away s m)) := by
  let u := away s m
  let v := s.filter fun p => p ∣ m
  have hu := hs.mono (away_sub s m)
  have hv : primes v := hs.mono (filter_subset _ _)
  have hv' := (hv.all m).mpr fun p h => (mem_filter.mp h).2
  have e : pr s*m = m*pr u*pr v := by
    have he : pr v * pr u = pr s := prod_filter_mul_prod_filter_not s (fun p => p ∣ m) _
    rw [← he]
    ring
  rw [e,rho_stable (Nat.mul_pos hm hu.pos) (dvd_mul_of_dvd_left hv' _)]
  unfold rho
  rw [Nat.totient_mul (hs.copAway m),Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

theorem primes.correct {s : Finset ℕ} (hs : primes s) {m : ℕ} (hm : 0 < m) (X : ℝ) :
    rho (pr s*m) * (∑ t ∈ (away s m).powerset, sg t * (X/((m:ℝ)*pr t))) =
      X/(m.totient:ℝ) := by
  have hu := hs.mono (away_sub s m)
  have ht := Nat.totient_pos.mpr hu.pos
  have h := hu.density
  have eq : (∑ t ∈ (away s m).powerset, sg t * (X/((m:ℝ)*pr t))) =
      X / (m:ℝ) * ((pr (away s m)).totient / (pr (away s m):ℝ)) := by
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

def ap (N m a : ℕ) := (Icc 1 N).filter (fun p => Nat.ModEq m p a)

theorem ap_card (N m a : ℕ) (hm : 0 < m) :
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
end TwoSieve
namespace TwoSieve
open Finset
noncomputable section

theorem congr_away {s : Finset ℕ} (hs : primes s) {m x : ℕ} (hx : x.Coprime m) :
    x.Coprime (pr s) ↔ x.Coprime (pr (away s m)) := by
  refine ⟨fun h => h.of_dvd_right (pr_dvd (away_sub s m)), ?_⟩
  rw [hs.rough, (hs.mono (away_sub s m)).rough]
  intro h p hp hpx
  exact h p (mem_filter.mpr ⟨hp,fun hpm =>
    (hs p hp).not_dvd_one (hx.gcd_eq_one ▸ Nat.dvd_gcd hpx hpm)⟩) hpx

theorem ap_crt (N m a d : ℕ) (hd : m.Coprime d) :
    ((ap N m a).filter (fun p => d ∣ p)) = ap N (m*d) (Nat.chineseRemainder hd a 0) := by
  ext p
  simp only [ap,mem_filter,← Nat.modEq_zero_iff_dvd, and_assoc]
  refine and_congr_right fun _ => ⟨fun h => Nat.chineseRemainder_modEq_unique hd h.1 h.2, ?_⟩
  intro h
  obtain ⟨ha,hb⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hd).mpr h
  exact ⟨ha.trans (Nat.chineseRemainder hd a 0).property.1,
    hb.trans (Nat.chineseRemainder hd a 0).property.2⟩

theorem rough_ap {s : Finset ℕ} (hs : primes s) (N m a : ℕ) (hm : 0 < m)
    (ha : a.Coprime m) :
    |rho (pr s*m) * (((ap N m a).filter (fun p => p.Coprime (pr s))).card:ℝ) -
      N/(m.totient:ℝ)| ≤ rho (pr s*m) * (2:ℝ)^s.card := by
  let u := away s m
  have hu := hs.mono (away_sub s m)
  have eq : (((ap N m a).filter (fun p => p.Coprime (pr s))).card:ℝ) =
      ∑ t ∈ u.powerset, sg t * (((ap N m a).filter (fun p => pr t ∣ p)).card:ℝ) := by
    calc
      _ = ∑ p ∈ ap N m a, if p.Coprime (pr s) then (1:ℝ) else 0 := by rw [← sum_filter]; simp
      _ = ∑ p ∈ ap N m a, ∑ t ∈ u.powerset, if pr t ∣ p then sg t else 0 := by
        refine sum_congr rfl fun p hp => ?_
        have h : p.Coprime m := by
          rw [Nat.Coprime, ((mem_filter.mp hp).2).gcd_eq]
          exact ha
        simp only [congr_away hs h,hu.mobius,u]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [eq,← hs.correct hm N, ← mul_sub,abs_mul,abs_of_pos (rho_pos (Nat.mul_pos hs.pos hm)),
    ← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (rho_pos (Nat.mul_pos hs.pos hm)).le
  calc
    _ ≤ ∑ _t ∈ u.powerset, (1:ℝ) := by
      apply le_trans (abs_sum_le_sum_abs ..)
      refine sum_le_sum fun t ht => ?_
      have ht' := (hs.copAway m).of_dvd_right (pr_dvd (mem_powerset.mp ht))
      have hpos := (hu.mono (mem_powerset.mp ht)).pos
      rw [← mul_sub,abs_mul,abs_sg,one_mul,ap_crt _ _ _ _ ht',← Nat.cast_mul]
      exact ap_card _ _ _ (Nat.mul_pos hm hpos)
    _ ≤ _ := by
      simp only [sum_const,card_powerset,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (card_le_card (away_sub s m))
end
end TwoSieve
namespace TwoSieve
open Finset LixiangAnalyticNumberTheory.PrimeDistribution
noncomputable section

def F (p : ℕ) : ℝ := if p.Prime then Real.log p else 0

def Ae (x : ℝ) (q : ℕ) := maximalPsiAPError x q + ((Real.log 4+4)*3)*Real.sqrt x
def Cr (x L : ℝ) (q : ℕ) := (L + τ q) * (x/q) + L
def E (x L : ℝ) (q : ℕ) := min (Ae x q) (Cr x L q)

theorem rho_le_tau (q : ℕ) (hq : 0 < q) : rho q ≤ τ q := by
  have ht := Nat.totient_pos.mpr hq
  have h : q ≤ q.divisors.card * q.totient := by
    calc
      _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _d ∈ q.divisors, q.totient :=
        sum_le_sum fun d hd => Nat.le_of_dvd ht (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
      _ = _ := by simp
  rw [rho,div_le_iff₀ (by positivity),τ]
  exact_mod_cast h

theorem F_bound (p : ℕ) {L : ℝ} (hl : 0 ≤ L) (h : Real.log p ≤ L) : |F p| ≤ L := by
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

theorem thetaAP_ap (N m a : ℕ) :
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
  have e : (N:ℝ)/m.totient ≤ τ m * (x/m) := by
    calc
      _ ≤ x/m.totient := div_le_div_of_nonneg_right hn (by positivity)
      _ = rho m * (x/m) := by rw [rho]; field_simp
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
open Finset
noncomputable section

def clean (N m a : ℕ) (s : Finset ℕ) :=
  (ap N m a).filter (fun p => p.Coprime (pr s))

def slice (u v m a : ℕ) (s : Finset ℕ) :=
  (clean v m a s).filter (fun p => u < p)

theorem ap_mono (u v m a : ℕ) (h : u ≤ v) : ap u m a ⊆ ap v m a :=
  fun _ hp => mem_filter.mpr ⟨Icc_subset_Icc_right h (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

theorem slice_card (u v m a : ℕ) (s : Finset ℕ) (h : u ≤ v) :
    ((slice u v m a s).card:ℝ) = ((clean v m a s).card:ℝ) - ((clean u m a s).card:ℝ) := by
  have e : slice u v m a s = clean v m a s \ clean u m a s := by
    ext p
    simp only [slice,clean,ap,mem_sdiff,mem_filter,mem_Icc]
    grind
  have sub : clean u m a s ⊆ clean v m a s :=
    fun _ hp => mem_filter.mpr ⟨ap_mono _ _ _ _ h (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  rw [e,card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]

theorem slice_sum {u v m a : ℕ} {s : Finset ℕ} (hs : primes s) (h : u ≤ v)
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

theorem slice_bound {x L : ℝ} {u v m a : ℕ} {s : Finset ℕ} (hs : primes s) (h : u ≤ v)
    (cut : ∀ p ∈ s, p ≤ u) (hv : (v:ℝ) ≤ x)
    (hL : Real.log x ≤ L) (hl : 0 ≤ L) (hm : 0 < m) (ha : a.Coprime m) :
    |∑ p ∈ slice u v m a s, (F p - rho (pr s*m))| ≤
      2*E x L m + 2*rho (pr s*m)*2^s.card := by
  have diff (t : ℕ) (ht : t ≤ v) :
      |(∑ p ∈ ap t m a, F p) - ((clean t m a s).card:ℝ) * rho (pr s*m)| ≤
          E x L m + rho (pr s*m)*2^s.card := by
    rw [mul_comm]
    have f := error_ap ((Nat.cast_le.mpr ht).trans hv) hL hl hm ha
    have g := rough_ap hs t m a hm ha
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

def row (n m a b : ℕ) (s : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun z =>
    a*z.1 + b*z.2 = n ∧ m < a*z.1 ∧ m < b*z.2 ∧ z.1 ≠ z.2 ∧
      n < z.1^2 ∧ n < z.2^2 ∧ z.1.Coprime (pr s)

def lo (n m a : ℕ) := max (m / a) n.sqrt
def hi (n m a b : ℕ) := (n - max (m+1) (b*(n.sqrt+1))) / a

theorem high {n m a b p : ℕ} (ha : 0 < a) (hp : 0 < p) :
    p ≤ hi n m a b ↔ a*p + max (m+1) (b*(n.sqrt+1)) ≤ n := by
  rw [hi,Nat.le_div_iff_mul_le ha,mul_comm p]
  have := Nat.mul_pos ha hp
  omega

theorem low {n m a p : ℕ} (ha : 0 < a) :
    lo n m a < p ↔ m < a*p ∧ n < p^2 := by
  rw [lo,max_lt_iff,Nat.div_lt_iff_lt_mul ha,mul_comm p,Nat.sqrt_lt']

variable {n m a b p q d g A w N : ℕ} {s : Finset ℕ}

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

structure Factors (a b n g A w N : ℕ) : Prop where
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
variable {n m a b p q d g A w N : ℕ} {s : Finset ℕ}

def part (n m a b : ℕ) (s : Finset ℕ) (d : ℕ) :=
  (row n m a b s).filter fun z => d ∣ z.2

namespace Factors
variable (z : Factors a b n g A w N)
include z

theorem fiber (h0 : (p,q) ∈ part n m a b s d) (hd : A.Coprime d) (f : ℕ → ℝ) :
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

variable {n m a b p q d g A w N : ℕ} {s : Finset ℕ} {x L : ℝ}

def keep (n m a b : ℕ) (s : Finset ℕ) :=
  (row n m a b s).filter fun z => z.2.Coprime (pr s)

def offset (s : Finset ℕ) (L : ℝ) (w : ℕ) :=
  2 * rho (pr s*w) * 2^s.card + (L + rho (pr s*w))

def bill (s : Finset ℕ) (x L : ℝ) (w : ℕ) :=
  ∑ t ∈ s.powerset, (2 * E x L (w * pr t) + offset s L w)

theorem charge_nn (hs : primes s) (hx : 0 ≤ x) (hl : 0 ≤ L) (hw : 0 < w)
    {t : Finset ℕ} (ht : t ∈ s.powerset) :
    0 ≤ 2 * E x L (w * pr t) + offset s L w := by
  have he := E_nn hx hl (Nat.mul_pos hw (hs.mono (mem_powerset.mp ht)).pos)
  have hr := rho_pos (Nat.mul_pos hs.pos hw)
  unfold offset
  positivity

theorem bill_nn (hs : primes s) (hx : 0 ≤ x) (hl : 0 ≤ L) (hw : 0 < w) :
    0 ≤ bill s x L w := sum_nonneg fun _ ht => charge_nn hs hx hl hw ht

theorem omit_point (V : Finset ℕ) (r : ℕ) (hr : 0 < r) (n : ℕ) (f : ℕ → ℝ) (B : ℝ)
    (hb : 0 ≤ B) (hf : ∀ p ∈ V, |f p| ≤ B) :
    |∑ p ∈ V.filter (fun p => r*p ≠ n), f p| ≤ |∑ p ∈ V, f p| + B := by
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

structure Window (n m a : ℕ) (s : Finset ℕ) (x L : ℝ) : Prop where
  hs : primes s
  cut : ∀ p ∈ s, p ≤ lo n m a
  hx : 0 ≤ x
  hv : (↑(n/a:ℕ):ℝ) ≤ x
  hL : Real.log x ≤ L
  hl : 0 ≤ L

namespace Factors
variable (z : Factors a b n g A w N)
include z

theorem part_cost (win : Window n m a s x L) (hc : N.Coprime w)
    (t : Finset ℕ) (ht : t ∈ (away s A).powerset) :
    |∑ v ∈ part n m a b s (pr t), (F v.1 - rho (pr s*w))| ≤
      2 * E x L (w*pr t) + offset s L w := by
  have hsub := (mem_powerset.mp ht).trans (away_sub s A)
  have hd := (win.hs.mono hsub).pos
  have had := (win.hs.copAway A).of_dvd_right (pr_dvd (mem_powerset.mp ht))
  by_cases e : (part n m a b s (pr t)).Nonempty
  · obtain ⟨⟨p,q⟩,hp⟩ := e
    obtain ⟨he,_,hlo,hhi,hpc,_⟩ := (row_mem z.apos z.bpos).mp (mem_filter.mp hp).1
    have hcp := Nat.coprime_mul_iff_right.mpr
      ⟨(z.rcop he).mpr hc,hpc.of_dvd_right (pr_dvd hsub)⟩
    have hub : (hi n m a b : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.sub_le n _))).trans win.hv
    have rr : rho (pr s * (w*pr t)) = rho (pr s*w) := by
      rw [← mul_assoc,rho_stable (Nat.mul_pos win.hs.pos z.hw) (dvd_mul_of_dvd_left (pr_dvd hsub) _)]
    have est := slice_bound win.hs (hlo.le.trans hhi) win.cut hub win.hL win.hl (Nat.mul_pos z.hw hd) hcp
    rw [rr] at est
    have hr := rho_pos (Nat.mul_pos win.hs.pos z.hw)
    have hl := win.hl
    rw [z.fiber hp had (fun i => F i - rho (pr s*w)),offset,← add_assoc]
    refine (omit_point _ _ (Nat.add_pos_left z.apos b) _ _ _ (by positivity) ?_).trans
      (add_le_add est le_rfl)
    intro r h
    have hh := mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    refine (abs_sub ..).trans (add_le_add ?_ (abs_of_pos hr).le)
    exact F_bound _ hl ((Real.log_le_log (by exact_mod_cast hh.1) ((Nat.cast_le.mpr hh.2).trans hub)).trans win.hL)
  · rw [not_nonempty_iff_eq_empty.mp e,sum_empty,abs_zero]
    exact charge_nn win.hs win.hx win.hl z.hw (mem_powerset.mpr hsub)

theorem one_side (win : Window n m a s x L) (hw : w ≤ n.sqrt) :
    |(∑ v ∈ keep n m a b s, F v.1) - (keep n m a b s).card *
      (if N.Coprime w then rho (pr s*w) else 0)| ≤ bill s x L w := by
  have nn := bill_nn win.hs win.hx win.hl z.hw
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
  let f := fun v : ℕ × ℕ => F v.1 - rho (pr s*w)
  have hh : (∑ v ∈ keep n m a b s, f v) =
      ∑ t ∈ (away s A).powerset, sg t * ∑ v ∈ part n m a b s (pr t), f v := by
    simp only [part,mul_sum,sum_filter,keep,mul_ite,mul_zero]
    rw [sum_comm (s := (away s A).powerset)]
    refine sum_congr rfl ?_
    rintro ⟨i,j⟩ hij
    have hj := ((row_mem z.apos z.bpos).mp hij).1
    have hu := (win.hs.mono (away_sub s A)).mobius j
    have e1 := z.qcop hj he hq win.hs
    have e2 := congrArg (· * f (i,j)) hu
    simpa only [sum_mul,ite_mul,one_mul,zero_mul,e1] using e2
  have ee : (∑ v ∈ keep n m a b s, F v.1) - (keep n m a b s).card * rho (pr s*w) =
      ∑ v ∈ keep n m a b s, f v := by simp [f,sum_sub_distrib]
  rw [ee,hh]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun t => 2 * E x L (w*pr t) + offset s L w) ?_).trans ?_)
  · intro t ht
    rw [abs_mul,abs_sg,one_mul]
    exact z.part_cost win hc t ht
  · exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (away_sub s A))
      (fun _ ht _ => charge_nn win.hs win.hx win.hl z.hw ht)

end Factors
end
end TwoSieve

namespace TwoSieve
open Finset
noncomputable section

theorem tau_one {d : ℕ} (hd : 0 < d) : 1 ≤ τ d := by
  unfold τ
  exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hd.ne'⟩⟩)

theorem tau_mono {a b : ℕ} (h : a ∣ b) (hb : 0 < b) : τ a ≤ τ b := by
  unfold τ
  exact Nat.cast_le.mpr (card_le_card (fun _ hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans h,hb.ne'⟩))

theorem rho_pr {s : Finset ℕ} (hs : primes s) {B : ℕ} (hB : 0 < B) (h : ∀ p ∈ s, p ≤ B) :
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

theorem rho_cost {s : Finset ℕ} {w : ℕ} {L : ℝ} (hs : primes s) (hw : 0 < w)
    (hL : 1 ≤ L) (h : ∀ p ∈ s, (p:ℝ) ≤ L) :
    rho (pr s * w) ≤ τ w * L := by
  rw [hs.splitRho hw]
  refine mul_le_mul (rho_le_tau w hw) ?_ (rho_pos (hs.mono (away_sub s w)).pos).le (tau_nn w)
  have hl : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by simpa using hL)
  exact (rho_pr (hs.mono (away_sub s w)) hl fun p hp =>
    Nat.le_floor (h p (away_sub s w hp))).trans (Nat.floor_le (by linarith))

theorem tau_pr {s : Finset ℕ} (hs : primes s) : τ (pr s) ≤ 2^s.card := by
  induction s using Finset.induction_on with
  | empty => simp [τ,pr]
  | @insert p s hp ih =>
    have h := hs p (mem_insert_self ..)
    have e : τ p = 2 := by simp [τ,h.divisors,Ne.symm h.ne_one]
    rw [show pr (insert p s) = p*pr s from prod_insert hp,card_insert_of_notMem hp,pow_succ']
    refine (tau_mul ..).trans ?_
    rw [e]
    exact mul_le_mul_of_nonneg_left (ih (hs.mono (subset_insert ..))) (by norm_num)

theorem offset_cost {s : Finset ℕ} {w : ℕ} {L : ℝ} (hs : primes s) (hw : 0 < w)
    (hL : 1 ≤ L) (h : ∀ p ∈ s, (p:ℝ) ≤ L) :
    offset s L w ≤ 4 * τ w * L * 2^s.card := by
  have hr := rho_cost hs hw hL h
  have hp : 1 ≤ (2:ℝ)^s.card := one_le_pow₀ (by norm_num)
  have hl : 0 ≤ L := by linarith
  have ht := tau_one hw
  have ha := mul_le_mul_of_nonneg_right ht hl
  have h1 := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (2:ℝ)^s.card)
  have h2 := mul_le_mul_of_nonneg_left hp (mul_nonneg (tau_nn w) hl)
  unfold offset
  linarith
end
end TwoSieve

namespace TwoSieve
open Finset LixiangAnalyticNumberTheory.PrimeDistribution
noncomputable section

theorem wt_bound_up {n : ℕ} {L : ℝ} (h : 1 + Real.log n ≤ L) (k : ℕ) :
    (∑ i ∈ Icc 1 n, wt k i) ≤ L^(2^k : ℕ) := by
  have hn : 0 ≤ Real.log n := by
    by_cases e : n = 0
    · simp [e]
    exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero e)
  exact (wt_bound k n).trans (pow_le_pow_left₀ (by linarith) h _)

theorem crude {x L : ℝ} {q : ℕ} (hl : 1 ≤ L) (hx : 0 ≤ x) (hq : 0 < q) :
    E x L q ≤ 2 * L * τ q * (x/q) + L := by
  have hp := tau_one hq
  refine (min_le_right ..).trans (add_le_add_left ?_ _)
  have e : L + τ q ≤ 2*L*τ q := by nlinarith
  exact mul_le_mul_of_nonneg_right e (by positivity)

theorem wt_est {x L : ℝ} {q : ℕ} (hl : 1 ≤ L) (hx : (q:ℝ) ≤ x) (hq : 0 < q)
    {D : ℝ} (hd : 0 < D) :
    τ q ^ 2 * E x L q ≤ D * Ae x q + (3*L*x/D) * wt 5 q := by
  have hx0 := (Nat.cast_nonneg q).trans hx
  have hl0 : 0 ≤ L := by linarith
  have ht := tau_one hq
  have ht0 := tau_nn q
  have hm := E_nn hx0 hl0 hq
  have ha : 0 ≤ Ae x q := hm.trans (min_le_left ..)
  rcases le_total (τ q^2) D with h|h
  · exact (mul_le_mul h (min_le_left ..) hm hd.le).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (wt_nn ..)))
  refine le_add_of_nonneg_of_le (mul_nonneg hd.le ha) ?_
  have h1 : 1 ≤ x/q := (one_le_div (by positivity : 0 < (q:ℝ))).mpr hx
  have h2 : E x L q ≤ 3*L*τ q*(x/q) := by
    have e : 1 ≤ τ q * (x/q) := one_le_mul_of_one_le_of_one_le ht h1
    nlinarith only [crude hl hx0 hq,mul_le_mul_of_nonneg_left e hl0]
  calc
    _ ≤ τ q ^ 2 * (3 * L * τ q * (x/q)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (3*L*x/τ q^2) * wt 5 q := by
      unfold wt
      have hp : 0 < τ q := by linarith
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hd h) (wt_nn ..)

theorem wt_bv {x L D Q : ℝ} (hl : 1 ≤ L) (hx : 2 ≤ x) (hd : 0 < D)
    (hq : 1 ≤ Q) (hu : Q ≤ x) (hlog : 1+Real.log x ≤ L) :
    (∑ q ∈ Icc 1 ⌊Q⌋₊, τ q ^ 2 * E x L q) ≤
      D * ((∑ q ∈ Icc 1 ⌊Q⌋₊, maximalPsiAPError x q) +
        Q * (((Real.log 4+4)*3)*Real.sqrt x)) + (3*L*x/D) * L^32 := by
  have hx0 : 0 ≤ x := by linarith
  have hl0 : 0 ≤ L := by linarith
  have hh : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa using hq)
  have hu' := Nat.floor_le (show 0 ≤ Q by linarith)
  have e := wt_bound_up (n:=⌊Q⌋₊) (L:=L)
    ((add_le_add_right (Real.log_le_log (by exact_mod_cast hh) (hu'.trans hu)) _).trans hlog) 5
  refine (sum_le_sum fun q h => wt_est hl ((Nat.cast_le.mpr (mem_Icc.mp h).2).trans (hu'.trans hu))
    (mem_Icc.mp h).1 hd).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  apply add_le_add _ (mul_le_mul_of_nonneg_left e (by positivity))
  apply mul_le_mul_of_nonneg_left _ hd.le
  unfold Ae
  rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu' (by positivity))

end
end TwoSieve

namespace TwoSieve
open Finset
noncomputable section

variable {s : Finset ℕ} {x L D : ℝ} {z : ℕ}

theorem inside_bound (hs : primes s) (hx : 0 ≤ x) (hl : 0 ≤ L)   :
    (∑ w ∈ Icc 1 z, τ w * ∑ t ∈ s.powerset with (pr t:ℝ) ≤ D, E x L (w * pr t)) ≤
      ∑ q ∈ Icc 1 ⌊z*D⌋₊, τ q ^ 2 * E x L q := by
  let V := s.powerset.filter fun t => (pr t:ℝ) ≤ D
  let M := (Icc 1 z) ×ˢ V
  let Q := ⌊z*D⌋₊
  let R := (Icc 1 Q).sigma Nat.divisors
  let f : ℕ × Finset ℕ → Σ _ : ℕ, ℕ := fun p => ⟨p.1*pr p.2,p.1⟩
  have good (p) (hp : p ∈ M) : f p ∈ R := by
    obtain ⟨hw,ht⟩ := mem_product.mp hp
    obtain ⟨hw,hw'⟩ := mem_Icc.mp hw
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht
    have h := Nat.mul_pos hw (hs.mono (mem_powerset.mp ht)).pos
    have h' : p.1 * pr p.2 ≤ Q := Nat.le_floor (by
      rw [Nat.cast_mul]
      exact mul_le_mul (Nat.cast_le.mpr hw') ht' (by positivity) (by positivity))
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨h,h'⟩,Nat.mem_divisors.mpr ⟨dvd_mul_right ..,h.ne'⟩⟩
  have inj : Set.InjOn f M := by
    intro p hp q hq he
    have hp' := hs.mono (mem_powerset.mp (mem_filter.mp (mem_product.mp hp).2).1)
    have hq' := hs.mono (mem_powerset.mp (mem_filter.mp (mem_product.mp hq).2).1)
    have e : p.1 = q.1 := congrArg (fun t => t.2) he
    have e' : p.1 * pr p.2 = q.1 * pr q.2 := congrArg Sigma.fst he
    rw [← e] at e'
    have he' := Nat.eq_of_mul_eq_mul_left (mem_Icc.mp (mem_product.mp hp).1).1 e'
    exact Prod.ext e (hp'.det.symm.trans ((congrArg Nat.primeFactors he').trans hq'.det))
  calc
    _ ≤ ∑ p ∈ M, τ (f p).1 * E x L (f p).1 := by
      unfold M
      rw [sum_product]
      refine sum_le_sum fun w hw => ?_
      rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      have hq := Nat.mul_pos (mem_Icc.mp hw).1 (hs.mono (mem_powerset.mp (mem_filter.mp ht).1)).pos
      exact mul_le_mul_of_nonneg_right (tau_mono (dvd_mul_right ..) hq) (E_nn hx hl hq)
    _ = ∑ p ∈ M.image f, τ p.1 * E x L p.1 := by rw [sum_image inj]
    _ ≤ ∑ p ∈ R, τ p.1 * E x L p.1 := by
      refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr good) ?_
      exact fun p hp _ => mul_nonneg (tau_nn _) (E_nn hx hl (mem_Icc.mp (mem_sigma.mp hp).1).1)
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
variable {s : Finset ℕ} {L D : ℝ}

def beta : ℝ := 1/40
theorem beta_pos : 0 < beta := by norm_num [beta]

def rankBound (L D : ℝ) :=
  Real.exp (2 * L ^ beta * (1 + Real.log L)) / D ^ beta

theorem euler_aux (t : Finset ℕ) :
    (∏ p ∈ t, (2:ℝ) * (p:ℝ) ^ beta / p) =
      2^t.card * (pr t:ℝ)^beta / pr t := by
  induction t using Finset.induction_on with
  | empty => simp [pr]
  | @insert p t hp ih =>
    rw [prod_insert hp,ih,card_insert_of_notMem hp,pow_succ,
      show pr (insert p t) = p*pr t from prod_insert hp,Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]
    ring

theorem rank_bound (hs : primes s) (hl : 1 ≤ L) (h : ∀ p ∈ s, (p:ℝ) ≤ L) (hd : 0 < D) :
    (∑ t ∈ s.powerset with ¬ (pr t:ℝ) ≤ D, τ (pr t) / (pr t:ℝ)) ≤ rankBound L D := by
  let f := fun p : ℕ => (2:ℝ) * (p:ℝ)^beta / p
  have hl0 : 0 < L := by linarith
  have fbound : (∑ p ∈ s, f p) ≤ 2 * L^beta * (1 + Real.log L) := by
    have he : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by simpa using hl)
    have hsum := wt_bound_up (n:=⌊L⌋₊) (L:=1+Real.log L)
      (add_le_add_right (Real.log_le_log (by exact_mod_cast he) (Nat.floor_le hl0.le)) _) 0
    simp only [pow_zero,pow_one] at hsum
    apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by positivity))
    rw [mul_sum]
    have sub : s ⊆ Icc 1 ⌊L⌋₊ := fun p hp =>
      mem_Icc.mpr ⟨(hs p hp).one_le,Nat.le_floor (h p hp)⟩
    refine (sum_le_sum (g := fun p => 2 * L^beta * wt 0 p) ?_).trans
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
        have hm := tau_pr (hs.mono (mem_powerset.mp ht))
        have hw := Real.rpow_le_rpow hd.le (not_le.mp hd').le beta_pos.le
        rw [show (∏ p ∈ t, f p) = _ from euler_aux t,div_mul_eq_mul_div]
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
open Finset
noncomputable section

variable {s : Finset ℕ} {x L D : ℝ} {w z : ℕ}

theorem outer_est (hs : primes s) (hl : 1 ≤ L) (h : ∀ p ∈ s, (p:ℝ) ≤ L)
    (hx : 0 ≤ x) (hd : 0 < D) (hw : 0 < w) :
    (∑ t ∈ s.powerset with ¬ (pr t:ℝ) ≤ D, E x L (w*pr t)) ≤
      2*L*τ w*(x/w)*rankBound L D + 2^s.card*L := by
  have hl0 : 0 ≤ L := by linarith
  have ht := tau_nn w
  let v := s.powerset.filter fun t => ¬ (pr t:ℝ) ≤ D
  calc
    _ ≤ ∑ t ∈ v, (2*L*τ w*(x/w)*(τ (pr t)/pr t)+L) := by
      refine sum_le_sum fun t ht' => ?_
      have hp := (hs.mono (mem_powerset.mp (mem_filter.mp ht').1)).pos
      refine (crude hl hx (Nat.mul_pos hw hp)).trans ?_
      rw [Nat.cast_mul]
      apply add_le_add_left
      calc
        _ ≤ 2*L*(τ w * τ (pr t))*(x/((w:ℝ)*pr t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tau_mul ..) (by positivity))
            (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul]
      apply add_le_add (mul_le_mul_of_nonneg_left (rank_bound hs hl h hd) (by positivity))
      refine mul_le_mul_of_nonneg_right ?_ hl0
      have e : v.card ≤ 2^s.card := by rw [← card_powerset]; exact card_le_card (filter_subset _ _)
      exact_mod_cast e

theorem bill_point (hs : primes s) (hl : 1 ≤ L) (h : ∀ p ∈ s, (p:ℝ) ≤ L)
    (hx : 0 ≤ x) (hd : 0 < D) (hw : 0 < w) (hw' : w ≤ z) :
    τ w * bill s x L w ≤
       2 * (τ w * ∑ t ∈ s.powerset with (pr t:ℝ) ≤ D, E x L (w*pr t)) +
       (4*L*x*rankBound L D + 6*L*(4:ℝ)^s.card*z)*wt 2 w := by
  have ht := tau_nn w
  have h1 := tau_one hw
  have hl0 : 0 ≤ L := by linarith
  have hu : (1:ℝ) ≤ 2^s.card := one_le_pow₀ (by norm_num)
  have hw0 : (0:ℝ) < w := by positivity
  have hp : τ w ^ 2 ≤ z * wt 2 w := by
    rw [wt,← mul_div_assoc,le_div_iff₀ hw0,mul_comm (τ w^2)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw') (by positivity)
  have e := outer_est hs hl h hx hd hw
  have c := offset_cost hs hw hl h
  unfold bill
  rw [sum_add_distrib,← mul_sum,sum_const,card_powerset,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat,← sum_filter_add_sum_filter_not _ (fun t => (pr t:ℝ) ≤ D)]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl e) (by norm_num))
      (mul_le_mul_of_nonneg_left c (by positivity))) ht).trans ?_
  have h2 : (2:ℝ)^s.card * τ w ≤ (4:ℝ)^s.card * τ w^2 := by
    gcongr
    · norm_num
    · nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hl0
  have h4 := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ L*(4:ℝ)^s.card)
  rw [show (4:ℝ)^s.card = (2^s.card:ℝ)^2 from by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
    at h3 h4 ⊢
  unfold wt at *
  simp only [div_eq_mul_inv] at *
  linarith only [h3,h4]

theorem bill_row (hs : primes s) (hl : 1 ≤ L) (h : ∀ p ∈ s, (p:ℝ) ≤ L)
    (hx : 0 ≤ x) (hd : 0 < D) (hz : 1+Real.log z ≤ L) :
    (∑ w ∈ Icc 1 z, τ w * bill s x L w) ≤
      2 * (∑ q ∈ Icc 1 ⌊z*D⌋₊, τ q^2 * E x L q) +
      (4*L*x*rankBound L D + 6*L*(4:ℝ)^s.card*z)*L^4 := by
  have hl0 : 0 ≤ L := by linarith
  refine (sum_le_sum fun w hw =>
    bill_point hs hl h hx hd (mem_Icc.mp hw).1 (mem_Icc.mp hw).2).trans ?_
  rw [sum_add_distrib, ← mul_sum,← mul_sum]
  have hr : 0 ≤ rankBound L D := by unfold rankBound; positivity
  exact add_le_add (mul_le_mul_of_nonneg_left (inside_bound hs hx hl0) (by norm_num))
    (mul_le_mul_of_nonneg_left (wt_bound_up hz 2) (by positivity))

end
end TwoSieve

namespace TwoSieve
open Filter Real Finset
noncomputable section

def uexp (L : ℝ) := L ^ ((3:ℝ)/50)
def cutoff (L : ℝ) := Real.exp (uexp L/4)

theorem smalllog (r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, c * Real.log L ≤ L ^ r := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_atTop hr).bound (inv_pos.mpr hc)] with L hl h
  have hl0 : 0 ≤ L := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg hl),Real.norm_of_nonneg (by positivity : 0 ≤ L ^ r)]
    at h
  exact (le_inv_mul_iff₀ hc).mp h

theorem cutoff_dominates (b : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ L : ℝ in atTop, L ^ b ≤ cutoff L := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    smalllog (3/50) (4*b+1) (by norm_num) (by positivity)] with L hl h
  rw [Real.rpow_def_of_pos (by linarith : 0 < L),cutoff,uexp,Real.exp_le_exp]
  linarith [Real.log_nonneg hl]

theorem rank_small (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, rankBound L (cutoff L) ≤ 1/L^k := by
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    smalllog (3/50-beta) (160*(4+k)) (by norm_num [beta]) (by positivity)] with L hl hh h
  have hl' : 0 < L := by linarith
  have e := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ L^beta)
  rw [← Real.rpow_add hl',add_sub_cancel] at e
  have em := Real.one_le_rpow hl beta_pos.le
  have ek := mul_le_mul_of_nonneg_left em
    (by have := Real.log_nonneg hl; positivity : 0 ≤ k * Real.log L)
  have ea := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ L ^ beta)
  unfold rankBound cutoff uexp
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← Real.exp_log (by positivity : 0 < L^k),
    ← Real.exp_add, Real.log_pow, Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
    Real.exp_le_exp]
  unfold beta at *
  linarith only [ea,ek,e]

theorem card_small :
    ∀ᶠ L : ℝ in atTop, ∀ s : Finset ℕ, primes s → (∀ p ∈ s, (p:ℝ) ≤ L) →
      (4:ℝ)^s.card ≤ Real.exp (L/12) := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  filter_upwards [Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (12*(Real.log 4+1)*Real.log 4)),
    eventually_ge_atTop (1:ℝ)] with L h h' hl
  intro s hs hp
  have e : s ⊆ Nat.primesLE ⌊L⌋₊ :=
    fun p hq => Nat.mem_primesLE.mpr ⟨Nat.le_floor (hp p hq),hs p hq⟩
  have g := card_le_card e
  rw [Nat.primesLE_card_eq_primeCounting] at g
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_exp]
  have hlog : 0 < Real.log L := lt_of_lt_of_le (by positivity) h'
  refine (mul_le_mul_of_nonneg_right ((show (s.card:ℝ) ≤ _ by exact_mod_cast g).trans h)
    h4.le).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hlog]
  nlinarith only [mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ L)]

end
end TwoSieve

namespace TwoSieve
open Filter Real Finset LixiangAnalyticNumberTheory.PrimeDistribution
noncomputable section

theorem card_error (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ s : Finset ℕ, primes s → (∀ p ∈ s, (p:ℝ) ≤ L) →
      ∀ x : ℝ, 0 < x → L/3 ≤ Real.log x → (4:ℝ)^s.card * L^k ≤ √x := by
  filter_upwards [smalllog 1 (12*k+1) (by norm_num) (by positivity), card_small,
    eventually_ge_atTop (1:ℝ)] with L h hc hl
  intro s hs hp x hx hx'
  rw [Real.rpow_one] at h
  have hl' : 0 < L := by linarith
  refine (mul_le_mul_of_nonneg_right (hc s hs hp) (by positivity : 0 ≤ L^k)).trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_exp,Real.log_pow,Real.log_sqrt hx.le]
  linarith [Real.log_nonneg hl]

theorem bv_row (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ x : ℝ, 2 ≤ x → 1+Real.log x ≤ L →
      L/3 ≤ Real.log x → ∀ z : ℕ, 1 ≤ z → z * Real.exp (uexp L/2) ≤ √x →
      (∑ q ∈ Icc 1 ⌊z*cutoff L⌋₊, τ q^2 * E x L q) ≤ C*x/L^k := by
  let Y := k + 33 + k
  obtain ⟨B,hB,C,hC,bv⟩ := bombieriVinogradov_maximal Y
  let T := (Real.log 4 + 4)*3
  have ht : 0 < T := by unfold T; have := Real.log_pos (show (1:ℝ)<4 by norm_num); positivity
  refine ⟨C*3^Y + T + 3,by positivity,?_⟩
  filter_upwards [cutoff_dominates B hB,cutoff_dominates Y (by positivity),
    eventually_ge_atTop (1:ℝ)] with L hb hy hl
  intro x hx hx' hxl z hz hsep
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < L := by linarith
  have hxp := Real.log_pos (show 1<x by linarith)
  let Q := (z:ℝ) * cutoff L
  have hc : 1 ≤ cutoff L := Real.one_le_exp_iff.mpr (by unfold uexp; positivity)
  have hq : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hz) hc
  have hq' : 0 ≤ Q := by linarith
  have hh : Q * cutoff L ≤ √x := by
    unfold Q cutoff
    rw [mul_assoc,← Real.exp_add,show uexp L /4 + uexp L /4 = uexp L /2 by ring]
    exact hsep
  have hqx : Q ≤ x := by
    have hqs : Q ≤ √x := (le_mul_of_one_le_right hq' hc).trans hh
    nlinarith [Real.sq_sqrt hx0.le]
  have hqb : Q ≤ √x / Real.log x ^ B := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hxp.le (by linarith : Real.log x ≤ L)
      hB).trans hb) hq').trans hh
  have hsum : (∑ q ∈ Icc 1 ⌊Q⌋₊, maximalPsiAPError x q) ≤ (C*3^Y)*x/L^Y := by
    refine (bv hx hq hqb).trans ?_
    rw [Real.rpow_natCast, div_le_div_iff₀ (by positivity) (by positivity)]
    have e := pow_le_pow_left₀ hl0.le (show L ≤ 3*Real.log x by linarith) Y
    rw [mul_pow] at e
    linarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C*x)]
  have hcost : Q * (T*√x) ≤ T*x/L^Y := by
    rw [Real.rpow_natCast] at hy
    apply (le_div_iff₀ (by positivity)).mpr
    have e := (mul_le_mul_of_nonneg_left hy hq').trans hh
    have ee := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ T*√x)
    linarith only [ee,congrArg (T * ·) (Real.sq_sqrt hx0.le)]
  refine (wt_bv hl hx (by positivity : 0 < L^(k+33)) hq hqx hx').trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hsum hcost)
    (by positivity : 0 ≤ L^(k+33))) le_rfl).trans ?_
  unfold Y
  rw [pow_add (m:=k+33),pow_add]
  apply le_of_eq
  field_simp
  ring


def RowBound (k : ℕ) (C L : ℝ) :=
  ∀ (s : Finset ℕ), primes s → (∀ p ∈ s, (p:ℝ) ≤ L) →
    ∀ x : ℝ, 2 ≤ x → 1+Real.log x ≤ L → L/3 ≤ Real.log x →
    ∀ z : ℕ, 1 ≤ z → 1+Real.log z ≤ L → z * Real.exp (uexp L/2) ≤ √x →
      (∑ w ∈ Icc 1 z, τ w * bill s x L w) ≤ C*x/L^k

theorem uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, RowBound k C L := by
  obtain ⟨C,hC,e⟩ := bv_row k
  refine ⟨2*C+10, by positivity,?_⟩
  filter_upwards [e,rank_small (k+5),card_error (k+5),eventually_ge_atTop (1:ℝ)]
    with L hb hr hh hl
  intro s hs hp x hx hx' hxl z hz hz' hsep
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < L := by linarith
  have hd : 0 < cutoff L := Real.exp_pos _
  have hu : (z:ℝ) ≤ √x :=
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr
      (by unfold uexp; positivity : 0 ≤ uexp L/2))).trans hsep
  have hw : (4:ℝ)^s.card * z ≤ x/L^(k+5) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_right_comm]
    exact (mul_le_mul (hh s hs hp x hx0 hxl) hu (by positivity) (by positivity)).trans
      (Real.mul_self_sqrt hx0.le).le
  refine (bill_row hs hl hp hx0.le hd hz').trans ?_
  rw [mul_assoc (6*L) ((4:ℝ)^s.card)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hb x hx hx' hxl z hz hsep) (by norm_num))
    (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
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
variable {s : Finset ℕ} {n m a b z k : ℕ} {x C L : ℝ}

theorem bundle (hs : primes s) (hx : 0 ≤ x) (hl : 0 ≤ L)
    (ha : 0 < a) (B : Finset ℕ) (hb : ∀ b ∈ B, 0 < b ∧ b ≤ z) :
    (∑ b ∈ B, τ b * bill s x L (b/a.gcd b)) ≤
      τ a^2 * ∑ w ∈ Icc 1 z, τ w * bill s x L w := by
  let f : ℕ → ℕ × ℕ := fun b => (a.gcd b,b/a.gcd b)
  let R := a.divisors ×ˢ Icc 1 z
  have e (b : ℕ) : (f b).1 * (f b).2 = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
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
    _ ≤ ∑ b ∈ B, τ a * (τ (f b).2 * bill s x L (f b).2) := by
      refine sum_le_sum fun b hh => ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (bill_nn hs hx hl (hw b hh))
      calc
        _ = τ ((f b).1 * (f b).2) := congrArg τ (e b).symm
        _ ≤ τ (f b).1 * τ (f b).2 := tau_mul ..
        _ ≤ _ := mul_le_mul_of_nonneg_right (tau_mono (Nat.gcd_dvd_left ..) ha) (tau_nn _)
    _ = ∑ p ∈ B.image f, τ a * (τ p.2 * bill s x L p.2) := by rw [sum_image inj]
    _ ≤ ∑ p ∈ R, τ a * (τ p.2 * bill s x L p.2) :=
      sum_le_sum_of_subset_of_nonneg inc fun p hp _ =>
        mul_nonneg ht (mul_nonneg (tau_nn _) (bill_nn hs hx hl (mem_Icc.mp (mem_product.mp hp).2).1))
    _ = _ := by
      unfold R
      simp only [sum_product,sum_const,nsmul_eq_mul,← mul_sum,sq,mul_assoc,τ]

def mass (n m a b : ℕ) (s : Finset ℕ) : ℝ :=
  |(∑ v ∈ keep n m a b s, F v.1) - (keep n m a b s).card *
      (if (n/a.gcd b).Coprime (b/a.gcd b) then rho (pr s*(b/a.gcd b)) else 0)|

theorem mass_bound (win : Window n m a s x L) (ha : 0 < a) (hb : 0 < b)
    (hd : a.gcd b ∣ n) (hw : b ≤ n.sqrt) :
    mass n m a b s ≤ bill s x L (b/a.gcd b) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have h : Factors a b n (a.gcd b) (a/a.gcd b) (b/a.gcd b) (n/a.gcd b) :=
    ⟨hg,Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left ..)) hg,
     Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right ..)) hg,
     Nat.mul_div_cancel' (Nat.gcd_dvd_left ..), Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),
     Nat.mul_div_cancel' hd,Nat.coprime_div_gcd_div_gcd hg⟩
  exact h.one_side win ((Nat.div_le_self ..).trans hw)

end
end TwoSieve

namespace TwoSieve
open Finset Real
noncomputable section
variable {s : Finset ℕ} {n m a b z k : ℕ} {x C L : ℝ}

structure Admiss (n a b : ℕ) (L : ℝ) : Prop where
  ca : a^3 ≤ n
  cb : b^3 ≤ n
  hd : a.gcd b ∣ n
  sep : (b:ℝ) * Real.exp (uexp L/2) ≤ √((n:ℝ)/a)

theorem admiss_pair (ha : 0 < a) (hb : 0 < b) (hl : 1 ≤ L)
    (h : (a:ℝ)*Real.exp (uexp L) < b) (hb' : b^3 ≤ n) (hd : a.gcd b ∣ n) :
    Admiss n a b L ∧ Admiss n b a L := by
  have hl0 : 0 < L := by linarith
  have e : 1 ≤ Real.exp (uexp L) := Real.one_le_exp_iff.mpr (by unfold uexp; positivity)
  have hab : (a:ℝ) ≤ b := (le_mul_of_one_le_right (by positivity) e).trans h.le
  have ha' : a^3 ≤ n := (Nat.pow_le_pow_left (by exact_mod_cast hab) 3).trans hb'
  have eq : Real.exp (uexp L/2)^2 = Real.exp (uexp L) := by
    rw [sq,← Real.exp_add]; ring_nf
  have hh : (a:ℝ)*Real.exp (uexp L)*b^2 ≤ n :=
    (mul_le_mul_of_nonneg_right h.le (by positivity : 0 ≤ (b:ℝ)^2)).trans (by
      rw [← pow_succ']; exact_mod_cast hb')
  refine ⟨⟨ha',hb',hd,?_⟩,⟨hb',ha',by rwa [Nat.gcd_comm],?_⟩⟩
  · rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,eq,le_div_iff₀ (by positivity)]
    linarith only [hh]
  · rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,eq,le_div_iff₀ (by positivity)]
    have e' := mul_le_mul_of_nonneg_left hab
      (by positivity : 0 ≤ (a:ℝ)*Real.exp (uexp L)*b)
    linarith only [e',hh]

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

theorem line_bound (hL : L = 1 + Real.log n) (hl : 6 ≤ L) (hl' : L ≤ √(n:ℝ))
    (hC : 0 < C) (hr : RowBound k C L) (hs : primes s) (hp : ∀ p ∈ s, (p:ℝ) ≤ L)
    (ha : 0 < a) (B : Finset ℕ) (hb : ∀ b ∈ B, b ∈ Icc 1 n ∧ Admiss n a b L) :
    (∑ b ∈ B, τ a * τ b * mass n m a b s) ≤ C*n/L^k * wt 3 a := by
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
  have win : Window n m a s ((n:ℝ)/a) L := by
    refine ⟨hs,?_,hx0,Nat.cast_div_le,by linarith,hl0.le⟩
    intro p hh
    apply le_trans _ (le_max_right _ _)
    rw [Nat.le_sqrt']
    have hsq := (Real.le_sqrt (by positivity) (by positivity)).mp ((hp p hh).trans hl')
    exact_mod_cast hsq
  have hbb (b) (hh : b ∈ B) : 0 < b ∧ b ≤ z :=
    ⟨(mem_Icc.mp (hb b hh).1).1,hmax b hh⟩
  have bound := (bundle hs hx0 hl0.le ha B hbb).trans
    (mul_le_mul_of_nonneg_left (hr s hs hp _ hx hx' hxl z hzz.1 hlog hz''.sep) (by positivity))
  calc
    _ ≤ τ a * ∑ b ∈ B, τ b * bill s ((n:ℝ)/a) L (b/a.gcd b) := by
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
variable {s : Finset ℕ} {n m a b k : ℕ} {C L : ℝ}

def arena (n m a b : ℕ) (s : Finset ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun pq =>
    let p := pq.1
    let q := pq.2
    a*p + b*q = n ∧ m < a*p ∧ a*p + m < n ∧ p ≠ q ∧ n < p^2 ∧ n < q^2 ∧
      Nat.Coprime (p*q) (pr s)

theorem arena_keep : arena n m a b s = keep n m a b s := by
  ext ⟨p,q⟩
  simp only [arena,keep,row,mem_filter,Nat.coprime_mul_iff_left]
  constructor
  · rintro ⟨h,e,hp,hq,d,v,w,c,f⟩
    exact ⟨⟨h,e,hp,by omega,d,v,w,c⟩,f⟩
  · rintro ⟨⟨h,e,hp,hq,d,v,w,c⟩,f⟩
    exact ⟨h,e,hp,by omega,d,v,w,c,f⟩

theorem swap_keep {p : ℕ × ℕ} (h : p ∈ keep n m a b s) : p.swap ∈ keep n m b a s := by
  rcases p with ⟨p,q⟩
  simp only [keep,row,mem_filter,mem_product,Prod.swap_prod_mk] at *
  obtain ⟨⟨⟨i,j⟩,e,hp,hq,d,v,w,c⟩,f⟩ := h
  exact ⟨⟨⟨j,i⟩,by rw [add_comm,e],hq,hp,d.symm,w,v,f⟩,c⟩

def both (n m a b : ℕ) (s : Finset ℕ) :=
  let g := Nat.gcd a b
  let dens := fun d : ℕ => if Nat.Coprime (n/g) d then rho (pr s*d) else 0
  let V := arena n m a b s
  |(∑ pq ∈ V, F pq.1) - V.card * dens (b/g)| + |(∑ pq ∈ V, F pq.2) - V.card * dens (a/g)|

theorem split_mass : both n m a b s = mass n m a b s + mass n m b a s := by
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

theorem total_one (hL : L = 1 + Real.log n) (hl : 6 ≤ L) (hl' : L ≤ √(n:ℝ))
    (hC : 0 < C) (hr : RowBound k C L) (hs : primes s) (hp : ∀ p ∈ s, (p:ℝ) ≤ L)
    (P : Finset (ℕ × ℕ)) (hi : P ⊆ Icc 1 n ×ˢ Icc 1 n)
    (hh : ∀ p ∈ P, Admiss n p.1 p.2 L) :
    (∑ p ∈ P, τ p.1 * τ p.2 * mass n m p.1 p.2 s) ≤ C*n/L^k * L^8 := by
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
  have bound := line_bound (m:=m) hL hl hl' hC hr hs hp (mem_Icc.mp ha).1 B hb
  unfold B at bound
  rw [sum_filter] at bound
  exact bound

end
end TwoSieve

namespace TwoSieve
open Finset Real Filter
noncomputable section

def discrepancy (n : ℕ) :=
  let L := 1 + Real.log n
  let m := ⌊(n:ℝ)/L^12⌋₊
  let U := Finset.Icc 1 n
  let s := U.filter (fun r => Nat.Prime r ∧ (r:ℝ) ≤ L)
  let P := (U ×ˢ U).filter fun ab =>
    n < ab.1^4 ∧ (ab.1:ℝ)*Real.exp (L^((3:ℝ)/50)) < ab.2 ∧ ab.2^3 ≤ n ∧
    Nat.gcd ab.1 ab.2 ∣ n
  ∑ p ∈ P, τ p.1 * τ p.2 * both n m p.1 p.2 s

theorem global_pair {n k : ℕ} {C L : ℝ} (hL : L = 1 + Real.log n) (hl : 6 ≤ L)
    (hl' : L ≤ √(n:ℝ)) (hC : 0 < C) (hr : RowBound k C L) :
    discrepancy n ≤ 2*(C*n/L^k * L^8) := by
  let m := ⌊(n:ℝ)/L^12⌋₊
  let U := Finset.Icc 1 n
  let s := U.filter (fun r => Nat.Prime r ∧ (r:ℝ) ≤ L)
  let P := (U ×ˢ U).filter fun ab =>
    n < ab.1^4 ∧ (ab.1:ℝ)*Real.exp (uexp L) < ab.2 ∧ ab.2^3 ≤ n ∧
    Nat.gcd ab.1 ab.2 ∣ n
  have hs : primes s := fun _ h => (mem_filter.mp h).2.1
  have hp : ∀ p ∈ s, (p:ℝ) ≤ L := fun _ h => (mem_filter.mp h).2.2
  have hi : P ⊆ U ×ˢ U := filter_subset _ _
  have hh (p) (h : p ∈ P) : Admiss n p.1 p.2 L ∧ Admiss n p.2 p.1 L := by
    obtain ⟨h1,h2⟩ := mem_product.mp (hi h)
    obtain ⟨_,_,h3,h4,h5⟩ := mem_filter.mp h
    exact admiss_pair (mem_Icc.mp h1).1 (mem_Icc.mp h2).1 (by linarith) h3 h4 h5
  have hi' : P.image Prod.swap ⊆ U ×ˢ U := by
    intro p h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact mem_product.mpr (mem_product.mp (hi hq)).symm
  have hh' (p) (h : p ∈ P.image Prod.swap) : Admiss n p.1 p.2 L := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact (hh q hq).2
  have e := total_one (m:=m) hL hl hl' hC hr hs hp P hi (fun p h => (hh p h).1)
  have e' := total_one (m:=m) hL hl hl' hC hr hs hp _ hi' hh'
  rw [sum_image Prod.swap_injective.injOn] at e'
  unfold discrepancy
  rw [← hL,two_mul]
  refine le_trans ?_ (add_le_add e e')
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  change τ p.1 * τ p.2 * both n m p.1 p.2 s ≤ _ + τ p.2 * τ p.1 * mass n m p.2 p.1 s
  rw [split_mass,mul_add,mul_comm (τ p.2) (τ p.1)]

theorem eventual_pair (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, discrepancy n ≤ C*n/(1+Real.log n)^A := by
  obtain ⟨C,hC,hr⟩ := uniform (⌈A⌉₊+8)
  refine ⟨2*C,by positivity,?_⟩
  have hl : Tendsto (fun n : ℕ => 1+Real.log n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hl.eventually hr,hl.eventually (eventually_ge_atTop 6),
    tendsto_natCast_atTop_atTop.eventually (smalllog (1/2) 2 (by norm_num) (by norm_num))]
    with n hh hn he
  let L := 1+Real.log n
  change 6 ≤ L at hn
  have hl0 : 0 < L := by linarith
  have hu : L ≤ √(n:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact le_trans (show L ≤ 2 * Real.log n by unfold L at *; linarith) he
  have hpow : L ^ A ≤ L ^ ⌈A⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil A)
  refine (global_pair rfl hn hu hC hh).trans ?_
  calc
    _ = 2*C*n/L^⌈A⌉₊ := by
      rw [pow_add]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < L^A) hpow

end
end TwoSieve


theorem Conjectures.TriangleLogSaving.Ts03 : (open scoped Classical in
let F := fun p : ℕ => if Nat.Prime p then Real.log p else 0
let τ := fun a : ℕ => (a.divisors.card:ℝ)
∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n → Even n →
 let L := 1 + Real.log n
 let m := ⌊(n:ℝ)/L^12⌋₊
 let U := Finset.Icc 1 n
 let W := ∏ r ∈ U.filter (fun r => Nat.Prime r ∧ (r:ℝ) ≤ L), r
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
 (∑ ab ∈ P, τ ab.1 * τ ab.2 * D ab.1 ab.2) ≤ C*n/L^A) := by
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
