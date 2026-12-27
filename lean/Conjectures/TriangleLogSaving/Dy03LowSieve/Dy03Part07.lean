import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part06
import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part04

-- Dy03Ratio
/-! 展开平方时，将一对模数同时除以它们的最大公因数。固定得到的有序比值后，任一坐标均确定另一坐标。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def ratio (q : ℕ × ℕ) :=
  (q.1 / Nat.gcd q.1 q.2, q.2 / Nat.gcd q.1 q.2)

def ratioPairs (A : Finset ℕ) (p : ℕ × ℕ) :=
  (A ×ˢ A).filter (fun q => ratio q = p)

def pairSum (A : Finset ℕ) (u : Mass) (p : ℕ × ℕ) :=
  ∑ q ∈ ratioPairs A p, u q.1 * u q.2

def partSize (A : Finset ℕ) (u : Mass) (a : ℕ) :=
  ∑ d ∈ levels A a, (u d)^2

variable {L a b d e : ℕ} {A : Finset ℕ} {p q : ℕ × ℕ} {B : ℝ}

theorem ratio_scale (h : ratio q = p) :
    p.1 * Nat.gcd q.1 q.2 = q.1 ∧ p.2 * Nat.gcd q.1 q.2 = q.2 := by
  subst p
  exact ⟨Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)⟩

theorem ratio_dvd (h : ratio q = p) : p.1 ∣ q.1 ∧ p.2 ∣ q.2 :=
  ⟨⟨_,(ratio_scale h).1.symm⟩,⟨_,(ratio_scale h).2.symm⟩⟩

theorem DivisorFamily.ratio_in (ha : DivisorFamily L A) (q : ℕ × ℕ) (hq : q ∈ A ×ˢ A) :
    ratio q ∈ A ×ˢ A := by
  obtain ⟨hl,hr⟩ := mem_product.mp hq
  have hh := ratio_dvd (rfl : ratio q = ratio q)
  exact mem_product.mpr ⟨ha.closed _ hl _ hh.1,ha.closed _ hr _ hh.2⟩

theorem ratioPairs_levels (hq : q ∈ ratioPairs A p) :
    q.1 ∈ levels A p.1 ∧ q.2 ∈ levels A p.2 := by
  obtain ⟨h,hq⟩ := mem_filter.mp hq
  obtain ⟨hl,hr⟩ := mem_product.mp h
  exact ⟨mem_levels.mpr ⟨hl,(ratio_dvd hq).1⟩,mem_levels.mpr ⟨hr,(ratio_dvd hq).2⟩⟩

theorem ratioPairs_inj (ha : 0 < p.1) (hb : 0 < p.2) (A : Finset ℕ) :
    Set.InjOn Prod.fst (↑(ratioPairs A p) : Set (ℕ × ℕ)) ∧
      Set.InjOn Prod.snd (↑(ratioPairs A p) : Set (ℕ × ℕ)) := by
  have h (q : ℕ × ℕ) (hq : q ∈ ratioPairs A p) := ratio_scale (mem_filter.mp hq).2
  constructor
  · intro i hi j hj he
    have hg := Nat.eq_of_mul_eq_mul_left ha (((h i hi).1.trans he).trans (h j hj).1.symm)
    exact Prod.ext he ((h i hi).2.symm.trans ((congrArg (p.2 * ·) hg).trans (h j hj).2))
  · intro i hi j hj he
    have hg := Nat.eq_of_mul_eq_mul_left hb (((h i hi).2.trans he).trans (h j hj).2.symm)
    exact Prod.ext ((h i hi).1.symm.trans ((congrArg (p.1 * ·) hg).trans (h j hj).1)) he

theorem pairSum_formula (ha : DivisorFamily L A) (u : Mass) :
    (∑ d ∈ A, u d)^2 = ∑ p ∈ A ×ˢ A, pairSum A u p := by
  unfold pairSum ratioPairs
  rw [sum_fiberwise_of_maps_to ha.ratio_in,sum_product,sq,sum_mul]
  simp only [mul_sum]

theorem partSize_nonneg (A : Finset ℕ) (u : Mass) (a : ℕ) :
    0 ≤ partSize A u a := sum_nonneg fun _ _ => sq_nonneg _

theorem pairSum_le (ha : 0 < p.1) (hb : 0 < p.2) (A : Finset ℕ) (u : Mass) :
    (pairSum A u p)^2 ≤ partSize A u p.1 * partSize A u p.2 := by
  have h (v : ℕ × ℕ → ℕ) (a : ℕ) (hi : Set.InjOn v (ratioPairs A p))
      (hl : ∀ q ∈ ratioPairs A p, v q ∈ levels A a) :
      (∑ q ∈ ratioPairs A p, (u (v q))^2) ≤ partSize A u a := by
    have hs : (ratioPairs A p).image v ⊆ levels A a := by
      intro d hd
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
      exact hl _ hq
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
    exact (sum_image (f := fun i => (u i)^2) hi).symm.le
  obtain ⟨h1,h2⟩ := ratioPairs_inj ha hb A
  refine (sum_mul_sq_le_sq_mul_sq (ratioPairs A p) (fun q => u q.1) (fun q => u q.2)).trans ?_
  exact mul_le_mul (h Prod.fst _ h1 (fun _ hq => (ratioPairs_levels hq).1))
    (h Prod.snd _ h2 (fun _ hq => (ratioPairs_levels hq).2))
    (sum_nonneg fun _ _ => sq_nonneg _) (partSize_nonneg _ _ _)

theorem partSize_total (hl : 0 < L) (ha : DivisorFamily L A) (hb : Limited A B) (u : Mass) :
    (∑ a ∈ A, partSize A u a) ≤ B * ∑ d ∈ A, (u d)^2 := by
  unfold partSize levels
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hh : A.filter (fun a => a ∣ d) = d.divisors := by
    ext a
    rw [mem_filter,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,(Nat.pos_of_dvd_of_pos (ha.dvd d hd) hl).ne'⟩,
      fun h => ⟨ha.closed _ hd _ h.1,h.1⟩⟩
  rw [← sum_filter,hh,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hb _ hd) (sq_nonneg _)

theorem pairSum_squares (hl : 0 < L) (ha : DivisorFamily L A) (hb : Limited A B)
    (u : Mass) : (∑ p ∈ A ×ˢ A, (pairSum A u p)^2) ≤ B^2 * (∑ d ∈ A, (u d)^2)^2 := by
  calc
    _ ≤ ∑ p ∈ A ×ˢ A, partSize A u p.1 * partSize A u p.2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨ha1,hb1⟩ := mem_product.mp hp
      exact pairSum_le (Nat.pos_of_dvd_of_pos (ha.dvd _ ha1) hl)
        (Nat.pos_of_dvd_of_pos (ha.dvd _ hb1) hl) _ _
    _ = (∑ a ∈ A, partSize A u a)^2 := by
      rw [sum_product,sq,sum_mul]
      simp only [mul_sum]
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => partSize_nonneg _ _ _)
        (partSize_total hl ha hb u) _

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Spectrum
/-! 乘积在一层有贡献，则两项模数约分后都必须整除该层模数。该层还整除两个模数和固定格模数的乘积。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def interaction (S : Finset ℕ) (f : Mass) (q : ℕ × ℕ) (n : ℕ) :=
  sector S 1 q.1 f n * sector S 1 q.2 f n

def packet (S A : Finset ℕ) (f : Mass) (p : ℕ × ℕ) (n : ℕ) :=
  pairSum A (fun d => sector S 1 d f n) p

variable {L d e n i l t : ℕ} {S A : Finset ℕ} {f g : Mass} {B : ℝ} {p q : ℕ × ℕ}

theorem ratio_divisor (hd : 0 < d) (hh : d ∣ l*e) : d / Nat.gcd d e ∣ l := by
  obtain ⟨a,b,ha,hb,h⟩ := exists_dvd_and_dvd_of_dvd_mul hh
  have h1 : b ∣ d := ⟨a,h.trans (mul_comm _ _)⟩
  have h2 := Nat.div_dvd_div_left (Nat.gcd_dvd_left d e) (Nat.dvd_gcd h1 hb)
  refine h2.trans ?_
  have ht : d/b = a := Nat.div_eq_of_eq_mul_left (Nat.pos_of_dvd_of_pos h1 hd) h
  exact ht ▸ ha

theorem Chart.detect (h : Chart L S) (hd : d ∣ L) (he : e ∣ L) (hi : i ∣ L)
    (hn : n ∈ S) (hg : PeriodicAt e g)
    (hh : mean S i (fun m => g m * sector S 1 d f m) n ≠ 0) : d ∣ i * e := by
  have hl := Nat.lcm_dvd hi he
  suffices hd' : d ∣ Nat.lcm i e from hd'.trans (Nat.lcm_dvd_mul _ _)
  by_contra hne
  apply hh
  rw [h.mean_pair (Nat.dvd_lcm_left i e) hl hn (hg.up (Nat.dvd_lcm_right i e)),
    ← mean_const hn i 0]
  apply mean_congr
  intro m hm
  rw [h.sector_mean (one_dvd _) (one_dvd _) hd hl hm,ite_eq_right hne,mul_zero]

theorem sector_witness (ht : t ∣ l) (h : sector S t l g n ≠ 0) :
    ∃ i : ℕ, i ∣ l ∧ mean S i g n ≠ 0 := by
  by_contra! h0
  apply h
  unfold sector layer
  apply sum_eq_zero
  intro i hi
  dsimp only
  rw [h0 _ (scaled_dvd ht hi),mul_zero]

theorem Chart.support_ratio (h : Chart L S) (ht : t ∣ l) (hl : l ∣ L)
    (hd : q.1 ∣ L) (he : q.2 ∣ L) (hn : n ∈ S)
    (hh : sector S t l (interaction S f q) n ≠ 0) :
    (ratio q).1 ∣ l ∧ (ratio q).2 ∣ l ∧ l ∣ t*(q.1*q.2) := by
  have ht' := ht.trans hl
  have he1 := Nat.lcm_dvd hd he
  have he2 := Nat.lcm_dvd ht' he1
  obtain ⟨i,hi,hm⟩ := sector_witness ht hh
  unfold interaction at hm
  have h2 := h.detect he hd (hi.trans hl) hn (sector_period (one_dvd _) _ _) hm
  simp_rw [mul_comm (sector S 1 q.1 f _)] at hm
  have h1 := h.detect hd he (hi.trans hl) hn (sector_period (one_dvd _) _ _) hm
  refine ⟨(ratio_divisor (Nat.pos_of_dvd_of_pos hd h.pos) h1).trans hi,
    ?_,?_⟩
  · change q.2 / Nat.gcd q.1 q.2 ∣ l
    rw [Nat.gcd_comm]
    exact (ratio_divisor (Nat.pos_of_dvd_of_pos he h.pos) h2).trans hi
  have hp := ((sector_period (one_dvd q.1) S f).up (Nat.dvd_lcm_left q.1 q.2)).prod
    ((sector_period (one_dvd q.2) S f).up (Nat.dvd_lcm_right q.1 q.2))
  have hp' := hp.up (Nat.dvd_lcm_right t (Nat.lcm q.1 q.2))
  have hl' : l ∣ Nat.lcm t (Nat.lcm q.1 q.2) := by
    by_contra h0
    exact hh (h.sector_period_zero ht (Nat.dvd_lcm_left _ _) hl he2 hn h0 hp')
  exact hl'.trans ((Nat.lcm_dvd_mul _ _).trans (mul_dvd_mul_left _ (Nat.lcm_dvd_mul _ _)))

theorem Chart.support_packet (h : Chart L S) (ha : DivisorFamily L A) (hb : Limited A B)
    (ht : t ∈ A) (htl : t ∣ l) (hl : l ∣ L) (hn : n ∈ S)
    (hh : sector S t l (packet S A f p) n ≠ 0) :
    p ∈ l.divisors ×ˢ l.divisors ∧ tau l ≤ B^3 := by
  have hb0 : 0 ≤ B := zero_le_one.trans (hb.one ha.one)
  have he : ∃ q ∈ ratioPairs A p, sector S t l (interaction S f q) n ≠ 0 := by
    by_contra! h0
    apply hh
    change sector S t l (fun m => ∑ q ∈ ratioPairs A p, interaction S f q m) n = 0
    rw [sector_sum,sum_eq_zero h0]
  obtain ⟨q,hq,hq0⟩ := he
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨hd,he⟩ := mem_product.mp hq
  have hd' := ha.dvd _ hd
  have he' := ha.dvd _ he
  obtain ⟨h1,h2,h3⟩ := h.support_ratio htl hl hd' he' hn hq0
  have hl0 := (Nat.pos_of_dvd_of_pos hl h.pos).ne'
  subst p
  refine ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h1,hl0⟩,Nat.mem_divisors.mpr ⟨h2,hl0⟩⟩,?_⟩
  have hpos := Nat.mul_pos (Nat.pos_of_dvd_of_pos (ha.dvd _ ht) h.pos)
    (Nat.mul_pos (Nat.pos_of_dvd_of_pos hd' h.pos) (Nat.pos_of_dvd_of_pos he' h.pos))
  refine ((tau_dvd hpos h3).trans (tau_mul _ _)).trans ?_
  have hv := (tau_mul _ _).trans (mul_le_mul (hb _ hd) (hb _ he) (tau_nn _) hb0)
  exact (mul_le_mul (hb _ ht) hv (tau_nn _) hb0).trans_eq (by ring)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Fourth
/-! 因子数受限时的条件四次矩。用周期性排除不可能出现的比值，再用各格的平方和。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

variable {L t l n : ℕ} {S A : Finset ℕ} {B M : ℝ} {f : Mass}

theorem packet_decomposition (ha : DivisorFamily L A) (S : Finset ℕ) (f : Mass) :
    (fun m => (project S A 1 f m)^2) =
      fun m => ∑ p ∈ A ×ˢ A, packet S A f p m := by
  funext m
  rw [project,levels_one]
  exact pairSum_formula ha _

theorem Chart.packet_count (h : Chart L S) (ha : DivisorFamily L A) (hb : Limited A B)
    (ht : t ∈ A) (htl : t ∣ l) (hl : l ∣ L) (hn : n ∈ S) (f : Mass) :
    (((A ×ˢ A).filter (fun p => sector S t l (packet S A f p) n ≠ 0)).card:ℝ) ≤ B^6 := by
  let T := (A ×ˢ A).filter (fun p => sector S t l (packet S A f p) n ≠ 0)
  have hh (p : ℕ × ℕ) (hp : p ∈ T) :=
    h.support_packet ha hb ht htl hl hn (mem_filter.mp hp).2
  rcases T.eq_empty_or_nonempty with he|⟨p,hp⟩
  · change (T.card:ℝ) ≤ _
    rw [he,card_empty,Nat.cast_zero]
    positivity
  have hT : T ⊆ l.divisors ×ˢ l.divisors := fun q hq => (hh q hq).1
  have hc := card_le_card hT
  rw [card_product] at hc
  refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
  rw [Nat.cast_mul,← sq,show B^6 = (B^3)^2 by ring]
  exact pow_le_pow_left₀ (tau_nn _) (hh p hp).2 _

theorem Chart.sector_fourth (h : Chart L S) (ha : DivisorFamily L A) (hb : Limited A B)
    (ht : t ∈ A) (htl : t ∣ l) (hl : l ∣ L) (hn : n ∈ S) (f : Mass) :
    (sector S t l (fun m => (project S A 1 f m)^2) n)^2 ≤
      B^6 * ∑ p ∈ A ×ˢ A, (sector S t l (packet S A f p) n)^2 := by
  rw [packet_decomposition ha S f,sector_sum]
  let F := fun p => sector S t l (packet S A f p) n
  let T := (A ×ˢ A).filter fun p => F p ≠ 0
  have he : (∑ p ∈ A ×ˢ A, F p) = ∑ p ∈ T, F p := by
    symm
    apply sum_subset (filter_subset _ _)
    exact fun p hp h0 => by_contra fun hh => h0 (mem_filter.mpr ⟨hp,hh⟩)
  change (∑ p ∈ A ×ˢ A, F p)^2 ≤ B^6 * ∑ p ∈ A ×ˢ A, (F p)^2
  rw [he]
  apply (cauchy_size T F).trans
  exact mul_le_mul (h.packet_count ha hb ht htl hl hn f)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem Chart.packet_energy (h : Chart L S) (ha : DivisorFamily L A)
    (hb : Limited A B) (ht : t ∈ A) (hn : n ∈ S) (f : Mass) :
    mean S t (fun m => ((project S A 1 f m)^2)^2) n ≤
      B^6 * mean S t (fun m => ∑ p ∈ A ×ˢ A, (packet S A f p m)^2) n := by
  have ht' := ha.dvd _ ht
  rw [← h.full_energy ht' hn (fun m => (project S A 1 f m)^2)]
  calc
    _ ≤ ∑ l ∈ levels L.divisors t, mean S t
        (fun m => B^6 * ∑ p ∈ A ×ˢ A, (sector S t l (packet S A f p) m)^2) n := by
      apply sum_le_sum
      intro l hl
      obtain ⟨hl,htl⟩ := mem_levels.mp hl
      exact mean_mono (fun _ hm => h.sector_fourth ha hb ht htl (Nat.mem_divisors.mp hl).1 hm f)
        _ _
    _ = _ := by
      simp only [mean_scale,mean_sum]
      rw [← mul_sum,sum_comm]
      exact congrArg (B^6 * ·) (sum_congr rfl fun p _ => h.full_energy ht' hn (packet S A f p))

theorem LocalBound.fourth (hm : LocalBound S A f M) (h : Chart L S)
    (ha : DivisorFamily L A) (hb : Limited A B) (ht : t ∈ A) (hn : n ∈ S) :
    mean S t (fun m => ((project S A 1 f m)^2)^2) n ≤ B^17*M^4 := by
  have h1 (m : ℕ) (_ : m ∈ S) :
      (∑ p ∈ A ×ˢ A, (packet S A f p m)^2) ≤ B^2 * (squareSum S A f m)^2 :=
    pairSum_squares h.pos ha hb (fun d => sector S 1 d f m)
  apply (h.packet_energy ha hb ht hn f).trans
  apply (mul_le_mul_of_nonneg_left (mean_mono h1 t n) (by positivity : 0 ≤ B^6)).trans
  rw [mean_scale,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hm.squareSum_sq h ha hb ht hn)
    (by positivity : 0 ≤ B^6 * B^2)).trans_eq (by ring)

theorem LocalBound.fourth_loose (hm : LocalBound S A f M) (h : Chart L S)
    (ha : DivisorFamily L A) (hb : Limited A B) (ht : t ∈ A) (hn : n ∈ S) :
    mean S t (fun m => ((project S A 1 f m)^2)^2) n ≤ (B^5*M)^4 := by
  rw [mul_pow,← pow_mul]
  exact (hm.fourth h ha hb ht hn).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (hb.one ha.one) (by decide)) (by positivity))

theorem LocalBound.second (hm : LocalBound S A f M) (h : Chart L S)
    (ha : DivisorFamily L A) (hb : Limited A B) (ht : t ∈ A) (hn : n ∈ S) :
    mean S t (fun m => (project S A 1 f m)^2) n ≤ (B^5*M)^2 := by
  have he := (mean_jensen S t n (fun m => (project S A 1 f m)^2)).trans
    (hm.fourth_loose h ha hb ht hn)
  rw [show 4 = 2*2 from rfl,pow_mul] at he
  exact le_of_sq_le_sq he (sq_nonneg _)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03LocalGram
/-! 用格子的指示函数限制检验，再极化平方估计。截断余项将使用同一格中的加权柯西不等式。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

def rms (S : Finset ℕ) (t : ℕ) (f : Mass) (n : ℕ) :=
  √(mean S t (fun m => (f m)^2) n)

variable {D E t n : ℕ} {S : Finset ℕ} {f g u v r : Mass} {ε a b : ℝ}

theorem rms_nn (S : Finset ℕ) (t : ℕ) (f : Mass) (n : ℕ) : 0 ≤ rms S t f n :=
  sqrt_nonneg _

theorem rms_sq (S : Finset ℕ) (t : ℕ) (f : Mass) (n : ℕ) :
    rms S t f n ^ 2 = mean S t (fun m => (f m)^2) n :=
  sq_sqrt (mean_sq_nn _ _ _ _)

theorem rms_le (hb : 0 ≤ b) (hh : mean S t (fun m => (f m)^2) n ≤ b^2) :
    rms S t f n ≤ b := by
  exact le_of_sq_le_sq ((rms_sq _ _ _ _).le.trans hh) hb

theorem Isometry.cell (h : Isometry (D*E) S v ε) (ht : t ∈ Icc 1 D) (n : ℕ) :
    Isometry E (Dy03LowSieve.cell S t n) v ε := by
  intro f hf
  let I : Mass := fun m => if m % t = n % t then 1 else 0
  have hi : Test D I := Test.period ht (fun m => by simp only [I,Nat.mod_mod])
  have hh := h _ (hi.mul hf)
  have h1 (m : ℕ) : (I m*f m)^2 = if m % t = n % t then (f m)^2 else 0 := by
    unfold I
    split <;> simp
  simp only [h1,weighted,energy,mul_ite,mul_zero,← sum_filter] at hh
  exact hh

theorem Isometry.toGram (h : Isometry E S v ε) :
    Gram E S S (fun m => 2*v m) ε := by
  intro f hf
  have hh := (h _ hf).scale (by norm_num : (0:ℝ) ≤ 2)
  simpa only [weighted,mul_sum,mul_assoc] using hh

theorem Isometry.polar (h : Isometry E S v ε) (he : 0 ≤ ε) (hf : Test E f) (hg : Test E g) :
    (∑ m ∈ S, f m*g m*(1-v m))^2 ≤ ε^2 * energy S f * energy S g := by
  have hh := h.toGram.polar he hf hg
  have ht : bias S S (fun m => 2*v m) (fun m => f m*g m) =
      -(2 * ∑ m ∈ S, f m*g m*(1-v m)) := by
    rw [bias,weighted,mul_sum,mul_sum,← sum_sub_distrib,← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [ht,neg_sq,mul_pow] at hh
  linarith only [hh]

theorem Isometry.conditional (h : Isometry E (Dy03LowSieve.cell S t n) v ε)
    (he : 0 ≤ ε) (hf : Test E f) (hg : Test E g) :
    |mean S t (fun m => f m*g m*(1-v m)) n| ≤ ε * rms S t f n * rms S t g n := by
  have hh := h.polar he hf hg
  have hs := mul_nonneg (mul_nonneg he (rms_nn S t f n)) (rms_nn S t g n)
  apply le_of_sq_le_sq _ hs
  rw [sq_abs,mul_pow,mul_pow,rms_sq,rms_sq,mean,mean,mean,div_pow]
  rw [← mul_div_assoc (ε^2),div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right hh (sq_nonneg _)

theorem Isometry.upper (h : Isometry E (Dy03LowSieve.cell S t n) v ε)
    (he : ε ≤ 1) (hf : Test E f) :
    mean S t (fun m => v m*(f m)^2) n ≤ 2 * mean S t (fun m => (f m)^2) n := by
  rw [mean,mean,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (h _ hf).hi.trans (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg _ _))

theorem mean_weighted_cs (hv : ∀ m ∈ S, 0 ≤ v m) (t n : ℕ) (f g : Mass) :
    (mean S t (fun m => f m*g m*v m) n)^2 ≤
      mean S t (fun m => v m*(f m)^2) n * mean S t (fun m => v m*(g m)^2) n := by
  rw [mean,mean,mean,div_pow,div_mul_div_comm,← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun m hm =>
    mul_nonneg (hv m (mem_cell.mp hm).1) (sq_nonneg _)) (fun m hm =>
    mul_nonneg (hv m (mem_cell.mp hm).1) (sq_nonneg _)) ?_
  intro m _
  exact le_of_eq (by ring)

theorem Isometry.linear (h : Isometry E (Dy03LowSieve.cell S t n) v ε)
    (he : 0 ≤ ε) (he' : 1 ≤ E) (hn : n ∈ S) (hf : Test E f) :
    |mean S t (fun m => f m*(1-v m)) n| ≤ ε * rms S t f n := by
  have hh := h.conditional he hf (Test.const he' 1)
  simpa only [mul_one,rms,one_pow,mean_const hn,sqrt_one] using hh

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Clipping
/-! 按统一高度截断。在任一格上，用四次矩控制再乘上另一检验的截断误差。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

def clip (T x : ℝ) := min T (max (-T) x)

def clipped (T : ℝ) (g : Mass) (m : ℕ) := clip T (g m)

def cutoffFactor (B : ℝ) := 16 * B^10

variable {T x B M ε : ℝ} {D t n : ℕ} {S : Finset ℕ} {v f g : Mass}

theorem clip_bound (h : 0 ≤ T) (x : ℝ) : |clip T x| ≤ T := by
  rw [abs_le,clip]
  exact ⟨le_min (neg_le_self h) (le_max_left _ _),min_le_left _ _⟩

theorem clip_tail (h : 0 ≤ T) (x : ℝ) : T * |x-clip T x| ≤ x^2 := by
  rw [clip]
  rcases le_total x (-T) with h1|h1
  · rw [max_eq_left h1,min_eq_right (neg_le_self h),
      abs_of_nonpos (sub_nonpos.mpr h1)]
    nlinarith [sq_nonneg (x+T),sq_nonneg T,mul_nonpos_of_nonneg_of_nonpos h
      (h1.trans (neg_nonpos.mpr h))]
  rw [max_eq_right h1]
  rcases le_total T x with h2|h2
  · rw [min_eq_left h2,abs_of_nonneg (sub_nonneg.mpr h2)]
    nlinarith [sq_nonneg (x-T),sq_nonneg T,mul_nonneg h (h.trans h2)]
  · rw [min_eq_right h2,sub_self,abs_zero,mul_zero]
    exact sq_nonneg _

theorem clip_sq (h : 0 ≤ T) (x : ℝ) : T^2 * (x-clip T x)^2 ≤ (x^2)^2 := by
  have hh := pow_le_pow_left₀ (mul_nonneg h (abs_nonneg _)) (clip_tail h x) 2
  rwa [mul_pow,sq_abs] at hh

theorem clip_weighted (hv : ∀ m ∈ S, 0 ≤ v m) (h : 0 ≤ T) (g : Mass) (t n : ℕ) :
    T^2 * mean S t (fun m => v m*(g m-clipped T g m)^2) n ≤
      mean S t (fun m => v m*((g m)^2)^2) n := by
  rw [← mean_scale]
  apply mean_mono
  intro m hm
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (clip_sq h _) (hv m hm)

theorem Isometry.tail (h : Isometry (D^2) (Dy03LowSieve.cell S t n) v ε)
    (he : ε ≤ 1) (hv : ∀ m ∈ S, 0 ≤ v m) (hf : Test D f) (hg : Test D g)
    (hT : 0 ≤ T) (hb : mean S t (fun m => ((g m)^2)^2) n ≤ x^4) :
    T * |mean S t (fun m => f m*(g m-clipped T g m)*v m) n| ≤ 2*x^2*rms S t f n := by
  have h1 := h.upper he (hf.mono (Nat.le_self_pow (by decide) _))
  have h2 := ((clip_weighted hv hT g t n).trans (h.upper he hg.sq)).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
  have h3 := mean_weighted_cs hv t n f (fun m => g m - clipped T g m)
  have hr := rms_nn S t f n
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  apply (mul_le_mul_of_nonneg_left h3 (sq_nonneg T)).trans
  rw [mul_left_comm (T^2)]
  have ht := mul_le_mul h1 h2
    (mul_nonneg (sq_nonneg _) (mean_nonneg (fun m hm => mul_nonneg (hv _ hm) (sq_nonneg _)) t n))
    (mul_nonneg (by norm_num) (mean_sq_nn S t f n))
  refine ht.trans_eq ?_
  rw [mul_pow _ (rms S t f n),rms_sq]
  ring

theorem cutoffFactor_pos (hb : 1 ≤ B) : 0 < cutoffFactor B := by
  have hb0 : 0 < B := zero_lt_one.trans_le hb
  unfold cutoffFactor
  positivity

theorem Isometry.clipped_bound (h : Isometry (D^2) (Dy03LowSieve.cell S t n) v ε)
    (he : ε ≤ 1) (hv : ∀ m ∈ S, 0 ≤ v m) (hf : Test D f) (hg : Test D g)
    (hb : 1 ≤ B) (hm : 0 < M)
    (hh : mean S t (fun m => ((g m)^2)^2) n ≤ (B^5*M)^4) :
    |mean S t (fun m => f m*(g m-clipped (cutoffFactor B*M) g m)*v m) n| ≤
      (M/8) * rms S t f n := by
  have hp := mul_pos (cutoffFactor_pos hb) hm
  apply le_of_mul_le_mul_left _ hp
  exact (h.tail he hv hf hg hp.le hh).trans_eq (by unfold cutoffFactor; ring)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Correction
/-! 两组质量在检验平方上接近计数平均时，以条件投影控制初值。每次向候选端加截断后的投影。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

structure Calibration (L D : ℕ) (S A : Finset ℕ) (v : Mass) (B ε : ℝ) : Prop where
  chart : Chart L S
  family : DivisorFamily L A
  range : A ⊆ Icc 1 D
  cap : Limited A B
  nonneg : ∀ m ∈ S, 0 ≤ v m
  pos : 0 < ε
  small : 64 * B^10 * ε ≤ 1
  compare : Isometry (D*D^2) S v ε

def afterClip (S A : Finset ℕ) (v : Mass) (B M : ℝ) (r : Mass) (m : ℕ) :=
  r m - clipped (cutoffFactor B*M) (project S A 1 r) m * v m

variable {L D t n : ℕ} {S A : Finset ℕ} {M B ε x : ℝ} {r u v f : Mass}

theorem Calibration.one (h : Calibration L D S A v B ε) : 1 ≤ B :=
  h.cap.one h.family.one

theorem Calibration.small_fifth (h : Calibration L D S A v B ε) : ε * B^5 ≤ 1/8 := by
  have h0 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 5 ≤ 10)) h.pos.le
  linarith only [h0,h.small]

theorem Calibration.le_one (h : Calibration L D S A v B ε) : ε ≤ 1 := by
  have h0 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 5) h.one) h.pos.le
  linarith only [h0,h.small_fifth]

theorem Calibration.test (h : Calibration L D S A v B ε) (t : ℕ) (f : Mass) :
    Test (D^2) (project S A t f) :=
  (project_test h.range _ _ _).mono (Nat.le_self_pow (by decide) _)

theorem Chart.local_estimate (h : Chart L S) (ha : DivisorFamily L A) (hn : n ∈ S)
    (hm : 0 ≤ M)
    (hh : |mean S t (fun m => project S A t r m * r m) n| ≤ M * rms S t (project S A t r) n) :
    mean S t (fun m => (project S A t r m)^2) n ≤ M^2 := by
  rw [← h.energy_id ha hn,← rms_sq] at hh
  rw [← rms_sq]
  apply pow_le_pow_left₀ (rms_nn _ _ _ _)
  rcases (rms_nn S t (project S A t r) n).eq_or_lt with h0 | h0
  · exact h0 ▸ hm
  · apply le_of_mul_le_mul_right _ h0
    rw [← sq]
    exact (le_abs_self _).trans hh

theorem Calibration.initial (h : Calibration L D S A v B ε)
    (hu : Isometry (D*D^2) S u ε) : LocalBound S A (fun m => u m-v m) (2*ε) := by
  intro t ht n hn
  have hε := h.pos
  apply h.chart.local_estimate h.family hn (by positivity)
  let F := project S A t (fun m => u m-v m)
  have hd := (mem_Icc.mp (h.range h.family.one)).2
  have he : 1 ≤ D^2 := hd.trans (Nat.le_self_pow (by decide) D)
  have h1 := (hu.cell (h.range ht) n).linear h.pos.le he hn (h.test t (fun m => u m-v m))
  have h2 := (h.compare.cell (h.range ht) n).linear h.pos.le he hn (h.test t (fun m => u m-v m))
  have hh (m : ℕ) : F m*(u m-v m) = F m*(1-v m)-F m*(1-u m) := by ring
  change |mean S t (fun m => F m*(u m-v m)) n| ≤ 2*ε*rms S t F n
  simp_rw [hh]
  rw [mean_sub]
  exact (abs_sub _ _).trans ((add_le_add h2 h1).trans_eq (by ring))

theorem Chart.update (h : Chart L S) (ha : DivisorFamily L A) (hn : n ∈ S)
    (B M : ℝ) (r v z : Mass) (t : ℕ) :
    let F := project S A t z
    let G := project S A 1 r
    mean S t (fun m => F m * afterClip S A v B M r m) n =
      mean S t (fun m => F m*G m*(1-v m)) n +
      mean S t (fun m => F m*(G m-clipped (cutoffFactor B*M) G m)*v m) n := by
  intro F G
  have h1 (m : ℕ) : F m * afterClip S A v B M r m =
      F m*r m - F m*(clipped (cutoffFactor B*M) G m*v m) := mul_sub _ _ _
  simp_rw [h1]
  rw [mean_sub,← h.reproduce ha (one_dvd t) hn z r]
  unfold F G mean
  rw [← sub_div,← add_div,← sum_sub_distrib,← sum_add_distrib]
  exact congrArg (· / ((cell S t n).card:ℝ)) (sum_congr rfl fun _ _ => by ring)

theorem Calibration.halve (h : Calibration L D S A v B ε) (hm : 0 < M)
    (hr : LocalBound S A r M) : LocalBound S A (afterClip S A v B M r) (M/2) := by
  intro t ht n hn
  let z := afterClip S A v B M r
  let F := project S A t z
  let G := project S A 1 r
  have hi := h.compare.cell (h.range ht) n
  have hf : Test D F := project_test h.range _ _ _
  have hg : Test D G := project_test h.range _ _ _
  have hb : 0 < B := zero_lt_one.trans_le h.one
  have ht1 := hi.conditional h.pos.le (h.test t z) (h.test 1 r)
  have ht2 := hi.clipped_bound h.le_one h.nonneg hf hg h.one hm
    (hr.fourth_loose h.chart h.family h.cap ht hn)
  have h3 : ε * rms S t F n * rms S t G n ≤ (M/8) * rms S t F n := by
    have he : rms S t G n ≤ B^5*M := rms_le (by positivity)
      (hr.second h.chart h.family h.cap ht hn)
    have h4 : ε * rms S t G n ≤ (1/8)*M := (mul_le_mul_of_nonneg_left he h.pos.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h.small_fifth hm.le)
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right h4 (rms_nn _ _ _ _)).trans_eq (by ring)
  apply h.chart.local_estimate h.family hn (by positivity)
  rw [h.chart.update h.family hn B M r v z t]
  apply (abs_add_le _ _).trans
  exact (add_le_add (ht1.trans h3) ht2).trans
    (by linarith only [mul_nonneg hm.le (rms_nn S t F n)])

end
end GoldbachResearch.Dy03LowSieve

-- Dy03ClosedBudget
/-! 依照本地 ResearchBoundedCalibration 的紧性论证，将误差和剩余逐点预算一起取极小。
此处的误差用每格的条件投影二次矩衡量。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def residual (u v z : Mass) (m : ℕ) := u m-v m-z m*v m

def admissibleCorrections (S A : Finset ℕ) (u v : Mass) (K R : ℝ) : Set (ℝ × Mass) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ R ∧ (∀ m, |p.2 m| ≤ 2*K*(R-p.1)) ∧
    LocalBound S A (residual u v p.2) p.1}

variable {L D : ℕ} {S A : Finset ℕ} {B ε K R : ℝ} {u v z : Mass}

theorem continuous_mean {Y : Type} [TopologicalSpace Y] {F : Y → Mass}
    (hf : ∀ m, Continuous fun y => F y m) (S : Finset ℕ) (d n : ℕ) :
    Continuous (fun y => mean S d (F y) n) :=
  (continuous_finsetSum _ fun m _ => hf m).div_const _

theorem continuous_projection (S A : Finset ℕ) (u v : Mass) (t n : ℕ) :
    Continuous (fun p : ℝ × Mass => project S A t (residual u v p.2) n) := by
  have hh (m : ℕ) : Continuous (fun p : ℝ × Mass => residual u v p.2 m) :=
    continuous_const.sub (((continuous_apply m).comp continuous_snd).mul continuous_const)
  unfold project sector layer
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_mean (F := fun p : ℝ × Mass => residual u v p.2) hh S _ n)

theorem corrections_closed (S A : Finset ℕ) (u v : Mass) (K R : ℝ) :
    IsClosed (admissibleCorrections S A u v K R) := by
  have he : admissibleCorrections S A u v K R =
      {p : ℝ × Mass | 0 ≤ p.1} ∩ ({p | p.1 ≤ R} ∩
      ((⋂ m, {p | |p.2 m| ≤ 2*K*(R-p.1)}) ∩
      (⋂ t ∈ A, ⋂ n ∈ S, {p | mean S t
        (fun m => (project S A t (residual u v p.2) m)^2) n ≤ p.1^2}))) := by
    ext p
    simp only [admissibleCorrections,LocalBound,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
  rw [he]
  refine (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun m => isClosed_le ((continuous_apply m).comp continuous_snd).abs
      (continuous_const.mul (continuous_const.sub continuous_fst))
  · refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun n =>
      isClosed_iInter fun _ => isClosed_le ?_ (continuous_fst.pow 2)
    exact continuous_mean (F := fun p : ℝ × Mass => fun m =>
      (project S A t (residual u v p.2) m)^2) (fun m => (continuous_projection S A u v t m).pow 2)
      S t n

theorem corrections_compact (hK : 0 < K) (S A : Finset ℕ) (u v : Mass) (R : ℝ) :
    IsCompact (admissibleCorrections S A u v K R) := by
  let b : Mass := fun _ => 2*K*R
  have hb : IsCompact (Set.Icc ((0:ℝ),-b) (R,b)) := isCompact_Icc
  apply hb.of_isClosed_subset (corrections_closed _ _ _ _ _ _)
  intro p hp
  have hh (m : ℕ) : |p.2 m| ≤ b m :=
    (hp.2.2.1 m).trans (mul_le_mul_of_nonneg_left (sub_le_self _ hp.1) (by positivity))
  exact ⟨⟨hp.1,fun m => (abs_le.mp (hh m)).1⟩,hp.2.1,fun m => (abs_le.mp (hh m)).2⟩

theorem Calibration.improve (h : Calibration L D S A v B ε)
    (hz : (R,z) ∈ admissibleCorrections S A u v (cutoffFactor B) (2*ε)) (hr : 0 < R) :
    ∃ w : Mass, (R/2,w) ∈ admissibleCorrections S A u v (cutoffFactor B) (2*ε) := by
  let r := residual u v z
  let C := clipped (cutoffFactor B*R) (project S A 1 r)
  have he : residual u v (z+C) = afterClip S A v B R r := by
    funext n
    change u n-v n-(z n+C n)*v n = (u n-v n-z n*v n) - C n*v n
    ring
  have ht : R ≤ 2*ε := hz.2.1
  refine ⟨z+C,show 0 ≤ R/2 by positivity,show R/2 ≤ 2*ε by linarith,?_,?_⟩
  · intro m
    have hc : |C m| ≤ cutoffFactor B*R := clip_bound (mul_pos (cutoffFactor_pos h.one) hr).le _
    change |z m+C m| ≤ 2*cutoffFactor B*(2*ε-R/2)
    exact (abs_add_le _ _).trans ((add_le_add (hz.2.2.1 m) hc).trans_eq (by dsimp only; ring))
  · change LocalBound S A (residual u v (z+C)) (R/2)
    rw [he]
    exact h.halve hr hz.2.2.2

theorem Calibration.exact (h : Calibration L D S A v B ε)
    (hu : Isometry (D*D^2) S u ε) :
    ∃ z : Mass, (∀ m, |z m| ≤ 64 * B^10 * ε) ∧ LocalBound S A (residual u v z) 0 := by
  let T := admissibleCorrections S A u v (cutoffFactor B) (2*ε)
  have h0 : T.Nonempty := by
    refine ⟨(2*ε,0),mul_nonneg (by norm_num) h.pos.le,le_rfl,?_,?_⟩
    · intro m
      simp
    · have he : residual u v 0 = fun m => u m - v m := by
        funext m
        simp only [residual,Pi.zero_apply,zero_mul,sub_zero]
      change LocalBound S A (residual u v 0) (2*ε)
      rw [he]
      exact h.initial hu
  obtain ⟨⟨r,z⟩,hz,hmin⟩ := (corrections_compact (cutoffFactor_pos h.one) S A u v
    (2*ε)).exists_isMinOn h0 continuous_fst.continuousOn
  rcases (show 0 ≤ r from hz.1).eq_or_lt with he|hr
  · subst r
    exact ⟨z,fun m => (hz.2.2.1 m).trans_eq (by dsimp only [cutoffFactor]; ring),hz.2.2.2⟩
  · obtain ⟨w,hw⟩ := h.improve hz hr
    have hh : r ≤ r/2 := hmin hw
    linarith

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Fit
/-! 从零条件误差回到读数。先在理想周期上精确匹配，再把相对修正乘回有标记的真实合数权重。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def MatchesOn (A U W : Finset ℕ) (w : Mass) :=
  ∀ d ∈ A, ∀ f : Mass, PeriodicAt d f → weighted W w f = 2 * ∑ m ∈ U, f m

def FeasibleOn (A U W : Finset ℕ) :=
  ∃ w : Mass, (∀ m ∈ W, 0 ≤ w m ∧ w m ≤ 1) ∧ MatchesOn A U W w

variable {S A U W : Finset ℕ} {L X D E R j d n : ℕ} {u v z f r w : Mass} {B ε C : ℝ}

theorem LocalBound.vanish (hr : LocalBound S A r 0)
    (h : Chart L S) (ha : DivisorFamily L A) (hd : d ∈ A) (hn : n ∈ S) :
    mean S d r n = 0 := by
  have hh := (mean_jensen S d n (project S A d r)).trans (hr _ hd n hn)
  rw [h.project_mean ha hd (dvd_refl _) hn,zero_pow (by decide : 2 ≠ 0)] at hh
  exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))

theorem LocalBound.periodic (hr : LocalBound S A r 0)
    (h : Chart L S) (ha : DivisorFamily L A) (hd : d ∈ A) (hf : PeriodicAt d f) :
    (∑ m ∈ S, f m*r m) = 0 := by
  rcases S.eq_empty_or_nonempty with hs | ⟨n,hn⟩
  · rw [hs,sum_empty]
  have hh := h.mean_pair (one_dvd d) (ha.dvd _ hd) hn hf r
  have hz : mean S 1 (fun m => f m*r m) n = 0 := by
    rw [hh,← mean_const hn 1 0]
    exact mean_congr (fun m hm => by rw [hr.vanish h ha hd hm,mul_zero]) _ _
  have hc := cell_pos 1 hn
  rw [mean,div_eq_iff hc.ne',zero_mul,cell_one] at hz
  exact hz

theorem Calibration.fit (h : Calibration L D S A v B ε)
    (hu : Isometry (D*D^2) S u ε) :
    ∃ z : Mass, (∀ m, |z m| ≤ 64 * B^10 * ε) ∧
      ∀ d ∈ A, ∀ f : Mass, PeriodicAt d f →
        weighted S v (fun m => (1+z m)*f m) = weighted S u f := by
  obtain ⟨z,hz,hr⟩ := h.exact hu
  refine ⟨z,hz,fun d hd f hf => ?_⟩
  rw [← sub_eq_zero,weighted,weighted,← sum_sub_distrib]
  rw [← neg_eq_zero,← sum_neg_distrib,← hr.periodic h.chart h.family hd hf]
  exact sum_congr rfl fun m _ => by unfold residual; ring

theorem Regime.basket_fit [SieveScale X] (h : Regime X E R (j+1) C) (hp : FamilyAP C) (hx : pure X)
    (ha : DivisorFamily (cycleSize X (scope X R)) A) (hl : A ⊆ Icc 1 D)
    (hb : Limited A B) (hε : 0 < 3*positiveLoss X)
    (hs : 64*B^10*(3*positiveLoss X) ≤ 1) (hd : D^6 ≤ E) :
    ∃ z : Mass, (∀ m, |z m| ≤ 64*B^10*(3*positiveLoss X)) ∧
      ∀ d ∈ A, ∀ f : Mass, PeriodicAt d f →
        weighted (basket X E R) (candidateWeight X E R) (fun m => (1+z m)*f m) =
          2 * ∑ m ∈ marked X E, f m := by
  have hd' : (D*D^2)^2 ≤ E := by convert hd using 1; ring
  obtain ⟨hu,hv⟩ := h.isometries hp hx hd'
  have hc : Calibration (cycleSize X (scope X R)) D (modelSpace X E R) A
      (supplyDensity X E R) B (3*positiveLoss X) :=
    ⟨h.model_chart,ha,hl,hb,fun m _ => mul_nonneg (by have := h.scale_pos; positivity)
      (h.weight_nonneg _),hε,hs,hv⟩
  obtain ⟨z,hz,hh⟩ := hc.fit hu
  refine ⟨z,hz,fun d hmem f hf => ?_⟩
  have he := hh d hmem f hf
  rw [h.supply_integral] at he
  conv_rhs at he => rw [weighted,primeDensity,targetMass_test h.marked_model]
  apply mul_left_cancel₀ (div_pos h.scale_pos (by norm_num : (0:ℝ) < 2)).ne'
  rw [he]
  ring

theorem PeriodicAt.reflect (hf : PeriodicAt d f) (hd : d ∈ Icc 1 D) (X : ℕ) :
    PeriodicAt d (fun q => f (reflected X D q)) :=
  fun q => hf.modEq (reflected_mod hd
    (((Nat.mod_modEq q d).symm.add_left (reflected X D (q % d))).trans (reflected_sum _ _ hd)))

theorem Regime.reflect_fit [SieveScale X] (h : Regime X E R j C) (hp : FamilyAP C) (hx : pure X)
    (ha : A ⊆ Icc 1 D) (hz : ∀ m, |z m| ≤ 1)
    (hf : ∀ d ∈ A, ∀ f : Mass, PeriodicAt d f →
      weighted (basket X E R) (candidateWeight X E R) (fun m => (1+z m)*f m) =
        2 * ∑ m ∈ marked X E, f m) :
    FeasibleOn A (source X) (pool X E) := by
  refine ⟨fun m => trueWeight X E R m * (1+z (X-m)),?_,?_⟩
  · intro m _
    obtain ⟨h0,h1⟩ := abs_le.mp (hz (X-m))
    obtain ⟨h2,h3⟩ := h.bounded m
    exact ⟨mul_nonneg h2 (by linarith),by nlinarith⟩
  intro d hd f hg
  let F := fun q => f (reflected X D q)
  have he (q : ℕ) (hq : q ∈ interval X) : f (X-q) = F q :=
    hg.modEq (reflected_interval hq (ha hd)).symm
  have hw := h.sum_mirror hp hx (g := fun m => (1+z (X-m))*f m)
    (f := fun q => (1+z q)*F q) (fun q hq => by rw [Nat.sub_sub_self (interval_spec hq).1,he q hq])
  rw [← h.source_eq hx,mirror_sum (marked_subset _ _),
    sum_congr rfl (fun q hq => he _ (marked_subset _ _ hq))]
  have hh := hw.trans (hf _ hd F (hg.reflect (ha hd) _))
  simpa only [weighted,mul_assoc] using hh

theorem FeasibleOn.enlarge (h : FeasibleOn A U W) (hw : W ⊆ S) : FeasibleOn A U S := by
  obtain ⟨w,h1,h2⟩ := h
  refine ⟨restrictedMass W w,fun m _ => ?_,fun d hd f hf => ?_⟩
  · unfold restrictedMass
    split
    · exact h1 _ ‹_›
    · norm_num
  · rw [restrict_weighted hw,h2 _ hd _ hf]

end
end GoldbachResearch.Dy03LowSieve

-- Dy03DynCost
/-! 同时改变筛限和所需精度。这里只用实际筛限计算截断容斥的周期。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Filter
noncomputable section

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

def tunedHeight (X : ℕ) (r : ℝ) := ⌊exp (log X / (400 * r * log (log X)))⌋₊

abbrev customScale (X z N : ℕ) : SieveScale X := ⟨z, N⟩

variable {X z N : ℕ} {r θ : ℝ}

theorem tuned_floor (h : 1 ≤ r) (hl : 0 < log X) (hll : 0 < log (log X))
    (hm : r * log (log X)^2 ≤ sqrt (log X)) :
    sieveHeight X ≤ tunedHeight X r := by
  have h0 : 0 < r := zero_lt_one.trans_le h
  apply Nat.floor_mono
  rw [Real.exp_le_exp,le_div_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left hm (sqrt_nonneg (log X))
  rw [mul_self_sqrt hl.le] at hh
  linarith only [hh]

theorem tuned_cap (h : 1 ≤ r) (hθ : 0 < θ) (hx : 0 < X) (hl : 0 < log X)
    (hll : 0 < log (log X)) (hb : 1 / (400 * θ) ≤ log (log X)) :
    tunedHeight X r ≤ level X θ := by
  have hr : 0 < r := zero_lt_one.trans_le h
  apply Nat.floor_mono
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hx),Real.exp_le_exp,
    div_le_iff₀ (by positivity)]
  have hh := (div_le_iff₀ (by positivity : 0 < 400 * θ)).mp hb
  have he : 1 ≤ θ * (400 * r * log (log X)) := by
    linarith only [hh,mul_le_mul_of_nonneg_right h (mul_nonneg hθ.le hll.le)]
  linarith only [mul_le_mul_of_nonneg_left he hl.le]

theorem tuned_log_bound (h : 1 ≤ r) (hll : 0 < log (log X))
    (hn : 1 ≤ N) (he : N = tunedHeight X r) :
    400 * r * log (log X) * log N ≤ log X := by
  have hr : 0 < r := zero_lt_one.trans_le h
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hh : log N ≤ log X / (400 * r * log (log X)) := by
    rw [Real.log_le_iff_le_exp hp,he]
    exact Nat.floor_le (by positivity)
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < 400 * r * log (log X))).mp hh

theorem tuned_log_lower (h : 1 ≤ r) (hll : 0 < log (log X))
    (hn : 1 ≤ N) (hN : 4 ≤ log N) (he : N = tunedHeight X r) :
    log X ≤ 500 * r * log (log X) * log N := by
  have hr : 0 < r := zero_lt_one.trans_le h
  have hp : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hn
  have ht : exp (log X / (400 * r * log (log X))) < (N:ℝ) + 1 := by
    rw [he]
    exact Nat.lt_floor_add_one _
  have hb := log_le_log (exp_pos _) (ht.le.trans (show (N:ℝ)+1 ≤ 2*N by linarith))
  rw [log_exp,log_mul (by norm_num) (by linarith)] at hb
  have hd : log X / (400*r*log (log X)) ≤ 5/4 * log N := by
    linarith only [hb,hN,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [(div_le_iff₀ (by positivity)).mp hd]

theorem tuned_cost (hx : 0 < X) (hl : 0 < log X) (hll : 0 < log (log X))
    (hs : 448 ≤ sqrt (log X)) (h : 1 ≤ r)
    (hm : r * log (log X)^2 ≤ sqrt (log X)) (hz : 4 ≤ z)
    (hz' : log z ≤ r * log (log X)^2)
    (he : N = tunedHeight X r) (hn : 1 ≤ N)
    (hc : cutoff X ≤ N) (h1 : 4 ≤ log N) (h2 : 4 ≤ log (log N)) :
    z^(6 * depth N + 28) ≤ X := by
  have hz0 := log_nonneg (Nat.one_le_cast.mpr (show 1 ≤ z by omega) : (1:ℝ) ≤ z)
  have hN : 1 < log N := by linarith
  have hp := log_pos hN
  have h3 := relative_logs hc hl h1 h2
  have h4 := (depth_range hN).2
  have h5 : 448 * log z ≤ log X := by
    exact (mul_le_mul hs (hz'.trans hm) hz0 (sqrt_nonneg _)).trans_eq
      (mul_self_sqrt hl.le)
  have h6 : 400 * log N * log z ≤ log X * log (log X) := by
    linarith only [mul_le_mul_of_nonneg_left hz' (zero_lt_one.trans hN).le,
      mul_le_mul_of_nonneg_right (tuned_log_bound h hll hn he) hll.le]
  apply length_power hx hz
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_right h4 hz0,mul_le_mul_of_nonneg_left h3 hl.le,
    mul_le_mul_of_nonneg_right h5 hp.le,h6]

theorem tuned_cover (hb : cutoff X ≤ sieveHeight X) (h : 1 ≤ r) (hl : 0 < log X) (hll : 0 < log (log X))
    (hm : r * log (log X)^2 ≤ sqrt (log X)) (hz : 4 ≤ z)
    (hz' : log z ≤ r * log (log X)^2) :
    z ≤ tunedHeight X r := by
  have hh : z ≤ cutoff X :=
    Nat.le_floor ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr (by omega : 0 < z))).mp
      (hz'.trans hm))
  exact hh.trans (hb.trans (tuned_floor h hl hll hm))

end
end GoldbachResearch.Dy03LowSieve

-- Dy03DynRegime
/-! 从原题的区间与容量输入提取只需重算筛尾的通用参数。 -/

namespace GoldbachResearch.Dy03LowSieve
open Real Filter
noncomputable section

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

structure HeightData (N : ℕ) : Prop where
  large : 1536 ≤ N
  first : 4 ≤ log N
  second : 4 ≤ log (log N)
  harmonic : Dy03LowSieve.harmonic (N^2) ≤ 2*log (log N)
  tilt : 4*log (log N) ≤ sqrt (log N)
  density : ∀ z ≤ N, 1 ≤ (N:ℝ)*saving z

variable {X z N E R : ℕ} {r c A : ℝ}

theorem WheelLimit.height_data (hw : WheelLimit c) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, HeightData N := by
  filter_upwards [eventually_ge_atTop 1536,natLog_top.eventually_ge_atTop 4,
    (tendsto_log_atTop.comp natLog_top).eventually_ge_atTop 4,hw.harmonic hc,
    natLog_top.eventually (log_sqrt_small (by norm_num : (0:ℝ) < 1/4)),hw.saving hc]
    with N h1 h2 h3 h4 h5 h6
  change log (log N) ≤ 1/4 * sqrt (log N) at h5
  exact ⟨h1,h2,h3,h4,by linarith only [h5],h6⟩

theorem retune (h : Regime X E R 1 A) (he : N ≤ E) (hz : 4 ≤ z) (hzn : z ≤ N)
    (hc : z^(6*depth N+28) ≤ X) (hn : HeightData N) :
    @Regime X (customScale X z N) E R 1 A := by
  have hr : N ≤ R := he.trans ((Nat.le_self_pow (by decide : 1+1 ≠ 0) _).trans h.available)
  obtain ⟨⟨h1,h2,h3,_,h4,h5,h6,h7,_,_,_,_,_,_,_,_⟩,_,h8,h9⟩ := h
  let _ : SieveScale X := customScale X z N
  refine ⟨⟨h1,h2,h3,hr,h4,h5,h6,h7,hz,hzn,?_,?_,hc,hn.harmonic,hn.tilt,
    hn.density z hzn⟩,he,h8,h9⟩
  · exact le_trans (by decide : 4 ≤ 1536) hn.large
  · exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 4) hn.first

theorem WheelLimit.tune_ready (hw : WheelLimit c) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ r : ℝ, 1 ≤ r → r * log (log X)^2 ≤ sqrt (log X) →
      ∀ z : ℕ, 4 ≤ z → log z ≤ r * log (log X)^2 →
      let N := tunedHeight X r
      HeightData N ∧ cutoff X ≤ N ∧ ∀ A : ℝ,
        Regime X (powerLevel 1 X) (spanLevel X) 1 A →
        @Regime X (customScale X z N) (powerLevel 1 X) (spanLevel X) 1 A := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hw.height_data hc)
  have ht := tendsto_log_atTop.comp natLog_top
  filter_upwards [eventually_ge_atTop 1,height_top.eventually_ge_atTop K,cutoff_height,
    natLog_top.eventually_ge_atTop 1,ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (1 / (400 * exponent 1)),
    (tendsto_sqrt_atTop.comp natLog_top).eventually_ge_atTop 448]
    with X hx hk hb hl hll hd hs r h hm z hz hz' N
  have h1 : 0 < log X := zero_lt_one.trans_le hl
  have h2 : 0 < log (log X) := zero_lt_one.trans_le hll
  have hf : sieveHeight X ≤ N := tuned_floor h h1 h2 hm
  have hn := hK N (hk.trans hf)
  have h3 : 1 ≤ N := (by decide : 1 ≤ 1536).trans hn.large
  have he : N ≤ powerLevel 1 X := tuned_cap h (exponent_range 1).1 hx h1 h2 hd
  have hzN : z ≤ N := tuned_cover hb h h1 h2 hm hz hz'
  have hc' := tuned_cost hx h1 h2 hs h hm hz hz' (show N = tunedHeight X r from rfl) h3
    (hb.trans hf) hn.first hn.second
  exact ⟨hn,hb.trans hf,fun _ h0 => retune h0 he hz hzN hc' hn⟩

end
end GoldbachResearch.Dy03LowSieve
