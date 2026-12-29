import Mathlib
import Conjectures.TriangleLogSaving.Zj06

/- We use our mixed bound Zj06 and the verified Dyadic Fourier
tools by smars367 in Zy02. The projection to one angle and the use of line
energies are motivated by smars367 in Zi07. Here we project first,
then apply the nonlinear map, and use both a total energy and
a uniform estimate. We use the mixing lemma from jinyouzhi in Zi04. -/

open KingOrbitWindow
namespace ShortPhase
open Filter Set MeasureTheory ZIWindow
open Real (log)
open scoped Topology
noncomputable section
variable {K : ℕ}

abbrev Line (K : ℕ) := Pr K → ℤ
def record (p q r u : Pr K) : Line K :=
  fun i => if i = p ∨ i = q then 1 else if i = r ∨ i = u then -1 else 0

def Close (k : Line K) :=
  ∃ p ∈ top K, ∃ q ∈ top K, ∃ r ∈ top K, ∃ u ∈ top K,
    p.val < q.val ∧ r.val < u.val ∧ p ≠ r ∧ p ≠ u ∧ q ≠ r ∧ q ≠ u ∧
    p.val*q.val < r.val*u.val ∧
    ((r.val*u.val:ℕ):ℝ) ≤ ((p.val*q.val:ℕ):ℝ) + (log K)^3 ∧
    ∀ i, k i = record p q r u i

lemma prime_pair {p q r u : Pr K} (hp : p ∈ top K) (hq : q ∈ top K)
    (hr : r ∈ top K) (hu : u ∈ top K) (hl : p.val < q.val) (hg : r.val < u.val)
    (he : p.val*q.val = r.val*u.val) : p = r ∧ q = u := by
  have H {v : Pr K} (h : v ∈ top K) : Nat.Prime v.val := (Finset.mem_filter.mp h).2.1
  have hd : p.val ∣ r.val*u.val := he ▸ dvd_mul_right _ _
  rcases (H hp).dvd_mul.mp hd with h | h
  · have e := (Nat.prime_dvd_prime_iff_eq (H hp) (H hr)).mp h
    subst_vars
    rw [e] at he
    exact ⟨Fin.ext e,Fin.ext (Nat.eq_of_mul_eq_mul_left (H hr).pos he)⟩
  have e := (Nat.prime_dvd_prime_iff_eq (H hp) (H hu)).mp h
  rw [e,mul_comm r.val] at he
  have := Nat.eq_of_mul_eq_mul_left (H hu).pos he
  omega


def dataRange (K : ℕ) :=
  top K ×ˢ (top K ×ˢ Finset.Icc 1 ⌊(log K)^3⌋₊)
def Names (k : Line K) (d : Pr K × Pr K × ℕ) :=
  ∃ r ∈ top K, ∃ u ∈ top K, r.val < u.val ∧
    d.1.val*d.2.1.val + d.2.2 = r.val*u.val ∧ k = record d.1 d.2.1 r u

lemma Close.name {k : Line K} (h : Close k) : ∃ d ∈ dataRange K, Names k d := by
  obtain ⟨p,hp,q,hq,r,hr,u,hu,_,hru,_,_,_,_,hlt,hle,he⟩ := h
  let n := r.val*u.val-p.val*q.val
  have hn : n ∈ Finset.Icc 1 ⌊(log K)^3⌋₊ := by
    refine Finset.mem_Icc.mpr ⟨by unfold n; omega, Nat.le_floor ?_⟩
    unfold n
    rw [Nat.cast_sub hlt.le]
    linarith
  exact ⟨(p,q,n),Finset.mem_product.mpr ⟨hp,Finset.mem_product.mpr ⟨hq,hn⟩⟩,
    r,hr,u,hu,hru,Nat.add_sub_of_le hlt.le,funext he⟩

lemma Names.unique {k l : Line K} {d : Pr K × Pr K × ℕ} (h : Names k d)
    (h' : Names l d) : k = l := by
  obtain ⟨p,hp,q,hq,hpq,he,rfl⟩ := h
  obtain ⟨r,hr,u,hu,hru,he',rfl⟩ := h'
  obtain ⟨rfl,rfl⟩ := prime_pair hp hq hr hu hpq hru (he.symm.trans he')
  rfl

lemma count_nat (E : Finset (Line K)) (h : ∀ k ∈ E, Close k) :
    E.card ≤ (top K).card * ((top K).card * ⌊(log K)^3⌋₊) := by
  choose! f hf he using fun k hk => (h k hk).name
  have hi : Set.InjOn f (E : Set (Line K)) := by
    intro k hk l hl hkl
    exact (he k hk).unique (hkl.symm ▸ he l hl)
  have hd := Finset.card_le_card_of_injOn f hf hi
  simpa [dataRange,Nat.card_Icc] using hd

def numC := Real.log 4 + 1

lemma count_upper : ∀ᶠ K : ℕ in atTop, ((top K).card:ℝ) ≤ numC * K / log K := by
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  filter_upwards [he] with K hk
  have hh : (top K).card ≤ K.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ p.isLt,(Finset.mem_filter.mp hp).2.1⟩
  rw [Nat.floor_natCast] at hk
  exact le_trans (by exact_mod_cast hh : ((top K).card:ℝ) ≤ K.primeCounting) hk


lemma count_real (hl : 1 ≤ log K) (hup : ((top K).card:ℝ) ≤ numC*K/log K)
    (E : Finset (Line K)) (h : ∀ k ∈ E, Close k) :
    (E.card:ℝ) ≤ numC^2 * (K:ℝ)^2 * log K := by
  have hl' : 0 < log K := by linarith
  have hc : 0 ≤ numC := add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hn := Nat.floor_le (by positivity : 0 ≤ (log K)^3)
  have he := Nat.cast_le (α := ℝ) |>.mpr (count_nat E h)
  push_cast at he
  refine he.trans ?_
  calc
    _ ≤ (numC*K/log K) * ((numC*K/log K)*(log K)^3) := by gcongr
    _ = _ := by field_simp

def weight (k : Line K) (z : ℤ) :=
  ∏ i ∈ Finset.univ.filter (fun i => k i = z), i.val

lemma Close.order {k : Line K} (h : Close k) : weight k 1 < weight k (-1) := by
  obtain ⟨p,hp,q,hq,r,hr,u,hu,hpq,hru,hpr,hpu,hqr,hqu,hlt,_,he⟩ := h
  have hpq' : p ≠ q := by omega
  have hru' : r ≠ u := by omega
  have h1 : Finset.univ.filter (fun i => k i = 1) = {p,q} := by
    ext i
    simp only [he,record,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert,Finset.mem_singleton]
    split_ifs <;> grind
  have h2 : Finset.univ.filter (fun i => k i = -1) = {r,u} := by
    ext i
    simp only [he,record,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert,Finset.mem_singleton]
    split_ifs <;> grind
  rwa [weight,weight,h1,h2,Finset.prod_pair hpq',Finset.prod_pair hru']

lemma Close.no_neg {k l : Line K} (h : Close k) (h' : Close l) : k ≠ -l := by
  rintro rfl
  have e := h.order
  simp [weight,neg_eq_iff_eq_neg] at e
  exact (not_lt_of_ge (le_of_lt h'.order)) e

lemma Close.signs {k : Line K} (h : Close k) (i : Pr K) : k i = 0 ∨ k i = 1 ∨ k i = -1 := by
  obtain ⟨p,_,q,_,r,_,u,_,_,_,_,_,_,_,_,_,he⟩ := h
  rw [he,record]
  split_ifs <;> simp


def ray (k : Line K) (m : ℤ) : Line K := fun i => m*k i

lemma ray_unique {k l : Line K} (h : Close k) (h' : Close l)
    {p : Pr K} (hk : k p = 1) {a b : ℤ} (ha : a ≠ 0)
    (he : ray k a = ray l b) : k = l ∧ a = b := by
  have h1 : a = b*l p := by simpa only [ray,hk,mul_one] using congrFun he p
  rcases h'.signs p with hp | hp | hp
  · rw [hp,mul_zero] at h1
    contradiction
  · rw [hp,mul_one] at h1
    subst b
    exact ⟨funext fun i => mul_left_cancel₀ ha (congrFun he i),rfl⟩
  rw [hp,mul_neg_one] at h1
  exfalso
  apply h.no_neg h'
  ext i
  apply mul_left_cancel₀ ha
  have hx : a * k i = b * l i := congrFun he i
  rw [hx,Pi.neg_apply,h1,neg_mul_neg]

lemma Close.coords {k : Line K} (h : Close k) :
    ∃ q : KingOrbitWindow.Ix → Pr K, Function.Injective q ∧
      (∀ i, q i ∈ top K ∧ (k (q i) = 1 ∨ k (q i) = -1)) ∧
      (∀ p, p ∉ Set.range q → k p = 0) := by
  obtain ⟨p,hp,q,hq,r,hr,u,hu,hpq,hru,hpr,hpu,hqr,hqu,_,_,he⟩ := h
  have hpq' : p ≠ q := by omega
  have hru' : r ≠ u := by omega
  refine ⟨![p,q,r,u],?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hpq',hpr,hpu,hqr,hqu,hru',hpq'.symm,hpr.symm,hpu.symm,hqr.symm,hqu.symm,hru'.symm]
  · intro i
    fin_cases i <;> simp [he,record,hp,hq,hr,hu,hpr.symm,hpu.symm,hqr.symm,hqu.symm]
  intro i hi
  have h1 (j) := show ![p,q,r,u] j ≠ i from fun e => hi ⟨j,e⟩
  simp [he,record,show i ≠ p from (h1 0).symm,show i ≠ q from (h1 1).symm,
    show i ≠ r from (h1 2).symm,show i ≠ u from (h1 3).symm]


lemma many : ∀ᶠ K : ℕ in atTop, 8 ≤ (top K).card := by
  obtain ⟨_,_,_,h⟩ := ZReg.abundance 1 one_pos
  filter_upwards [h,small_ratio 32 one_pos,ZJ3.scale,eventually_ge_atTop 1] with K hK hr hl hk
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  have hl' : 0 < log K := lt_of_lt_of_le (by norm_num : (0:ℝ) < 200) hl.1
  have hx := (div_le_iff₀ hk').mp hr
  have hy : 32 ≤ (K:ℝ) / log K := (le_div_iff₀ hl').mpr (by linarith)
  have ha : (K:ℝ)/log K/4 ≤ (top K).card := hK.1
  exact_mod_cast (show (8:ℝ) ≤ (top K).card by linarith)

lemma Close.free {k : Line K} (h : Close k) (hn : 8 ≤ (top K).card) :
    ∃ (P : Finset (Pr K)) (q : KingOrbitWindow.Ix → Pr K),
      P ⊆ top K ∧ (top K).card ≤ 2*P.card ∧ Function.Injective q ∧
      (∀ i, q i ∈ top K ∧ q i ∉ P) ∧
      (∀ i, k (q i) = 1 ∨ k (q i) = -1) ∧ ∀ p ∈ P, k p = 0 := by
  obtain ⟨q,hq,ht,hz⟩ := h.coords
  let T := Finset.univ.image q
  have hT : T.card = 4 := by rw [Finset.card_image_of_injective _ hq]; simp [KingOrbitWindow.Ix]
  have hsub : T ⊆ top K := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact (ht i).1
  refine ⟨top K \ T,q,Finset.sdiff_subset,?_,hq,?_,fun i => (ht i).2,?_⟩
  · rw [Finset.card_sdiff_of_subset hsub,hT]
    omega
  · exact fun i => ⟨(ht i).1,fun hmem => (Finset.mem_sdiff.mp hmem).2
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  intro p hp
  apply hz
  rintro ⟨i,rfl⟩
  exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)


def spanBound (K : ℕ) (C r : ℝ) :=
  C * (log K)^4 / (K:ℝ)^2 * (1/(2*r))^4 * (log (K/(1/(2*r))^4))^2

lemma log_control (hl : 1 ≤ log K) (hk : 0 < K) {r : ℝ} (hr : 1 ≤ r) :
    (log (K/(1/(2*r))^4))^2 ≤ 169 * (log K)^2 * r := by
  have hrp : 0 < r := by linarith
  have hh := Real.one_le_sqrt.mpr hr
  have h2 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h3 : log r ≤ 2 * Real.sqrt r := by
    have he := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt r)
    rw [Real.log_sqrt hrp.le] at he
    linarith
  have he : log (K/(1/(2*r))^4) = log K + 4*(log 2+log r) := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,
      Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_mul (by norm_num) hrp.ne']
    push_cast
    ring
  have ha : log K ≤ log K * Real.sqrt r := le_mul_of_one_le_right (by linarith) hh
  have hb : Real.sqrt r ≤ log K * Real.sqrt r := le_mul_of_one_le_left (by positivity) hl
  rw [he,show 169 * (log K)^2 * r = (13 * log K * Real.sqrt r)^2 by
    rw [mul_pow,Real.sq_sqrt hrp.le]; ring]
  apply pow_le_pow_left₀ _ _ 2
  · linarith [Real.log_nonneg hr,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  linarith

lemma span_control (hl : 1 ≤ log K) (hk : 0 < K) {r C : ℝ}
    (hr : 1 ≤ r) (hc : 0 < C) :
    (K:ℝ) * spanBound K C r ≤ 169 * C * (log K)^6 / K / r^3 := by
  have h : 0 < r := by linarith
  unfold spanBound
  calc
    _ ≤ (K:ℝ) * (C * (log K)^4 / (K:ℝ)^2 * (1/(2*r))^4 * (169*(log K)^2*r)) := by
      gcongr
      exact log_control hl hk hr
    _ ≤ _ := by
      field_simp
      <;> nlinarith [show 0 ≤ C*(log K)^6 by positivity]


def mixPt (P : Finset (Pr K)) (x y : Angle K) : Angle K :=
  fun i => if i ∈ P then y i else x i

def hop (q : KingOrbitWindow.Ix → Pr K) (t : Four) (s : Sides)
    (x : Angle K) : Angle K :=
  fun p => x p + ∑ i ∈ s, if p = q i then t i else 0

def diff (f : Angle K → ℝ) (q : KingOrbitWindow.Ix → Pr K) (t : Four) :=
  delta (fun s x => f (hop q t s x))

lemma hop_cont (q : KingOrbitWindow.Ix → Pr K) (t : Four) (s : Sides) :
    Continuous (hop q t s) := by
  apply continuous_pi
  intro p
  unfold hop
  fun_prop

lemma diff_cont {f : Angle K → ℝ} (hf : Continuous f)
    (q : KingOrbitWindow.Ix → Pr K) (t : Four) : Continuous (diff f q t) := by
  unfold diff delta
  apply continuous_finsetSum
  intro s _
  exact continuous_const.mul (hf.comp (hop_cont q t s))

lemma mixed_mean {f : Angle K → ℝ} {e : Angle K → ℂ} (hf : Continuous f)
    (he : Continuous e) (h1 : ∀ x, ‖e x‖ = 1)
    {P : Finset (Pr K)} (hz : ∀ x y, e (mixPt P x y) = e x)
    {b : ℝ} (hb : ∀ x, |∫ y, f (mixPt P x y) ∂sample K| ≤ b) :
    ‖∫ x, (f x:ℂ)*e x ∂sample K‖ ≤ b := by
  letI : IsProbabilityMeasure (sample K) := ZIMix.probability _
  let g := fun x => (f x:ℂ)*e x
  let T := fun a : Angle K × Angle K => mixPt P a.1 a.2
  have hg : Continuous g := (Complex.continuous_ofReal.comp hf).mul he
  have hi : Integrable g (sample K) := hg.continuousOn.integrableOn_compact isCompact_Icc
  have hp : MeasurePreserving T ((sample K).prod (sample K)) (sample K) :=
    ZIMix.preserving P
  have hj : Integrable (fun x => g (T x)) ((sample K).prod (sample K)) := by
    apply (integrable_map_measure hg.aestronglyMeasurable hp.measurable.aemeasurable).mp
    rwa [hp.map_eq]
  change ‖∫ x, g x ∂sample K‖ ≤ b
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable,
    integral_prod _ hj]
  refine (norm_integral_le_of_norm_le_const (C := b) ?_).trans (by simp)
  filter_upwards with x
  simp only [Function.comp_def,g,T,hz,integral_mul_const,integral_complex_ofReal,
    norm_mul,h1,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact hb x



open UnitAddTorus
open Dyadic (per τ liftF rep rep_eq rep_int angle ω πT char_eq B char_int
  lift_mem lift_shift fourier_translate Tor Weak weak_coeff)
open scoped ComplexConjugate
variable {f : Angle K → ℝ} {k : Line K} {q : KingOrbitWindow.Ix → Pr K}

def LP (f : Angle K → ℝ) := MemLp f 2 (sample K)
def cf (f : Angle K → ℝ) (n : Line K) : ℂ := mFourierCoeff (liftF f) n
def readOut (k : Line K) (x : Angle K) := ∑ i, (k i:ℝ)*x i
def osc1 (m : ℤ) (x : ℝ) :=
  Complex.exp (Complex.I * ((-2 * Real.pi * (m:ℝ) * x : ℝ) : ℂ))
def wave (n : Line K) (x : Angle K) := osc1 1 (readOut n x)

lemma wavecf (f : Angle K → ℝ) (n : Line K) :
    cf f n = ∫ x in B (K+1), (f x:ℂ) * wave n x := by
  have he (x : Angle K) : mFourier (-n) (πT x) = wave n x := by
    rw [char_eq,wave,osc1,mul_comm Complex.I]
    suffices h : angle (-n) x = -2 * Real.pi * (1:ℤ) * readOut n x by rw [h]
    simp only [angle,ω,Pi.neg_apply,Int.cast_neg,Int.cast_one,readOut,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← rep_int,cf,mFourierCoeff]
  apply integral_congr_ae
  filter_upwards with t
  rw [← he,rep_eq,smul_eq_mul,mul_comm]
  rfl

lemma cf_sum {α : Type} {S : Finset α} {u : α → Angle K → ℝ}
    (hu : ∀ i ∈ S, LP (u i)) (n : Line K) :
    cf (fun x => ∑ i ∈ S, u i x) n = ∑ i ∈ S, cf (u i) n := by
  simp only [cf,mFourierCoeff,smul_eq_mul]
  rw [← integral_finsetSum S (fun i hi => char_int (lift_mem (hu i hi)) n)]
  simp only [liftF,Complex.ofReal_sum,Finset.mul_sum]

lemma cf_scale (f : Angle K → ℝ) (a : ℝ) (n : Line K) :
    cf (fun x => a*f x) n = (a:ℂ)*cf f n := by
  simp only [wavecf,Complex.ofReal_mul,mul_assoc,integral_const_mul]


lemma hop_insert (q : KingOrbitWindow.Ix → Pr K) (t : Four) {i : KingOrbitWindow.Ix}
    {s : Sides} (hi : i ∉ s) (x : Angle K) :
    hop q t (insert i s) x = hop q t s (τ (q i) (t i) x) := by
  funext p
  unfold hop τ
  rw [Finset.sum_insert hi]
  by_cases h : p = q i
  · rw [h, Function.update_self,if_pos rfl,add_assoc]
  rw [Function.update_of_ne h,if_neg h,zero_add]

lemma hop_per (hf : per f) (q : KingOrbitWindow.Ix → Pr K) (t : Four) (s : Sides) :
    per (fun x => f (hop q t s x)) := by
  intro x i
  change f (hop q t s (τ i 1 x)) = _
  rw [show hop q t s (τ i 1 x) = τ i 1 (hop q t s x) by
    ext p
    by_cases h : p = i
    · subst p; simp [hop,τ]; ring
    simp only [hop,τ,Function.update_of_ne h],hf]

lemma four_shift (hf : per f) (p : Pr K) (t : ℝ) (n : Line K) :
    cf (fun x => f (τ p t x)) n = Dyadic.phase (ω p n) t * cf f n := by
  unfold cf
  rw [← fourier_translate]
  congr 1
  exact funext fun x => (lift_shift hf x p t).symm

lemma hop_cf (hf : per f) {n : Line K} {t : Four}
    (hp : ∀ i, Dyadic.phase (ω (q i) n) (t i) = -1) (s : Sides) :
    cf (fun x => f (hop q t s x)) n = (sign s:ℂ) * cf f n := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : hop q t ∅ = id := by ext x i; simp [hop]
    simp [h0,sign]
  | @insert i s hi ih =>
    simp_rw [hop_insert q t hi]
    rw [four_shift (hop_per hf q t s),hp,ih]
    simp only [sign,Finset.card_insert_of_notMem hi,pow_succ,Complex.ofReal_mul,
      Complex.ofReal_neg,Complex.ofReal_one]
    ring

lemma lp_cont (hc : Continuous f) : LP f := by
  unfold LP
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  exact (hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc

lemma signed_cf (hf : per f) (hc : Continuous f) {n : Line K} {t : Four}
    (hp : ∀ i, Dyadic.phase (ω (q i) n) (t i) = -1) :
    cf (diff f q t) n = 16 * cf f n := by
  have h (s : Sides) : LP (fun x => sign s * f (hop q t s x)) :=
    lp_cont (continuous_const.mul (hc.comp (hop_cont q t s)))
  unfold diff delta
  rw [cf_sum (fun s _ => h s)]
  have he (s : Sides) :
      cf (fun x => sign s * f (hop q t s x)) n = cf f n := by
    rw [cf_scale,hop_cf hf hp,← mul_assoc,← Complex.ofReal_mul,← sq,
      ← sq_abs,sg,one_pow,Complex.ofReal_one,one_mul]
  simp only [he,Finset.sum_const,Finset.card_univ,sides_card,nsmul_eq_mul]
  norm_num


def halfTurn (m : ℤ) : Four := fun _ => 1/(2*(m:ℝ))

lemma half_abs {m : ℤ} (i : KingOrbitWindow.Ix) :
    |halfTurn m i| = 1/(2*|(m:ℝ)|) := by
  rw [halfTurn,abs_div,abs_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

lemma half_valid {m : ℤ} (hm : m ≠ 0) (i : KingOrbitWindow.Ix) :
    0 < |halfTurn m i| ∧ |halfTurn m i| ≤ 1/2 := by
  have h : 1 ≤ |(m:ℝ)| := by exact_mod_cast (show 1 ≤ |m| from Int.add_one_le_iff.mpr (abs_pos.mpr hm))
  rw [half_abs]
  constructor
  · positivity
  gcongr
  linarith

lemma half_phase {m : ℤ} (hm : m ≠ 0) (hk : ∀ i, k (q i) = 1 ∨ k (q i) = -1)
    (i : KingOrbitWindow.Ix) :
    Dyadic.phase (ω (q i) (ray k m)) (halfTurn m i) = -1 := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  have he : ω (q i) (ray k m) * halfTurn m i = Real.pi * k (q i) := by
    unfold ω halfTurn ray
    push_cast
    field_simp
  unfold Dyadic.phase
  rw [he]
  rcases hk i with h | h
  · rw [h,Int.cast_one,mul_one,Complex.exp_pi_mul_I]
  rw [h,Int.cast_neg,Int.cast_one,mul_neg_one,Complex.ofReal_neg,neg_mul,
      Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one]

def UniformMixed (K : ℕ) (C : ℝ) (f : Angle K → ℝ) : Prop :=
  ∀ P ⊆ top K, (top K).card ≤ 2*P.card →
    ∀ q : KingOrbitWindow.Ix → Pr K, Function.Injective q →
      (∀ i, q i ∈ top K ∧ q i ∉ P) → ∀ x : Angle K, ∀ t : Four,
      (∀ i, 0 < |t i| ∧ |t i| ≤ 1/2) →
      |∫ y, diff f q t (mixPt P x y) ∂sample K| ≤
        C * (log K)^4 / (K:ℝ)^2 * rho t * (log (K/rho t))^2

lemma one_coeff (hf : per f) (hc : Continuous f) {C : ℝ} (hb : UniformMixed K C f)
    (hn : 8 ≤ (top K).card) (hk : Close k) {m : ℤ} (hm : m ≠ 0) :
    ‖cf f (ray k m)‖ ≤ spanBound K C |(m:ℝ)| := by
  obtain ⟨P,q,hp,hs,hi,hq,ht,hz⟩ := hk.free hn
  have he : Continuous (wave (ray k m)) := by unfold wave osc1 readOut; fun_prop
  have hw (x) : ‖wave (ray k m) x‖ = 1 := by
    rw [wave,osc1]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have ha (x y) : wave (ray k m) (mixPt P x y) = wave (ray k m) x := by
    apply congrArg (osc1 1)
    unfold readOut
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : p ∈ P
    · simp [ray,hz p h]
    simp [mixPt,h]
  have hv := mixed_mean (diff_cont hc q (halfTurn m)) he hw ha
    (fun x => hb P hp hs q hi hq x (halfTurn m) (half_valid hm))
  have ht' : rho (halfTurn m) = (1/(2*|(m:ℝ)|))^4 := by
    simp [rho,half_abs,KingOrbitWindow.Ix]
  change ‖∫ x in B (K+1), (diff f q (halfTurn m) x:ℂ)*wave (ray k m) x‖ ≤ _ at hv
  rw [← wavecf,signed_cf hf hc (half_phase hm ht),norm_mul,Complex.norm_ofNat,ht'] at hv
  exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 16)) hv


def arg (k : Line K) (p : Pr K) (u : ℝ) (x : Angle K) :=
  Function.update x p (x p + u - readOut k x)
def face (f : Angle K → ℝ) (k : Line K) (p : Pr K) (u : ℝ) :=
  ∫ x, f (arg k p u x) ∂sample K
def unit := Icc (0:ℝ) 1
def cost (g : ℝ → ℝ) (r : ℝ) :=
  ∫ u in unit, ((g (u+r)-g u)/r)^2

lemma ct_read (k : Line K) : Continuous (readOut k) := by unfold readOut; fun_prop
lemma ct_arg (k : Line K) (p : Pr K) :
    Continuous (Function.uncurry (arg k p)) := by
  apply continuous_pi
  intro i
  simp only [Function.uncurry,arg]
  by_cases h : i = p
  · subst i
    rw [show (fun z : ℝ × Angle K => Function.update z.2 p
        (z.2 p + z.1 - readOut k z.2) p) = (fun z => z.2 p + z.1 - readOut k z.2) by
          ext z; rw [Function.update_self]]
    exact (((continuous_apply p).comp continuous_snd).add continuous_fst).sub
      ((ct_read k).comp continuous_snd)
  simp only [Function.update_of_ne h]
  exact (continuous_apply i).comp continuous_snd

lemma ct_face (hf : Continuous f) (k : Line K) (p : Pr K) : Continuous (face f k p) :=
  continuous_parametric_integral_of_continuous
    (f := fun u x => f (arg k p u x)) (hf.comp (ct_arg k p)) isCompact_Icc

lemma face_per (hf : per f) (k : Line K) (p : Pr K) :
    Function.Periodic (face f k p) 1 := by
  intro u
  unfold face
  apply integral_congr_ae
  filter_upwards with x
  have he : arg k p (u+1) x = τ p 1 (arg k p u x) := by
    simp only [arg,τ,Function.update_self,Function.update_idem]
    congr 1
    ring
  rw [he,hf]

lemma unit_shift {F : ℝ → ℂ} (h : Function.Periodic F 1) (u : ℝ) :
    (∫ v in unit, F v) = ∫ v in unit, F (v+u) := by
  simp only [unit,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm 1 u,
    h.intervalIntegral_add_eq u 0,zero_add]

lemma osc1_circle (m : ℤ) (x : ℝ) :
    osc1 m x = fourier (-m) (x : UnitAddCircle) := by
  rw [osc1,fourier_coe_apply]
  push_cast
  congr 1
  ring

lemma osc1_unit (m : ℤ) : Function.Periodic (osc1 m) 1 := by
  intro x
  rw [osc1_circle,osc1_circle,AddCircle.coe_add,AddCircle.coe_period,add_zero]

lemma osc1_norm (m : ℤ) (x : ℝ) : ‖osc1 m x‖ = 1 := by
  rw [osc1, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

def circleMap (g : ℝ → ℝ) (hg : Continuous g) (hp : Function.Periodic g 1) :
    C(UnitAddCircle,ℂ) :=
  ⟨(fun z => ((hp.lift z : ℝ):ℂ)),Complex.continuous_ofReal.comp
    ((QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_iff.mpr hg)⟩


lemma osc1_add (m : ℤ) (x y : ℝ) :
    osc1 m (x+y) = osc1 m x * osc1 m y := by
  simp only [osc1,mul_add,Complex.ofReal_add,Complex.exp_add]

lemma osc1_wave (k : Line K) (m : ℤ) (x : Angle K) :
    osc1 m (readOut k x) = wave (ray k m) x := by
  have he : readOut (ray k m) x = m * readOut k x := by
    simp only [readOut,ray,Int.cast_mul,Finset.mul_sum,mul_assoc]
  rw [wave,he,osc1,osc1,Int.cast_one,mul_one,mul_assoc]

lemma face_identity (hf : per f) (k : Line K) (p : Pr K) (m : ℤ) (x : Angle K) :
    (∫ u in unit, (f (arg k p u x):ℂ) * osc1 m u) =
    ∫ u in unit, (f (τ p u x):ℂ) * wave (ray k m) x * osc1 m u := by
  have hp : Function.Periodic (fun u => (f (arg k p u x):ℂ)*osc1 m u) 1 := by
    intro u
    have he : arg k p (u+1) x = τ p 1 (arg k p u x) := by
      simp only [arg,τ,Function.update_self,Function.update_idem]
      congr 1
      ring
    dsimp only
    rw [he,hf,osc1_unit m u]
  rw [unit_shift hp (readOut k x)]
  apply integral_congr_ae
  filter_upwards with u
  rw [osc1_add,osc1_wave]
  have e : arg k p (u+readOut k x) x = τ p u x := by
    simp [arg,τ,← add_assoc]
  rw [e]
  ring

lemma swap_box {f : ℝ → Angle K → ℂ} (hf : Continuous (Function.uncurry f)) :
    (∫ u in unit, ∫ x, f u x ∂sample K) =
      ∫ x, (∫ u in unit, f u x) ∂sample K := by
  apply integral_integral_swap
  unfold sample
  rw [Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

lemma phase_cancel {p : Pr K} (hk : k p = 1) (m : ℤ) (u : ℝ) :
    Dyadic.phase (ω p (ray k m)) u * osc1 m u = 1 := by
  rw [Dyadic.phase,ω,osc1,ray,hk,mul_one,← Complex.exp_add]
  push_cast
  rw [show 2*(Real.pi:ℂ)*m*u*Complex.I +
    Complex.I*(-2*(Real.pi:ℂ)*m*u) = 0 by ring,Complex.exp_zero]


lemma ct_tau (p : Pr K) : Continuous (fun z : ℝ × Angle K => τ p z.1 z.2) := by
  apply continuous_pi
  intro i
  by_cases h : i = p
  · subst i
    simp only [τ,Function.update_self]
    exact ((continuous_apply p).comp continuous_snd).add continuous_fst
  simp only [τ,Function.update_of_ne h]
  exact (continuous_apply i).comp continuous_snd

lemma unit_const (z : ℂ) : (∫ _ : ℝ in unit, z) = z := by
  simp [unit,integral_const,Measure.real]

lemma face_coeff (hf : per f) (hc : Continuous f) {p : Pr K} (hk : k p = 1)
    (m : ℤ) : (∫ u in unit, (face f k p u : ℂ) * osc1 m u) = cf f (ray k m) := by
  have ho : Continuous (osc1 m) := by unfold osc1; fun_prop
  have hw : Continuous (wave (ray k m)) := by unfold wave osc1 readOut; fun_prop
  have h1 : Continuous (Function.uncurry (fun u x => (f (arg k p u x):ℂ) * osc1 m u)) :=
    (Complex.continuous_ofReal.comp (hc.comp (ct_arg k p))).mul (ho.comp continuous_fst)
  have h2 : Continuous (Function.uncurry (fun u x =>
      (f (τ p u x):ℂ) * wave (ray k m) x * osc1 m u)) :=
    ((Complex.continuous_ofReal.comp (hc.comp (ct_tau p))).mul (hw.comp continuous_snd)).mul
      (ho.comp continuous_fst)
  simp only [face,← integral_complex_ofReal,← integral_mul_const (μ := sample K)]
  rw [swap_box h1]
  simp_rw [face_identity hf]
  rw [← swap_box h2,← unit_const (cf f (ray k m))]
  apply integral_congr_ae
  filter_upwards with u
  rw [integral_mul_const]
  change (∫ x in B (K+1), (f (τ p u x):ℂ)*wave (ray k m) x) * osc1 m u = _
  rw [← wavecf,four_shift hf,mul_right_comm,phase_cancel hk,one_mul]

lemma face_series (hf : per f) (hc : Continuous f) {p : Pr K} (hk : k p = 1)
    (hs : Summable (fun m => cf f (ray k m))) (u : ℝ) :
    HasSum (fun m => cf f (ray k m) * osc1 (-m) u) (face f k p u : ℂ) := by
  let g := circleMap (face f k p) (ct_face hc k p) (face_per hf k p)
  have eg (x : ℝ) : g (x : UnitAddCircle) = (face f k p x:ℂ) := rfl
  have he : fourierCoeff g = fun m => cf f (ray k m) := by
    funext m
    rw [fourierCoeff_eq_intervalIntegral _ m 0,← face_coeff hf hc hk m]
    rw [one_div,inv_one,one_smul,zero_add,intervalIntegral.integral_of_le zero_le_one,
      unit,integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards with x
    rw [eg,smul_eq_mul,osc1_circle,mul_comm]
  have hh := has_pointwise_sum_fourier_series_of_summable (f := g)
    (by rw [he]; exact hs) (u : UnitAddCircle)
  simpa only [he,smul_eq_mul,eg,osc1_circle,neg_neg] using hh


def loose (K : ℕ) (C : ℝ) := 169 * C * (log K)^6 / K
def sqInv (m : ℤ) := 1/(m:ℝ)^2
def sumInv := ∑' m : ℤ, sqInv m

lemma series_sq : HasSum sqInv sumInv :=
  ((Real.summable_one_div_int_pow (p := 2)).mpr (by decide)).hasSum

lemma sumInv_ge : 0 ≤ sumInv :=
  tsum_nonneg fun m => by unfold sqInv; positivity

def Decays (f : Angle K → ℝ) (k : Line K) (A : ℝ) :=
  ∀ m : ℤ, m ≠ 0 → ‖cf f (ray k m)‖ * |(m:ℝ)| ≤ A * sqInv m

lemma coeff_bound (hf : per f) (hc : Continuous f) (hn : 8 ≤ (top K).card)
    (hk : Close k) (hK : 0 < K) (hl : 1 ≤ log K)
    {C : ℝ} (hC : 0 < C) (h : UniformMixed K C f) :
    Decays f k (loose K C / K) := by
  intro m hm
  have h1 : 1 ≤ |(m:ℝ)| := by exact_mod_cast
    (show 1 ≤ |m| from Int.add_one_le_iff.mpr (abs_pos.mpr hm))
  have h2 := one_coeff hf hc h hn hk hm
  have h3 := span_control hl hK h1 hC
  have hx : 0 < |(m:ℝ)| := by linarith
  calc
    _ ≤ spanBound K C |(m:ℝ)| * |(m:ℝ)| := mul_le_mul_of_nonneg_right h2 hx.le
    _ ≤ _ := by
      have h4 := (le_div_iff₀' (by positivity : (0:ℝ)<K)).mpr h3
      apply (mul_le_mul_of_nonneg_right h4 hx.le).trans
      unfold loose sqInv
      rw [← sq_abs]
      exact le_of_eq (by field_simp)

variable {A : ℝ}
lemma Decays.term (h : Decays f k A) {m : ℤ} (hm : m ≠ 0) :
    ‖cf f (ray k m)‖ ≤ A * sqInv m := by
  have h1 : 1 ≤ |(m:ℝ)| := by exact_mod_cast
    (show 1 ≤ |m| from Int.add_one_le_iff.mpr (abs_pos.mpr hm))
  exact (le_mul_of_one_le_right (norm_nonneg _) h1).trans (h m hm)

lemma Decays.summable (h : Decays f k A) :
    Summable (fun m => cf f (ray k m)) := by
  apply Summable.of_norm_bounded_eventually (series_sq.summable.mul_left A)
  filter_upwards [show ∀ᶠ m : ℤ in cofinite, m ≠ 0 from
    (Set.finite_singleton (0:ℤ)).compl_mem_cofinite] with m hm
  exact h.term hm

lemma mean_cf (f : Angle K → ℝ) (k : Line K) :
    cf f (ray k 0) = ((∫ x, f x ∂sample K : ℝ):ℂ) := by
  rw [wavecf,← integral_complex_ofReal]
  simp only [ray,wave,osc1,readOut,zero_mul,Int.cast_zero,Finset.sum_const_zero,
    mul_zero,Complex.ofReal_zero,Complex.exp_zero,mul_one]
  rfl

lemma Decays.mean (h : Decays f k A) (hf : per f) (hc : Continuous f)
    {p : Pr K} (hk : k p = 1) (u : ℝ) :
    |face f k p u - ∫ x, f x ∂sample K| ≤ A * sumInv := by
  have s := (face_series hf hc hk h.summable u).sub (hasSum_ite_eq (0:ℤ) (cf f (ray k 0)))
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,← mean_cf f k]
  apply s.norm_le_of_bounded (series_sq.mul_left A)
  intro m
  by_cases hm : m = 0
  · subst m
    simp [osc1,sqInv]
  rw [if_neg hm,sub_zero,norm_mul,osc1_norm,mul_one]
  exact h.term hm


lemma osc1_move (m : ℤ) (u : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖osc1 (-m) (u+r) - osc1 (-m) u‖ ≤ |(m:ℝ)| * (2 * Real.pi * r) := by
  rw [osc1_add,← mul_sub_one,norm_mul,osc1_norm,one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,Int.cast_neg,abs_neg,abs_neg,
    abs_of_pos Real.pi_pos,abs_of_pos hr,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact le_of_eq (by ring)

lemma Decays.move (h : Decays f k A) (hf : per f) (hc : Continuous f)
    {p : Pr K} (hk : k p = 1) (u : ℝ) {r : ℝ} (hr : 0 < r) :
    |(face f k p (u+r)-face f k p u)/r| ≤ (2*Real.pi*sumInv)*A := by
  have g := face_series hf hc hk h.summable
  have s := (g (u+r)).sub (g u)
  rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,← Real.norm_eq_abs,← Complex.norm_real,
    Complex.ofReal_sub]
  refine (s.norm_le_of_bounded ((series_sq.mul_left A).mul_right (2*Real.pi*r)) ?_).trans
    (le_of_eq (by ring))
  intro m
  rw [← mul_sub,norm_mul]
  have he : ‖cf f (ray k m)‖ * |(m:ℝ)| ≤ A * sqInv m := by
    by_cases e : m = 0
    · simp [e,sqInv]
    exact h m e
  refine (mul_le_mul_of_nonneg_left (osc1_move m u hr) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (by positivity)

lemma unit_mass : volume.real unit = 1 := by simp [unit,Measure.real]

lemma Decays.cost (h : Decays f k A) (hf : per f) (hc : Continuous f)
    {p : Pr K} (hk : k p = 1) {r : ℝ} (hr : 0 < r) :
    ShortPhase.cost (face f k p) r ≤ ((2*Real.pi*sumInv)*A)^2 := by
  letI : IsFiniteMeasure (volume.restrict unit) := ⟨by simp [unit]⟩
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  have he : (volume.restrict unit).real univ = 1 := by simp [Measure.real,unit]
  refine (norm_integral_le_of_norm_le_const (C := ((2*Real.pi*sumInv)*A)^2) ?_).trans
    (by rw [he,mul_one])
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.move hf hc hk u hr) _


variable {E : Finset (Line K)} {p : Line K → Pr K}
def Valid (E : Finset (Line K)) (p : Line K → Pr K) :=
  ∀ k ∈ E, Close k ∧ k (p k) = 1

lemma Valid.mass (h : Valid E p) {F : Line K → ℝ} {Z : ℝ}
    (hF : ∀ k, 0 ≤ F k) (hz : F 0 = 0) (ht : HasSum F Z)
    {D : Line K → ℝ} (hd : ∀ k ∈ E, HasSum (fun m => F (ray k m)) (D k)) :
    ∑ k ∈ E, D k ≤ Z := by
  have hsum := hasSum_sum (f := fun k m => F (ray k m)) hd
  apply le_of_tendsto hsum
  refine Eventually.of_forall fun s => ?_
  let f := fun x : Line K × ℤ => ray x.1 x.2
  have hinj : Set.InjOn f (↑(E ×ˢ s.erase 0) : Set (Line K × ℤ)) := by
    rintro ⟨k,m⟩ hkm ⟨l,n⟩ hln e
    obtain ⟨hk,hmm⟩ := Finset.mem_product.mp hkm
    obtain ⟨hl,_⟩ := Finset.mem_product.mp hln
    obtain ⟨rfl,rfl⟩ := ray_unique (h k hk).1 (h l hl).1 (h k hk).2
      (Finset.mem_erase.mp hmm).1 e
    rfl
  have he : ∑ m ∈ s, ∑ k ∈ E, F (ray k m) = ∑ x ∈ (E ×ˢ s.erase 0).image f, F x := by
    rw [Finset.sum_image hinj,Finset.sum_product,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    exact (Finset.sum_subset (Finset.erase_subset _ _) (by
      intro m hm hn
      have h0 : m = 0 := by
        by_contra h'
        exact hn (Finset.mem_erase.mpr ⟨h',hm⟩)
      rw [h0,show ray k 0 = 0 by ext i; simp [ray],hz])).symm
  exact he.le.trans ((ht.summable.sum_le_tsum _ (fun i _ => hF i)).trans_eq ht.tsum_eq)


def gain (C : ℝ) := numC^2 * (2 * Real.pi * sumInv)^2 * (169*C)^2

lemma Valid.cap (h : Valid E p) (hf : per f) (hc : Continuous f)
    (hl : 1 ≤ log K) (hK : 0 < K) (hup : ((top K).card:ℝ) ≤ numC*K/log K)
    {C : ℝ} (hc' : ∀ k ∈ E, Decays f k (loose K C)) {r : ℝ} (hr : 0 < r) :
    (∑ k ∈ E, cost (face f k (p k)) r) ≤ gain C * (log K)^13 := by
  have he := count_real hl hup E (fun k hk => (h k hk).1)
  calc
    _ ≤ ∑ _ ∈ E, ((2*Real.pi*sumInv)*loose K C)^2 := by
      exact Finset.sum_le_sum fun k hk => (hc' k hk).cost hf hc (h k hk).2 hr
    _ = (E.card:ℝ)*((2*Real.pi*sumInv)*loose K C)^2 := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ numC^2*(K:ℝ)^2*log K*((2*Real.pi*sumInv)*loose K C)^2 :=
      mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = _ := by unfold gain loose; field_simp


def single (g : ℝ → ℝ) (m : ℤ) := ∫ u in unit, (g u:ℂ)*osc1 m u
def incr (r : ℝ) (g : ℝ → ℝ) (u : ℝ) := (g (u+r) - g u) / r

lemma single_sum {g : ℝ → ℝ} (hg : Continuous g) :
    HasSum (fun m : ℤ => ‖single g m‖^2) (∫ u in unit, (g u)^2) := by
  have h0 : (0:ℝ) < 1 := one_pos
  let G := fun u => (g u:ℂ)
  have hm : MemLp g 2 (volume.restrict (Ioc 0 1)) := by
    rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable]
    exact ((hg.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have ht := hasSum_sq_fourierCoeffOn (f := G) h0 hm.ofReal
  have he (m : ℤ) : fourierCoeffOn h0 G m = single g m := by
    rw [fourierCoeffOn_eq_integral,sub_zero,one_div,inv_one,one_smul,
      intervalIntegral.integral_of_le h0.le,single,unit,integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    rw [osc1_circle,smul_eq_mul,mul_comm]
  simp only [he,sub_zero,inv_one,one_smul,intervalIntegral.integral_of_le h0.le,
    G,Complex.norm_real, Real.norm_eq_abs,sq_abs] at ht
  rw [unit,integral_Icc_eq_integral_Ioc]
  exact ht

lemma incr_single {g : ℝ → ℝ} (hg : Continuous g) (h : Function.Periodic g 1)
    (m : ℤ) (r : ℝ) :
    single (incr r g) m = single g m * ((osc1 m (-r) - 1)/r) := by
  have ho : Continuous (osc1 m) := by unfold osc1; fun_prop
  have hu : Function.Periodic (fun u => (g (u+r):ℂ)*osc1 m u) 1 := by
    intro x
    dsimp only
    rw [add_right_comm,h (x+r),osc1_unit m x]
  have hi : IntegrableOn (fun u => (g (u+r):ℂ)*osc1 m u) unit :=
    ((Complex.continuous_ofReal.comp (hg.comp (continuous_id.add continuous_const))).mul
      ho).continuousOn.integrableOn_compact isCompact_Icc
  have hi' : IntegrableOn (fun u => (g u:ℂ)*osc1 m u) unit :=
    ((Complex.continuous_ofReal.comp hg).mul ho).continuousOn.integrableOn_compact isCompact_Icc
  simp only [single,incr,Complex.ofReal_div,Complex.ofReal_sub,div_mul_eq_mul_div,sub_mul,
    integral_div,integral_sub hi hi']
  rw [unit_shift hu (-r)]
  simp only [neg_add_cancel_right,osc1_add,← mul_assoc,integral_mul_const]
  ring

lemma incr_bound {g : ℝ → ℝ} (hg : Continuous g) (h : Function.Periodic g 1)
    (m : ℤ) {r : ℝ} (hr : 0 < r) :
    ‖single (incr r g) m‖^2 ≤ (2*Real.pi*(m:ℝ))^2 * ‖single g m‖^2 := by
  have h1 : ‖(osc1 m (-r) - 1)/(r:ℂ)‖ ≤ |2*Real.pi*(m:ℝ)| := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_iff₀ hr]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,neg_mul,neg_mul,neg_mul_neg,abs_mul,abs_of_pos hr]
  rw [incr_single hg h,norm_mul,mul_comm,mul_pow,← sq_abs (2*Real.pi*(m:ℝ))]
  gcongr


lemma square_parseval {g : Angle K → ℝ} (h : LP g) :
    HasSum (fun n => ‖cf g n‖^2) (∫ x, (g x)^2 ∂sample K) := by
  apply Complex.hasSum_ofReal.mp
  change HasSum _ (↑(∫ x in B (K+1), (g x)^2 : ℝ) : ℂ)
  simp_rw [pow_two (g _)]
  rw [← Dyadic.realprod]
  apply (Dyadic.parseval (lift_mem h) (lift_mem h)).congr_fun
  intro n
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

def mass (H : Pr K → Angle K → ℝ) (n : Line K) := ∑ i, ‖cf (H i) n‖^2

def Gradient (f : Angle K → ℝ) (H : Pr K → Angle K → ℝ) : Prop :=
  (∀ i, LP (H i)) ∧ ∀ i n, cf (H i) n = -((ω i (-n) : ℝ) : ℂ)*Complex.I*cf f n

lemma mass_sum {H : Pr K → Angle K → ℝ} (h : Gradient f H) :
    HasSum (mass H) (∫ x, ∑ i, (H i x)^2 ∂sample K) := by
  rw [integral_finsetSum _ (fun i _ => (show MemLp (H i) 2 (sample K) from h.1 i).integrable_sq)]
  exact hasSum_sum (f := fun i n => ‖cf (H i) n‖^2) fun i _ => square_parseval (h.1 i)

lemma slice_le {H : Pr K → Angle K → ℝ} (h : Gradient f H) {j : Pr K} (hk : k j = 1)
    (hf : per f) (hc : Continuous f) {r : ℝ} (hr : 0 < r) (m : ℤ) :
    ‖single (incr r (face f k j)) m‖^2 ≤ mass H (ray k m) := by
  have hu : single (face f k j) m = cf f (ray k m) := face_coeff hf hc hk m
  apply (incr_bound (ct_face hc k j) (face_per hf k j) m hr).trans
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ‖cf (H i) (ray k m)‖^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  rw [hu,h.2,norm_mul,norm_mul,Complex.norm_I,mul_one,norm_neg,
    Complex.norm_real,Real.norm_eq_abs,mul_pow |ω j (-ray k m)|,sq_abs]
  have he : ω j (-ray k m) = -(2*Real.pi*m) := by simp [ω,ray,hk]
  rw [he,neg_sq]

lemma Valid.energy (h : Valid E p) {H : Pr K → Angle K → ℝ} (hH : Gradient f H)
    (hf : per f) (hc : Continuous f) {r : ℝ} (hr : 0 < r) :
    (∑ k ∈ E, cost (face f k (p k)) r) ≤ ∫ x, ∑ i, (H i x)^2 ∂sample K := by
  let W := ShortPhase.mass H
  have h0 : W 0 = 0 := by simp [W,ShortPhase.mass,hH.2,ω]
  have hw : ∀ n, 0 ≤ W n := fun _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have ht := mass_sum hH
  have hsum (k) (hk : k ∈ E) : Summable (fun m => W (ray k m)) := by
    have hi : Function.Injective (ray k) := by
      intro a b he
      simpa [ray,(h k hk).2] using congrFun he (p k)
    exact ht.summable.comp_injective hi
  refine le_trans ?_ (h.mass hw h0 ht (fun k hk => (hsum k hk).hasSum))
  apply Finset.sum_le_sum
  intro k hk
  have hct : Continuous (incr r (face f k (p k))) := by
    have := ct_face hc k (p k)
    unfold incr
    fun_prop
  exact hasSum_le (slice_le hH (h k hk).2 hf hc hr) (single_sum hct) (hsum k hk).hasSum


def psi (s y : ℝ) := if s = 0 then y else 2*(Real.exp (s*y/2)-1)/s

lemma psi_ct (s : ℝ) : Continuous (psi s) := by
  unfold psi
  by_cases hs : s = 0 <;> simp only [hs,if_false,if_true] <;> fun_prop

lemma psi_inc {s x y : ℝ} (hs : 0 ≤ s) :
    psi s x - psi s y ≤ Real.exp (s*x/2)*(x-y) := by
  rcases hs.eq_or_lt with h|h
  · subst s
    simp [psi]
  simp only [psi,if_neg h.ne']
  rw [← sub_div,div_le_iff₀ h]
  have hu := Real.add_one_le_exp (s*y/2 - s*x/2)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hu
  linarith

lemma psi_bound {s x y M : ℝ} (hs : 0 ≤ s) (hx : x ≤ M) (hy : y ≤ M) :
    |psi s x - psi s y| ≤ Real.exp (s*M/2) * |x-y| := by
  have h (a b : ℝ) (ha : a ≤ M) :
      psi s a - psi s b ≤ Real.exp (s*M/2)*|a-b| := by
    refine (psi_inc hs).trans ((mul_le_mul_of_nonneg_left (le_abs_self _)
      (Real.exp_pos _).le).trans ?_)
    gcongr
  have hh := h y x hy
  rw [abs_sub_comm y x] at hh
  exact abs_le.mpr ⟨by linarith only [hh],h x y hx⟩

lemma cost_le {s r M : ℝ} (hs : 0 ≤ s) {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ x, g x ≤ M) :
    cost (fun u => psi s (g u)) r ≤ Real.exp (s*M) * cost g r := by
  have he : Real.exp (s*M/2)^2 = Real.exp (s*M) := by
    rw [sq,← Real.exp_add,add_halves]
  have cg : Continuous (fun x => psi s (g x)) := (psi_ct _).comp hg
  have hct (f : ℝ → ℝ) (hf : Continuous f) :
      IntegrableOn (fun u => ((f (u+r)-f u)/r)^2) unit :=
    (show Continuous (fun u => ((f (u+r)-f u)/r)^2) by fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc
  unfold cost
  rw [← integral_const_mul]
  refine integral_mono_ae (hct _ cg) ((hct _ hg).integrable.const_mul _) ?_
  filter_upwards with u
  rw [← he,← mul_pow]
  apply sq_le_sq.mpr
  rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_div,abs_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (psi_bound hs (h _) (h _)) (abs_nonneg _)

lemma loose_small (C : ℝ) : ∀ᶠ K : ℕ in atTop, loose K C * sumInv ≤ 1 := by
  have ht : Tendsto (fun K : ℕ => (log K)^6/K) atTop (𝓝 0) :=
    by simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 6 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : Tendsto (fun K => loose K C * sumInv) atTop (𝓝 0) :=
    by simpa [loose,mul_div_assoc] using (ht.const_mul (169*C)).mul_const sumInv
  exact hu.eventually (ge_mem_nhds one_pos)


variable {J : Finset ℕ} {X : Angle K → ℕ → ℝ} {U : ℕ → Angle K → Pr K → ℝ}

def totalX (J : Finset ℕ) (X : Angle K → ℕ → ℝ) (x : Angle K) := ∑ j ∈ J, X x j
def fieldX (J : Finset ℕ) (U : ℕ → Angle K → Pr K → ℝ) (p : Pr K) (x : Angle K) :=
  ∑ j ∈ J, U j x p

lemma total_gradient (h : ∀ j ∈ J, ∀ i, Weak i (fun x => X x j) (fun x => U j x i)) :
    Gradient (totalX J X) (fieldX J U) := by
  have hm (j) (hj : j ∈ J) (i) : LP (fun x => U j x i) := (h j hj i).2.2.1
  constructor
  · intro i
    exact memLp_finsetSum J fun j hj => hm j hj i
  intro i n
  unfold fieldX totalX
  rw [cf_sum (u := fun j x => U j x i) (fun j hj => hm j hj i),
    cf_sum (u := fun j x => X x j) (fun j hj => (h j hj i).2.1),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact weak_coeff (h j hj i) n

lemma total_decay {C : ℝ} (hC : 0 < C) (hJ : J.card ≤ K)
    (hc : ∀ j ∈ J, Continuous (fun x => X x j))
    (hp : ∀ j ∈ J, per (fun x => X x j))
    (hm : ∀ j ∈ J, UniformMixed K C (fun x => X x j))
    (hn : 8 ≤ (top K).card) (hk : Close k) (hK : 0 < K) (hl : 1 ≤ log K) :
    Decays (totalX J X) k (loose K C) := by
  intro m h0
  unfold totalX
  rw [cf_sum (u := fun j x => X x j) (fun j hj => lp_cont (hc j hj))]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (abs_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (s := J) (fun j hj =>
    coeff_bound (hp j hj) (hc j hj) hn hk hK hl hC (hm j hj) m h0)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have h1 : 0 ≤ loose K C / K * sqInv m := by unfold loose sqInv; positivity
  refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hJ :
    (J.card:ℝ) ≤ (K:ℝ)) h1).trans ?_
  exact le_of_eq (by field_simp)


def full (C : ℝ) := 4 * Real.exp 1 * (gain C + 1)
lemma full_pos (C : ℝ) : 0 < full C := by unfold full gain; positivity

lemma Valid.final_bound (hv : Valid E p) (hf : per f) (hc : Continuous f)
    {H : Pr K → Angle K → ℝ} (hH : Gradient f H)
    (hl : 1 ≤ log K) (hK : 0 < K) (hup : ((top K).card:ℝ) ≤ numC*K/log K)
    {C : ℝ} (hsum : loose K C * sumInv ≤ 1)
    (hdec : ∀ k ∈ E, Decays f k (loose K C))
    {s r : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / (log K)^2) (hr : 0 < r) :
    4*(∑ k ∈ E, cost (fun u => psi s (face f k (p k) u)) r) ≤
      full C * Real.exp (s * (∫ x, f x ∂sample K)) *
        min ((log K)^13) (∫ x, ∑ i, (H i x)^2 ∂sample K) := by
  let Y := ∑ k ∈ E, cost (face f k (p k)) r
  let V := ∫ x, ∑ i, (H i x)^2 ∂sample K
  let M := ∫ x, f x ∂sample K
  have hb (k) (hk : k ∈ E) (u : ℝ) : face f k (p k) u ≤ M + 1 := by
    have he := ((abs_le.mp ((hdec k hk).mean hf hc (hv k hk).2 u)).2).trans hsum
    exact (sub_le_iff_le_add'.mp he)
  have hm : (∑ k ∈ E, cost (fun u => psi s (face f k (p k) u)) r) ≤
      Real.exp (s*(M+1))*Y := by
    unfold Y
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => cost_le hs (ct_face hc k (p k)) (hb k hk)
  have hvc : 0 ≤ V := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ gain C := by unfold gain; positivity
  have hl0 : 0 < log K := by linarith
  have h1 : Y ≤ (gain C + 1) * min ((log K)^13) V := by
    rcases le_total ((log K)^13) V with h|h
    · rw [min_eq_left h]
      exact (hv.cap hf hc hl hK hup hdec hr).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [min_eq_right h]
    exact (hv.energy hH hf hc hr).trans (le_mul_of_one_le_left hvc (by linarith))
  have he : Real.exp (s*(M+1)) ≤ Real.exp (s*M) * Real.exp 1 := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hs1 : s ≤ 1 := hs'.trans (one_div_le_one_div_of_le one_pos (one_le_pow₀ hl) |>.trans
      (by norm_num))
    linarith
  refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  have hy : 0 ≤ Y := Finset.sum_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul he h1 hy (by positivity))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  unfold full M V
  ring

end
end ShortPhase
open ShortPhase

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Zj08 : (∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
let l := 2*Real.sqrt t

(∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
∀ G : ℂ → ℂ, G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) →
(∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) →
let θ : ℂ → ℂ := fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2
let v : ℝ → ℝ := fun u => (deriv θ (u:ℂ)).re
let a := l/(K:ℝ)

let R : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K+1),
    (n.factorization p.val:ℝ)*(if K < p.val^2 then 2*Real.pi*x p else 0)) * (n:ℂ)^(-1/2-Complex.I*z)
let Y : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  let u := θ z
  R z + Complex.exp (Complex.I*u)*F x z + Complex.exp (-Complex.I*u)*star (F x (star z))
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
let L := 2*v (t+l/2)+11/5
let J := Finset.Icc 1 (K-2)
let c : ℕ → ℝ := fun j => t+((j:ℝ)+1/2)*a
let h : ℝ → ℝ := fun y => Real.cosh y * g (max 0 (2*|y|-1))
let w : ℕ → ℂ → ℂ := fun j z => ((g ((z.re-c j)/a)*h (L*z.im):ℝ):ℂ)*e (L*z.re)
let W : (ℂ → ℂ) → ℕ → ℂ := fun f j =>
  ∑ᶠ z : ℂ, if t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/L then
    (analyticOrderNatAt f z : ℂ)*w j z else 0
let X : (Fin (K+1) → ℝ) → ℕ → ℝ := fun x j => ‖W (Y x) j‖^2
let Φ : (Fin (K+1) → ℝ) → ℝ := fun x => ∑ j ∈ J, X x j
let B := Set.Icc (0:(Fin (K+1) → ℝ)) 1
let D : ((Fin (K+1) → ℝ) → ℝ) → (Fin (K+1) → ℝ) → Fin (K+1) → ℝ := fun H x p =>
  deriv (fun u : ℝ => H (Function.update x p u)) (x p)
let U : ℕ → (Fin (K+1) → ℝ) → Fin (K+1) → ℝ := fun j => D (fun x => X x j)
let weak : Prop := ∀ j ∈ J,
  MeasureTheory.MemLp (fun x => X x j) 2 (MeasureTheory.volume.restrict B) ∧
  ∀ p : Fin (K+1),
    MeasureTheory.MemLp (fun x => U j x p) 2 (MeasureTheory.volume.restrict B) ∧
    ∀ H : (Fin (K+1) → ℝ) → ℝ, ContDiff ℝ 1 H →
      (∀ x : (Fin (K+1) → ℝ), ∀ q : Fin (K+1), H (Function.update x q (x q+1)) = H x) →
      (∫ x in B, X x j * D H x p) = -(∫ x in B, U j x p * H x)
let H : (Fin (K+1) → ℝ) → ℝ := fun x => ∑ p : Fin (K+1), (∑ j ∈ J, U j x p)^2
let top := Finset.univ.filter (fun p : Fin (K+1) => p.val.Prime ∧ K < 2*p.val)
let pair := fun (k : Fin (K+1) → ℤ) =>
  ∃ p ∈ top, ∃ q ∈ top, ∃ r ∈ top, ∃ u ∈ top,
    p.val < q.val ∧ r.val < u.val ∧ p ≠ r ∧ p ≠ u ∧ q ≠ r ∧ q ≠ u ∧
    p.val*q.val < r.val*u.val ∧
    ((r.val*u.val:ℕ):ℝ) ≤ ((p.val*q.val:ℕ):ℝ) + (Real.log K)^3 ∧
    ∀ i, k i = if i = p ∨ i = q then 1 else if i = r ∨ i = u then -1 else 0
let ψ := fun (s y : ℝ) => if s = 0 then y else 2*(Real.exp (s*y/2)-1)/s
let arg := fun (k : Fin (K+1) → ℤ) (p : Fin (K+1)) (u : ℝ)
    (x : Fin (K+1) → ℝ) => Function.update x p (x p + u - ∑ i, (k i:ℝ)*x i)
let μ := fun k p u => ∫ x in B, Φ (arg k p u x)
let cost := fun (f : ℝ → ℝ) (r : ℝ) =>
  ∫ u in Set.Icc (0:ℝ) 1, ((f (u+r)-f u)/r)^2
weak → ∀ s : ℝ, 0 ≤ s → s ≤ 1/Real.log K^2 →
∀ (E : Finset (Fin (K+1) → ℤ)) (p : (Fin (K+1) → ℤ) → Fin (K+1)),
  (∀ k ∈ E, pair k ∧ k (p k) = 1) →
  ∀ h₀ : ℝ, 0 < h₀ → h₀ ≤ 1/2 →
    4*(∑ k ∈ E, cost (fun u => ψ s (μ k (p k) u)) h₀) ≤
      C * Real.exp (s * (∫ x in B, Φ x)) *
        min ((Real.log K)^13) (∫ x in B, H x)) := by
  obtain ⟨C,hC,N,_,h6⟩ := Conjectures.TriangleLogSaving.Zj06
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.mp
    (((Mesh12.setup.and ZJ3.scale).and (many.and count_upper)).and (loose_small C))
  refine ⟨full C,full_pos C,max (max N n) 1000,by omega,?_⟩
  intro K t hK ht l hwin G hg₀ hg θ v a R e F Y g L J c h w W X Φ B D U weak H top
    pair ψ arg μ cost hweak s hs hs' E p hE h₀ hr _
  obtain ⟨⟨⟨hsetup,hlog,_⟩,h8,hup⟩,hsm⟩ := hn K (by omega)
  have hG : SM23.IsLogGamma G := ⟨hg₀,hg⟩
  obtain ⟨ha,hL,⟨V,hV,hi,hDom⟩,hcen⟩ := hsetup t ht hwin G hG
  have hy := Mesh12.regular K (by omega) G hG V hV hDom
  have hk : 0 < K := by omega
  have hlg : 1 ≤ Real.log K := by linarith
  have hJ : J.card ≤ K := by
    unfold J
    rw [Nat.card_Icc]
    omega
  have ct (j) (hj : j ∈ J) : Continuous (fun x => X x j) := by
    obtain ⟨hleft,hright⟩ := hcen j hj
    obtain ⟨hD,hw,heq⟩ := Mesh12.window ha hL hleft hright
    have he (x) : W (Y x) j =
        Mesh12.Jensen.trace (Mesh12.box t l) (Mesh12.w a (c j) L) (Mesh12.Y G K x) :=
      heq (Mesh12.Y G K x)
    simp only [X,he]
    exact (ZJ3.traceCont hD hi hy hw).norm.pow 2
  have hp (j : ℕ) (_ : j ∈ J) : Dyadic.per (fun x => X x j) := by
    intro x q
    have hF : F (Dyadic.τ q 1 x) = F x := by
      funext z
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun b : ℂ => b * (i:ℂ)^(-1/2-Complex.I*z)) (Dyadic.primePhase K i x q)
    have he : Y (Dyadic.τ q 1 x) = Y x := by
      funext z
      dsimp only [Y]
      rw [hF]
    change ‖W (Y (Dyadic.τ q 1 x)) j‖^2 = ‖W (Y x) j‖^2
    rw [he]
  have hm (j) (hj : j ∈ J) : UniformMixed K C (fun x => X x j) := by
    intro P hP hcard q hinj hq x t₀ ht₀
    have e6 := (h6 K t (by omega) ht hwin G hg₀ hg P hP hcard q hinj hq x j hj t₀ ht₀).2
    rw [powers] at e6
    exact e6
  have hgr : Gradient Φ (fieldX J U) :=
    total_gradient (X := X) (J := J) (U := U)
      (fun j hj i => ⟨hp j hj,(hweak j hj).1,(hweak j hj).2 i⟩)
  have hv : Valid E p := hE
  have htotal : Continuous Φ := by
    unfold Φ
    apply continuous_finsetSum
    exact ct
  have hpΦ : Dyadic.per Φ := by
    intro x i
    exact Finset.sum_congr rfl fun j hj => hp j hj x i
  have hdec (k) (hk' : k ∈ E) : Decays Φ k (loose K C) :=
    total_decay (X := X) (J := J) hC hJ ct hp hm h8 (hv k hk').1 hk hlg
  have hfinal := hv.final_bound (f := Φ) (H := fieldX J U) (C := C) hpΦ
    htotal hgr hlg hk hup hsm hdec hs hs' hr
  exact hfinal
