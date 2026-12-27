import Conjectures.TriangleLogSaving.Pf06Wide.Part04

namespace GoldbachResearchWide.PF06
open Finset Filter
noncomputable section

theorem quotient_inj {D t : ℕ} {A : Finset ℕ} (h : ∀ q ∈ A, q % D = t) :
    Set.InjOn (fun q => q/D) A := by
  intro q hq r hr e
  change q/D = r/D at e
  have a := Nat.div_add_mod q D
  rw [e,h q hq,← h r hr,Nat.div_add_mod] at a
  exact a.symm

theorem quotient_short {D x q W : ℕ} (hp : 0 < D) (hl : x < q) (hu : q ≤ x+W) :
    q/D ∈ Ico (x/D) (x/D+(W/D+2)) := by
  refine mem_Ico.mpr ⟨Nat.div_le_div_right hl.le,(Nat.div_lt_iff_lt_mul hp).mpr ?_⟩
  rw [add_mul,add_mul]
  have := Nat.lt_div_mul_add (a := x) hp
  have := Nat.lt_div_mul_add (a := W) hp
  omega

theorem strip_one_class {X k D W t : ℕ} {E : ℝ} (hx : 2 ≤ X)
    (hD : 8 ∣ D) (h8 : 8 ≤ D) (hw : W ≤ X) (ok : Valid X k)
    {d : Word k → ℕ} {A : Finset ℕ} (hA : A ⊆ strip (row primeTable k) (primes X) d W)
    (ht : ∀ q ∈ A, q % D = t) (he : 0 ≤ E)
    (hb : Flat (shifted (offset D t)) (testPrimes k D) X E) :
    (A.card : ℝ) ≤ ((W/D+2 : ℕ) : ℝ) + (2 : ℝ)^k * E := by
  let T := testPrimes k D
  let B := A.image (fun q => q/D)
  have dp : 0 < D := by omega
  have e : B.card = A.card := card_image_of_injOn (quotient_inj ht)
  rw [← e]
  have h2 : (2 : ℝ)^T.card ≤ (2 : ℝ)^k :=
    pow_le_pow_right₀ (by norm_num) (test_size k D)
  refine le_trans (concentrated_count (shifted_binary _ _) hb he ?_)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 he))
  intro a ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
  obtain ⟨pq,lq,_⟩ := mem_filter.mp (hA hq)
  let u := d (row primeTable k q)
  refine ⟨u/D,?_,?_⟩
  · have b : u/D < X := by
      rw [Nat.div_lt_iff_lt_mul dp]
      have a : u < q := lq
      exact a.trans_le ((mem_Ioc.mp (mem_filter.mp pq).1).2.trans (by
        rw [mul_comm X D]; exact Nat.mul_le_mul_right _ (by omega)))
    have c : W/D < X := by
      rw [Nat.div_lt_iff_lt_mul dp]
      exact hw.trans_lt (by nlinarith)
    omega
  · intro x hx' same
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx'
    obtain ⟨pr,lr,ur⟩ := mem_filter.mp (hA hr)
    have v := label_row hx hD ok pr pq (ht r hr) (ht q hq) same
    rw [v] at lr ur
    exact quotient_short dp lr ur

theorem strip_flat {X k D W : ℕ} {E : ℝ} (hx : 2 ≤ X)
    (hD : 8 ∣ D) (h8 : 8 ≤ D) (hd : D ≤ X) (hw : W ≤ X) (ok : Valid X k)
    (d : Word k → ℕ) (he : 0 ≤ E)
    (hb : ∀ u, Flat (shifted u) (testPrimes k D) X E) :
    ((strip (row primeTable k) (primes X) d W).card : ℝ) ≤
      D.totient * (((W/D+2 : ℕ) : ℝ) + (2 : ℝ)^k * E) := by
  let A := strip (row primeTable k) (primes X) d W
  let T := (range D).filter fun t => D.Coprime t
  have maps : Set.MapsTo (fun a => a % D) A T := by
    intro a h
    obtain ⟨m,p⟩ := mem_filter.mp (mem_filter.mp h).1
    have ua := hd.trans_lt (mem_Ioc.mp m).1
    have cp := p.coprime_iff_not_dvd.mpr (fun dv => (not_le.mpr ua) (Nat.le_of_dvd (by omega) dv))
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt a (by omega)),?_⟩
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec,Nat.gcd_comm]
    exact cp
  have eq : A.card = ∑ t ∈ T, (A.filter fun q => q % D = t).card := card_eq_sum_card_fiberwise maps
  change (A.card : ℝ) ≤ (T.card : ℝ) * _
  rw [eq,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t _ => ?_
  exact strip_one_class hx hD h8 hw ok (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    he (hb (offset D t))

theorem matching_of_strip {X k : ℕ} (hl : 16 ≤ Real.log X)
    (hn : (X : ℝ) ≤ 8 * size X * Real.log X) (hp : 0 < size X)
    (hs : ∀ d, 2 * (strip (row primeTable k) (primes X) d (65*size X)).card ≤ size X) :
    quota X ≤ capacity X k := by
  let W := 65*size X
  have hw : 64 * size X ≤ W := by unfold W; omega
  obtain ⟨d,e⟩ := median_cover (row primeTable k)
    (P := primes X) (X := X) (filter_subset _ _) (show 0 < W by unfold W; omega)
  have b : size X ≤ 4*(X/W+2)*capacity X k := by
    have t : 2*(strip (row primeTable k) (primes X) d W).card ≤ size X := hs d
    change size X ≤ (strip (row primeTable k) (primes X) d W).card +
      2*(X/W+2)*capacity X k at e
    rw [show 4 = 2*2 by decide,mul_assoc 2 2, mul_assoc 2]
    omega
  have v : 4 * ((X/W : ℕ) : ℝ) ≤ Real.log X / 2 := by
    have t : (X/W : ℕ)*(64*size X) ≤ X :=
      (Nat.mul_le_mul_left _ hw).trans (Nat.div_mul_le_self X W)
    have g : ((X/W : ℕ) : ℝ) * (64 * (size X : ℝ)) ≤ X := by exact_mod_cast t
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (size X : ℝ))
    nlinarith
  have g : (size X : ℝ) ≤ (Real.log X) * capacity X k := calc
    _ ≤ (4 : ℝ) * (((X/W : ℕ) : ℝ)+2) * capacity X k := by exact_mod_cast b
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  apply Nat.floor_le_of_le
  exact (div_le_iff₀ (by linarith : 0 < Real.log X)).mpr (by rwa [mul_comm])

theorem full_of_flat {X k D : ℕ} {E : ℝ} (hx : 2 ≤ X)
    (hl : 16 ≤ Real.log X) (hn : (X : ℝ) ≤ 8 * size X * Real.log X) (hw : 65*size X ≤ X)
    (hD : 8 ∣ D) (h8 : 8 ≤ D) (hd : D ≤ size X) (ht : 140 * D.totient ≤ D)
    (ok : Valid X k) (he : 0 ≤ E) (herr : (D : ℝ)*2^k * E ≤ size X)
    (hb : ∀ u, Flat (shifted u) (testPrimes k D) X E) : quota X ≤ capacity X k := by
  refine matching_of_strip hl hn (by omega) fun d => ?_
  let J := 65*size X / D + 2
  have u : D * J ≤ 67*size X := by
    unfold J
    rw [mul_add]
    have := Nat.mul_div_le (65*size X) D
    omega
  have v : (D : ℝ)*J ≤ 67 * (size X : ℝ) := by exact_mod_cast u
  have f : (140 : ℝ) * D.totient ≤ (D : ℝ) := by exact_mod_cast ht
  let B := (J : ℝ) + (2 : ℝ)^k * E
  have p : 0 ≤ B := by unfold B; positivity
  have b : (D : ℝ) * B ≤ 68 * size X := by unfold B; linarith
  have a := strip_flat hx hD h8 (hd.trans (size_le X)) hw ok d he hb
  have z : 2 * ((strip (row primeTable k) (primes X) d (65*size X)).card : ℝ) ≤ size X := by
    change _ ≤ (D.totient : ℝ) * B at a
    linarith [mul_le_mul_of_nonneg_right f p,Nat.cast_nonneg (α := ℝ) (size X)]
  exact_mod_cast z

theorem eventually_full_of_flat :
    ∃ D : ℕ, 8 ∣ D ∧ 8 ≤ D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ k : ℕ, Valid X k → ∀ E : ℝ, 0 ≤ E → (2 : ℝ)^k * E * (Real.log X)^2 ≤ X →
      (∀ u, Flat (shifted u) (testPrimes k D) X E) → gap X k = quota X := by
  obtain ⟨a,ha,s⟩ := sparse_modulus 140
  let D := a*8
  have hD : 8 ∣ D := dvd_mul_left _ _
  have h8 : 8 ≤ D := by unfold D; omega
  have low : 140 * D.totient ≤ D := s D (by omega) (dvd_mul_right _ _)
  refine ⟨D,hD,h8,?_⟩
  have t : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_size,eventually_quota,t.eventually (eventually_ge_atTop 520),
    t.eventually (eventually_ge_atTop (8 * (D : ℝ)))] with X h q l e
  obtain ⟨hx,_,hn,hn'⟩ := h
  have w : 65*size X ≤ X := by
    have u := size_log_upper (show 0 < X by omega)
    have z : (65 : ℝ)*size X ≤ X := by nlinarith [Nat.cast_nonneg (α := ℝ) (size X)]
    exact_mod_cast z
  have hd : D ≤ size X := by exact_mod_cast (show (D : ℝ) ≤ size X by linarith)
  intro k ok E he err flat
  have lp : 0 < Real.log X := by linarith
  have b : (D : ℝ) * 2^k * E ≤ size X := by
    apply le_of_mul_le_mul_right _ (pow_pos lp 2)
    have u := mul_le_mul_of_nonneg_left (err.trans hn) (Nat.cast_nonneg (α := ℝ) D)
    linarith [mul_le_mul_of_nonneg_right e
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (size X)) lp.le)]
  rw [gap_eq q.2,min_eq_left]
  exact full_of_flat (by omega) (by linarith) hn w hD h8 hd low ok he b flat

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Filter Real
noncomputable section

def Expanded (X k : ℕ) : Prop :=
  k * log (log X) ≤ log X * log (log (log X))

def cost (F : ℝ) (k : ℕ) := (k : ℝ)*log 2 + 2*F + log 96

structure Schedule (L F : ℝ) (a b k : ℕ) (V : ℝ) : Prop where
  big : 1000 ≤ L
  high : 1000 ≤ F
  tiny : 16*F ≤ exp (F/8)
  plenty : exp (F/2) ≤ (a : ℝ)
  lower : 40 ≤ (a : ℝ)*F
  upper : (a : ℝ)*F ≤ L/20
  joint : ((a : ℝ)+b)*(F + log F + 5) ≤ L
  width : 0 < b
  steps : ∀ s : ℕ, (s-1)*b ≤ k →
    (s : ℝ) ≤ F ∧ (2 : ℝ)^s ≤ F ∧ (2 : ℝ)^s * V ≤ (a:ℝ)*F/40

abbrev Room (L F : ℝ) (a b k : ℕ) := Schedule L F a b k (cost F k)

theorem steps_control {L F : ℝ} {k b s : ℕ} (hl : 1000 ≤ L) (hf : 1000 ≤ F)
    (hj : 100 ≤ log F) (h2 : F^2 ≤ L/10000) (h3 : log F ≤ F/100)
    (small : 100000 * log F ≤ exp (log F/20))
    (hk : (k : ℝ) * F ≤ L * log F) (hb : 79/100*L ≤ (b : ℝ)*F)
    (hs : (s-1)*b ≤ k) :
    (s : ℝ) ≤ F ∧ (2 : ℝ)^s ≤ F ∧ (2 : ℝ)^s * cost F k ≤ L/1000 := by
  have pf : 0 < F := by linarith
  have u : (s : ℝ) * b ≤ k + (b : ℝ) := by
    have v := Nat.mul_le_mul_right b (show s ≤ s-1+1 by omega)
    rw [add_mul,one_mul] at v
    exact_mod_cast (show s*b ≤ k+b by omega)
  have r : (s : ℝ) ≤ 13/10 * log F := by
    have t : ((s : ℝ)-1) * (79/100*L) ≤ L*log F := by
      by_cases lo : 1 ≤ (s : ℝ)
      · have c : ((s : ℝ)-1) * (b*F) ≤ k*F := by
          nlinarith [mul_le_mul_of_nonneg_right u pf.le]
        exact (mul_le_mul_of_nonneg_left hb (by linarith)).trans (c.trans hk)
      · have : 0 ≤ L * log F := mul_nonneg (by linarith) (by linarith)
        exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) this
    apply le_of_mul_le_mul_right _ (by linarith : 0 < L)
    nlinarith [mul_le_mul_of_nonneg_left hj (by linarith : 0 ≤ L)]
  have e : (2 : ℝ)^s * exp (log F/20) ≤ F := by
    apply (Real.log_le_log_iff (by positivity) pf).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow]
    nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) s]
  have d : (2 : ℝ)^s ≤ F := le_trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith : 0 ≤ log F/20))) e
  have a : (2 : ℝ)^s * k ≤ L/100000 := by
    have t : (2 : ℝ)^s * (100000 * log F) ≤ F :=
      (mul_le_mul_of_nonneg_left small (by positivity)).trans e
    apply le_of_mul_le_mul_right _ pf
    linarith [mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (2 : ℝ)^s),
      mul_le_mul_of_nonneg_left t (by linarith : 0 ≤ L)]
  refine ⟨by linarith,d,?_⟩
  have c : (2 : ℝ)^s * (2*F + log 96) ≤ 3*F^2 := calc
    _ ≤ (2 : ℝ)^s * (3*F) :=
      mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<96)])
        (by positivity)
    _ ≤ F*(3*F) := mul_le_mul_of_nonneg_right d (by positivity)
    _ = _ := by ring
  unfold cost
  linarith [mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
    (by positivity : 0 ≤ (2 : ℝ)^s * k)]

theorem room_eventually : ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Expanded X k →
    ∃ a b, Room (log X) (log (log X)) a b k := by
  have t : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tf : Tendsto (fun X : ℕ => log (log X)) atTop atTop := Real.tendsto_log_atTop.comp t
  have tj : Tendsto (fun X : ℕ => log (log (log X))) atTop atTop :=
    Real.tendsto_log_atTop.comp tf
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/20)).bound
    (by norm_num : (0 : ℝ) < 1/100000)
  filter_upwards [t.eventually (eventually_ge_atTop 1000),tf.eventually (eventually_ge_atTop 1000),
    tj.eventually (eventually_ge_atTop 100),t.eventually log_small,tf.eventually log_small,
    tf.eventually small] with X hl hf hj u v w
  let L := log X
  let F := log L
  change 1000 ≤ L at hl
  change 1000 ≤ F at hf
  change 100 ≤ log F at hj
  change F ≤ sqrt L / 100 at u
  change log F ≤ sqrt F / 100 at v
  have lp : 0 < L := by linarith
  have fp : 0 < F := by linarith
  have e : F^2 ≤ L/10000 := by
    nlinarith [pow_le_pow_left₀ fp.le u 2, Real.sq_sqrt lp.le]
  have j : log F ≤ F/100 := by
    have t : sqrt F ≤ F := by nlinarith [Real.sq_sqrt fp.le]
    linarith
  have lim : 100000 * log F ≤ exp (log F/20) := by
    change ‖log F‖ ≤ 1/100000 * ‖F^(1/20 : ℝ)‖ at w
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ log F), Real.norm_of_nonneg
      (Real.rpow_nonneg fp.le _), Real.rpow_def_of_pos fp] at w
    rw [show log F / 20 = log F * (1/20) by ring]
    linarith
  let a := ⌊L/(20*F)⌋₊
  let b := ⌊(4*L)/(5*F)⌋₊
  have a1 : (a : ℝ)*(20*F) ≤ L := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have a2 : L < ((a : ℝ)+1)*(20*F) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have b1 : (b : ℝ)*(5*F) ≤ 4*L := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have b2 : 4*L < ((b : ℝ)+1)*(5*F) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have fsmall : 100*F ≤ L := by nlinarith
  have lo : L/25 ≤ (a : ℝ)*F := by linarith
  have bw : 79/100*L ≤ (b : ℝ)*F := by linarith
  have bp : 0 < b := by
    by_contra! h
    have hb : b = 0 := by omega
    rw [hb,Nat.cast_zero] at bw
    linarith
  intro k hk
  refine ⟨a,b,hl,hf,?_,?_,by linarith,by linarith,?_,bp,?_⟩
  · apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_mul (by norm_num) fp.ne',Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<16)]
  · have sqe : exp (F/2) = Real.sqrt L := by
      rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos lp]
      unfold F
      congr 1
      ring
    rw [sqe]
    apply le_of_mul_le_mul_right _ fp
    nlinarith [mul_le_mul_of_nonneg_left u (Real.sqrt_nonneg L),Real.sq_sqrt lp.le]
  · have u : F + log F + 5 ≤ 11/10 * F := by linarith
    linarith [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (a:ℝ)+b)]
  · intro s hs
    obtain ⟨g1,g2,g3⟩ := steps_control hl hf hj e j lim hk bw hs
    exact ⟨g1,g2,by linarith⟩

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Real Filter Finset
noncomputable section

def Tame (F : ℝ) (T : Finset ℕ) :=
  ∀ p ∈ T, p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ exp (F + log F + 5)

theorem Tame.subset {F : ℝ} {T U : Finset ℕ} (h : Tame F T) (sub : U ⊆ T) : Tame F U :=
  fun p hp => h p (sub hp)

theorem expanded_valid : ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Expanded X k →
    Valid X k ∧ ∀ D : ℕ, 8 ∣ D → Tame (log (log X)) (testPrimes k D) := by
  have t : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tf : Tendsto (fun X : ℕ => log (log X)) atTop atTop := Real.tendsto_log_atTop.comp t
  have tj : Tendsto (fun X : ℕ => log (log (log X))) atTop atTop :=
    Real.tendsto_log_atTop.comp tf
  filter_upwards [eventually_size,tf.eventually (eventually_ge_atTop 1000),
    tj.eventually (eventually_ge_atTop 100),t.eventually log_small,tf.eventually log_small]
    with X h hf hj u v
  let L := log X
  let F := log L
  let J := log F
  have hl : 2 ≤ L := h.2.1
  change 1000 ≤ F at hf
  change 100 ≤ J at hj
  change F ≤ Real.sqrt L / 100 at u
  change J ≤ Real.sqrt F / 100 at v
  have lp : 0 < L := by linarith
  have jp : 0 < J := by linarith
  have l : J ≤ F/100 := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ F)]
  have s : 11/10 * F ≤ L := by nlinarith [Real.sq_sqrt lp.le]
  let y := ⌈4 * L * J⌉₊
  have a : 4 * L * J ≤ y := Nat.le_ceil _
  have b : (y : ℝ) ≤ 5 * L * J := by
    have e : (y : ℝ) < 4 * L * J + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have yp : 7 ≤ y := by exact_mod_cast (show 7 ≤ (y : ℝ) by nlinarith)
  have yreal : 1 < (y : ℝ) := by exact_mod_cast (show 1 < y by omega)
  have c' : log y ≤ F + log F + 5 := by
    have e := Real.log_le_log (by linarith) b
    rw [Real.log_mul (by positivity) jp.ne',Real.log_mul (by norm_num) lp.ne'] at e
    change log y ≤ log 5 + F + log J at e
    linarith [Real.log_le_log jp (show J ≤ F by linarith),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]
  have c : log y ≤ 11/10 * F := by unfold J at l; linarith
  have upper : (y : ℝ) ≤ exp (F + log F + 5) :=
    (Real.log_le_iff_le_exp (by linarith)).mp c'
  have yx : y ≤ X := by
    have a' : (y : ℝ) ≤ X := upper.trans ((Real.exp_le_exp.mpr (by unfold J at l; linarith : F + log F + 5 ≤ L)).trans
      (Real.exp_log (by have := h.1; positivity : 0 < (X : ℝ))).le)
    exact_mod_cast a'
  intro k hk
  change (k : ℝ) * F ≤ L * J at hk
  have base := (Chebyshev.psi_ge_of_seven_le yp).trans (Chebyshev.psi_le_primeCounting_mul_log _)
  have t' : (k : ℝ)*log y ≤ (y.primeCounting : ℝ)*log y := calc
    _ ≤ (k : ℝ) * (11/10*F) := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg k)
    _ ≤ (y : ℝ)*log 2 := by nlinarith [Real.log_two_gt_d9]
    _ ≤ _ := base
  have v' : Valid y k :=
    valid_count (by exact_mod_cast le_of_mul_le_mul_right t' (Real.log_pos yreal))
  refine ⟨fun j hj => (v' j hj).trans yx,?_⟩
  intro D hD p hp
  obtain ⟨pp,hp,u'⟩ := test_info hD v' hp
  exact ⟨pp,hp,(Nat.cast_le.mpr u').trans upper⟩

theorem tame_product_exact {F : ℝ} {T : Finset ℕ} (h : Tame F T) :
    ((∏ p ∈ T, p : ℕ) : ℝ) ≤ exp (T.card * (F + log F + 5)) := by
  rw [Nat.cast_prod,Real.exp_nat_mul,← prod_const]
  exact prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) fun p hp => (h p hp).2.2

theorem log_ceiling {F : ℝ} (hf : 1000 ≤ F) : F + log F + 5 ≤ 11/10*F := by
  have t := Real.log_le_sub_one_of_pos (by linarith : 0 < F/20)
  rw [Real.log_div (by linarith) (by norm_num)] at t
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20)]

theorem tame_product {F : ℝ} {T : Finset ℕ} (h : Tame F T) (hf : 1000 ≤ F) :
    ((∏ p ∈ T, p : ℕ) : ℝ) ≤ exp (T.card * (11/10*F)) :=
  (tame_product_exact h).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (log_ceiling hf) (Nat.cast_nonneg _)))

theorem core_product {F : ℝ} {P : Finset ℕ} (h : ∀ p ∈ P, exp (F/2) ≤ (p : ℝ)) :
    exp (P.card * (F/2)) ≤ ((∏ p ∈ P, p : ℕ) : ℝ) := by
  rw [Nat.cast_prod,Real.exp_nat_mul,← prod_const]
  exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) h

theorem large_core {L F V : ℝ} {a b k : ℕ} {U : Finset ℕ} (h : Schedule L F a b k V)
    (hc : 2*a ≤ U.card) :
    ∃ P ⊆ U, P.card = a ∧ ∀ p ∈ P, exp (F/2) ≤ (p : ℝ) := by
  let B := U.filter fun p : ℕ => (p : ℝ) < exp (F/2)
  have sub : B ⊆ range a := fun _ hp =>
    mem_range.mpr (Nat.cast_lt.mp ((mem_filter.mp hp).2.trans_le h.plenty))
  have c := card_le_card sub
  rw [card_range] at c
  have t : a ≤ (U \ B).card := by
    have := card_sdiff_add_card_eq_card (show B ⊆ U from filter_subset _ _)
    omega
  obtain ⟨P,u,e⟩ := exists_subset_card_eq t
  refine ⟨P,u.trans sdiff_subset,e,?_⟩
  intro p hp
  obtain ⟨m,n⟩ := mem_sdiff.mp (u hp)
  exact le_of_not_gt fun lt => n (mem_filter.mpr ⟨m,lt⟩)

theorem cost_zero {L F V : ℝ} {a b k : ℕ} (h : Schedule L F a b k V) :
    V ≤ a * F / 40 := by
  simpa only [pow_zero,one_mul] using (h.steps 0 (by simp)).2.2

theorem tiny_mask {L F V : ℝ} {a b k : ℕ} {U : Finset ℕ} (h : Schedule L F a b k V)
    (hu : Tame F U) (hc : U.card ≤ 2*a) :
    ((∏ p ∈ U, p : ℕ) : ℝ) ≤ exp (L/2) := by
  refine (tame_product hu h.high).trans (Real.exp_le_exp.mpr ?_)
  have t : (U.card : ℝ) ≤ 2*(a : ℝ) := by exact_mod_cast hc
  nlinarith [h.upper,h.high,h.big]

end
end GoldbachResearchWide.PF06
