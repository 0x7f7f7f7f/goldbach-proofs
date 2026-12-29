import Mathlib
import Conjectures.TriangleLogSaving.Hc02.Shared
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.ExponentialSums.LinearAndWeyl

noncomputable section
open scoped Classical
open Finset Filter TwoSieve
namespace CellMod
namespace DensityExpansion

variable {n g H x lo hi : ℕ} {U : ℝ} {s t : Finset ℕ}

theorem product_formula (hx : 0 < x) :
    rho x = ∏ p ∈ x.primeFactors, (1 + 1 / ((p-1:ℕ):ℝ)) := by
  have hφ := Nat.totient_pos.mpr hx
  have hd : 0 < ∏ p ∈ x.primeFactors, (p-1) :=
    prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  calc
    rho x = (↑(∏ p ∈ x.primeFactors, p) : ℝ) / (↑(∏ p ∈ x.primeFactors, (p-1)) : ℝ) := by
      rw [rho,div_eq_div_iff (by positivity) (by positivity),mul_comm _ (x.totient:ℝ)]
      exact_mod_cast (Nat.totient_mul_prod_primeFactors x).symm
    _ = _ := by
      rw [Nat.cast_prod,Nat.cast_prod,← prod_div_distrib]
      refine prod_congr rfl fun p hp => ?_
      have h₁ : 1 < p := (Nat.prime_of_mem_primeFactors hp).one_lt
      have h₂ : (1:ℝ) < p := by exact_mod_cast h₁
      rw [Nat.cast_sub h₁.le,Nat.cast_one]
      field_simp
      ring

theorem reciprocal (ht : primes t) :
    (∏ p ∈ t, 1 / ((p-1:ℕ):ℝ)) = 1 / ((pr t).totient:ℝ) := by
  have eq : (pr t).totient = ∏ p ∈ t, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,ht.det]
    change pr t / pr t * _ = _
    rw [Nat.div_self ht.pos,one_mul]
  rw [prod_div_distrib,eq,Nat.cast_prod,prod_const_one]

def family (s : Finset ℕ) (n : ℕ) :=
  (((Icc 1 n).filter (fun p => p.Prime ∧ p ∉ s)).powerset).filter (fun t => pr t ≤ n)

theorem family_spec (ht : t ∈ family s n) : primes t ∧ pr t ≤ n := by
  obtain ⟨h,h'⟩ := mem_filter.mp ht
  exact ⟨fun _ hp => (mem_filter.mp (mem_powerset.mp h hp)).2.1,h'⟩

theorem divides (hx : 0 < x) (hxn : x ≤ n) (s : Finset ℕ) :
    (family s n).filter (fun t => pr t ∣ x) = (x.primeFactors \ s).powerset := by
  ext t
  rw [mem_filter,mem_powerset]
  constructor
  · rintro ⟨ht,hd⟩ p hp
    have h := (family_spec ht).1
    have hnot := (mem_filter.mp (mem_powerset.mp (mem_filter.mp ht).1 hp)).2.2
    exact mem_sdiff.mpr ⟨(h p hp).mem_primeFactors ((h.all x).mp hd p hp) hx.ne',hnot⟩
  · intro ht
    have h : primes t := fun _ hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp (ht hp)).1
    have hd := (h.all x).mpr fun _ hp => Nat.dvd_of_mem_primeFactors (mem_sdiff.mp (ht hp)).1
    refine ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,(Nat.le_of_dvd hx hd).trans hxn⟩,hd⟩
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (ht hp)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(h p hp).pos,(Nat.le_of_mem_primeFactors h₁).trans hxn⟩,
      h p hp,h₂⟩

theorem expand (hs : primes s) (hx : 0 < x) (hxn : x ≤ n) :
    rho (pr s*x) = rho (pr s) *
      ∑ t ∈ (family s n).filter (fun t => pr t ∣ x), 1/((pr t).totient:ℝ) := by
  have hd : Disjoint s (x.primeFactors \ s) :=
    disjoint_left.mpr fun _ hp ht => (mem_sdiff.mp ht).2 hp
  rw [product_formula (Nat.mul_pos hs.pos hx),product_formula hs.pos,
    Nat.primeFactors_mul hs.pos.ne' hx.ne',hs.det,
    ← union_sdiff_self_eq_union (s := s) (t := x.primeFactors),prod_union hd,
    divides hx hxn s]
  congr 1
  rw [prod_one_add]
  exact sum_congr rfl fun t ht => reciprocal fun _ hp =>
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_powerset.mp ht hp)).1

theorem harmonic (h : Size n U) (s : Finset ℕ) :
    (∑ t ∈ family s n, 1/((pr t).totient:ℝ)) ≤ U^2 := by
  have inj : Set.InjOn pr (↑(family s n) : Set (Finset ℕ)) := by
    intro t ht u hu e
    exact (family_spec ht).1.det.symm.trans
      ((congrArg Nat.primeFactors e).trans (family_spec hu).1.det)
  have sub : (family s n).image pr ⊆ Icc 1 n := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨(family_spec ht).1.pos,(family_spec ht).2⟩
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (le_trans (by decide : 1 ≤ 4) h.hn)
  calc
    _ ≤ ∑ t ∈ family s n, wt 1 (pr t) := by
      refine sum_le_sum fun t ht => ?_
      have hd := (family_spec ht).1.pos
      rw [wt,pow_one]
      have hh := div_le_div_of_nonneg_right (rho_le_tau _ hd) (Nat.cast_nonneg (α := ℝ) (pr t))
      exact le_trans (le_of_eq (by rw [rho]; field_simp)) hh
    _ = ∑ d ∈ (family s n).image pr, wt 1 d := (sum_image inj).symm
    _ ≤ ∑ d ∈ Icc 1 n, wt 1 d :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => wt_nn ..)
    _ ≤ (1+Real.log n)^2 := wt_bound 1 n
    _ ≤ U^2 := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hn)) h.log 2

theorem dilate (hc : Cancels n U) (hg : 0 < g) (hg' : g ≤ n)
    (hH : 0 < H) (hH' : H ≤ n^12) (hhi : hi ≤ n)
    (hl : ∀ A ∈ Icc lo hi, 1 < g*A) {d : ℕ} (hd : 0 < d) (hd' : d ≤ n) :
    |∑ A ∈ ((Icc lo hi).filter (fun A => A.Coprime H)).filter (fun A => d ∣ A),
      coeff n (g*A)/(A:ℝ)| ≤ (g:ℝ)/U^600 := by
  by_cases cp : d.Coprime H
  case neg =>
    rw [sum_eq_zero,abs_zero]
    · positivity
    intro A hA
    obtain ⟨ha,hda⟩ := mem_filter.mp hA
    exact (cp ((mem_filter.mp ha).2.of_dvd_left hda)).elim
  let l := (lo+d-1)/d
  let r := hi/d
  have bounds (x : ℕ) : x ∈ Icc l r ↔ d*x ∈ Icc lo hi := by
    rw [mem_Icc,mem_Icc]
    unfold l r
    rw [Nat.div_le_iff_le_mul hd,Nat.le_div_iff_mul_le hd,mul_comm x]
    omega
  have eq :
      (∑ A ∈ ((Icc lo hi).filter (fun A => A.Coprime H)).filter (fun A => d ∣ A),
        coeff n (g*A)/(A:ℝ)) =
      (∑ x ∈ (Icc l r).filter (fun x => x.Coprime H), coeff n (g*d*x)/(x:ℝ))/(d:ℝ) := by
    rw [sum_div]
    symm
    refine sum_bij (fun x _ => d*x) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hi,hc⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(bounds x).mp hi,
        Nat.coprime_mul_iff_left.mpr ⟨cp,hc⟩⟩,dvd_mul_right d x⟩
    · intro x _ y _ e
      exact Nat.eq_of_mul_eq_mul_left hd e
    · intro A ha
      obtain ⟨ha,x,rfl⟩ := mem_filter.mp ha
      obtain ⟨hx,hc⟩ := mem_filter.mp ha
      exact ⟨x,mem_filter.mpr ⟨(bounds x).mpr hx,(Nat.coprime_mul_iff_left.mp hc).2⟩,rfl⟩
    · intro x _
      rw [mul_assoc,Nat.cast_mul,div_div,mul_comm (x:ℝ)]
  have est := hc (Nat.mul_pos hg hd) (by rw [sq]; exact Nat.mul_le_mul hg' hd')
    hH hH' l r ((Nat.div_le_self ..).trans hhi) (fun x hx => by
      rw [mul_assoc]
      exact hl (d*x) ((bounds x).mp hx))
  rw [eq,abs_div,abs_of_pos (show (0:ℝ) < d from Nat.cast_pos.mpr hd)]
  refine (div_le_div_of_nonneg_right est (Nat.cast_nonneg d)).trans ?_
  rw [Nat.cast_mul,mul_div_right_comm, mul_div_cancel_right₀ _ (by positivity : (d:ℝ) ≠ 0)]

theorem reorganize (hs : primes s) (hhi : hi ≤ n)
    (hl : ∀ A ∈ Icc lo hi, 1 < g*A) (H : ℕ) :
    (∑ A ∈ (Icc lo hi).filter (fun A => A.Coprime H),
      coeff n (g*A) * rho (pr s*A) / (A:ℝ)) =
    rho (pr s) * ∑ t ∈ family s n,
      (1 / ((pr t).totient:ℝ)) * ∑ A ∈ ((Icc lo hi).filter (fun A => A.Coprime H)).filter
        (fun A => pr t ∣ A), coeff n (g*A) / (A:ℝ) := by
  simp only [sum_filter (fun A => _ ∣ A), mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := family s n)]
  refine sum_congr rfl fun A hA => ?_
  have hi := (mem_filter.mp hA).1
  have hpos : 0 < A := by
    by_contra! h
    have he := hl A hi
    simp [show A = 0 by omega] at he
  rw [expand hs hpos ((mem_Icc.mp hi).2.trans hhi),sum_filter]
  simp only [mul_sum,sum_div]
  exact sum_congr rfl fun t _ => by split <;> ring

end DensityExpansion

theorem weighted {n g H : ℕ} {U : ℝ} {s : Finset ℕ}
    (h : Size n U) (hc : Cancels n U) (hs : primes s) (hsize : (2:ℝ)^s.card ≤ U)
    (hg : 0 < g) (hg' : g ≤ n) (hH : 0 < H) (hH' : H ≤ n^12)
    (lo hi : ℕ) (hhi : hi ≤ n) (hl : ∀ A ∈ Icc lo hi, 1 < g*A) :
    |∑ A ∈ (Icc lo hi).filter (fun A => A.Coprime H),
      coeff n (g*A) * rho (pr s*A) / (A:ℝ)| ≤ (g:ℝ)/U^590 := by
  have h1 : 1 ≤ U := by linarith only [h.big]
  have hu : 0 < U := zero_lt_one.trans_le h1
  have hr := rho_pos hs.pos
  have hρ := (rho_le_tau _ hs.pos).trans ((tau_pr hs).trans hsize)
  rw [DensityExpansion.reorganize hs hhi hl H,abs_mul,abs_of_pos hr]
  refine (mul_le_mul hρ (abs_sum_le_sum_abs ..) (abs_nonneg _) hu.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun t =>
    (1 / ((pr t).totient:ℝ)) * ((g:ℝ)/U^600)) ?_) hu.le).trans ?_
  · intro t ht
    have hd := DensityExpansion.family_spec ht
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / ((pr t).totient:ℝ))]
    exact mul_le_mul_of_nonneg_left (DensityExpansion.dilate hc hg hg' hH hH' hhi hl hd.1.pos hd.2)
      (by positivity)
  · rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (DensityExpansion.harmonic h s) (by positivity)) hu.le).trans ?_
    calc
      _ = (g:ℝ) / U^597 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ h1 (by decide))
namespace WindowSize

variable {n : ℕ} {U L : ℝ} {s : Finset ℕ}

theorem hundred (n : ℕ) :
    ((n:ℝ)^((1:ℝ)/120000))^100 = (n:ℝ)^((1:ℝ)/1200) := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

-- Adapt the prime count estimate of gfhdhytghd in Ts03 under Apache-2.0.
-- The stronger scale here allows one further prime to enter the sieve.
theorem count_small :
    ∀ᶠ L : ℝ in atTop, ∀ s : Finset ℕ, primes s → (∀ p ∈ s, (p:ℝ) ≤ L) →
      (2:ℝ)^s.card ≤ Real.exp (L / 480000) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (480000*(Real.log 4+1)*Real.log 2)),
    eventually_ge_atTop (1:ℝ)] with L h h' hl
  intro s hs hp
  have e : s ⊆ Nat.primesLE ⌊L⌋₊ :=
    fun p hq => Nat.mem_primesLE.mpr ⟨Nat.le_floor (hp p hq),hs p hq⟩
  have g := card_le_card e
  rw [Nat.primesLE_card_eq_primeCounting] at g
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_exp]
  have hlog : 0 < Real.log L := lt_of_lt_of_le (by positivity) h'
  refine (mul_le_mul_of_nonneg_right ((show (s.card:ℝ) ≤ _ by exact_mod_cast g).trans h)
    h2.le).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hlog]
  nlinarith only [mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ L)]

theorem product_small (hn : 4 ≤ n) (hl : 2 ≤ L) (he : L = 1+Real.log n)
    (hs : primes s) (hp : ∀ p ∈ s, (p:ℝ) ≤ L) : pr s ≤ n^4 := by
  have hsub : s ⊆ Nat.primesLE ⌊L⌋₊ :=
    fun p hq => Nat.mem_primesLE.mpr ⟨Nat.le_floor (hp p hq),hs p hq⟩
  have hdiv : pr s ∣ primorial ⌊L⌋₊ := by rw [primorial_eq_prod_primesLE]; exact pr_dvd hsub
  refine (Nat.le_of_dvd (primorial_pos _) hdiv).trans ((primorial_le_four_pow _).trans ?_)
  have h0 : 0 < n := by omega
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  have hfloor := Nat.floor_le (show 0 ≤ L by linarith only [hl])
  have hz : (4:ℝ)^⌊L⌋₊ ≤ (n:ℝ)^4 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    linarith only [he,hl,hfloor,mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) ⌊L⌋₊)]
  exact_mod_cast hz

theorem lower (h : Size n U) (hL : 2 ≤ L) (hLU : L ≤ U) (t : ℕ) (ht : t^3 ≤ n) :
    t*n.sqrt ≤ ⌊(n:ℝ)/L^12⌋₊ := by
  have h1 : 1 ≤ U := by linarith only [h.big]
  have ha : (t:ℝ) ≤ U^40000 := by
    refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by positivity) ?_
    rw [← pow_mul,show (40000:ℕ)*3=120000 by decide,← h.scale]
    exact_mod_cast ht
  have hb : (n.sqrt:ℝ) ≤ U^60000 := by
    refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity) ?_
    rw [← pow_mul,show (60000:ℕ)*2=120000 by decide,← h.scale,sq]
    exact_mod_cast Nat.sqrt_le n
  refine Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ?_)
  rw [Nat.cast_mul]
  calc
    _ ≤ U^40000*U^60000*U^12 := by gcongr
    _ ≤ U^120000 := by rw [← pow_add,← pow_add]; exact pow_le_pow_right₀ h1 (by decide)
    _ = _ := h.scale.symm

theorem middle (hn : 4 ≤ n) (hL : 2 ≤ L) :
    2*⌊(n:ℝ)/L^12⌋₊+2 ≤ n := by
  have hpow : 4 ≤ L^12 := by
    refine (show 4 ≤ L^2 by nlinarith only [hL]).trans ?_
    exact pow_le_pow_right₀ (by linarith only [hL]) (by decide)
  have he := Nat.floor_le (show 0 ≤ (n:ℝ)/L^12 by positivity)
  have h₁ : (4:ℝ)*⌊(n:ℝ)/L^12⌋₊ ≤ n := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans
      ((le_div_iff₀ (by positivity)).mp he)
  have h₂ : 4*⌊(n:ℝ)/L^12⌋₊ ≤ n := by exact_mod_cast h₁
  omega

theorem windows (h : Size n U) (hL : 2 ≤ L) (he : L = 1+Real.log n)
    (hs : primes s) (hp : ∀ p ∈ s, (p:ℝ) ≤ L) (hc : 2*(2:ℝ)^s.card ≤ U) :
    WindowOK n ⌊(n:ℝ)/L^12⌋₊ s U ∧
    ∀ d : ℕ, d.Prime → L < d → (d:ℝ) ≤ L^2 → WindowOK n ⌊(n:ℝ)/L^12⌋₊ (insert d s) U := by
  have hLU : L ≤ U := he.trans_le h.log
  have hn : 1 ≤ n := le_trans (by decide) h.hn
  have hprod := product_small h.hn hL he hs hp
  have low := lower h hL hLU
  have mid := middle h.hn hL
  refine ⟨⟨hs,by linarith only [hc,show (0:ℝ) ≤ 2^s.card by positivity],
    hprod.trans (Nat.pow_le_pow_right hn (by decide)),low,mid⟩,?_⟩
  intro d hd hLd hdl
  have out : d ∉ s := fun hds => hLd.not_ge (hp d hds)
  have hU : 1 ≤ U := by linarith only [h.big]
  have hUn : U ≤ (n:ℝ) := (le_self_pow₀ hU (by decide : (120000:ℕ) ≠ 0)).trans_eq h.scale.symm
  have hdn : d ≤ n^2 := by
    exact_mod_cast hdl.trans (pow_le_pow_left₀ (by positivity) (hLU.trans hUn) 2)
  refine ⟨?_,?_,?_,low,mid⟩
  · intro p hmem
    rcases mem_insert.mp hmem with rfl|hm
    · exact hd
    · exact hs p hm
  · rw [card_insert_of_notMem out,pow_succ']
    exact hc
  · rw [pr,prod_insert out]
    exact (Nat.mul_le_mul hdn hprod).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right hn (by decide))

end WindowSize

theorem ready :
    ∀ᶠ n : ℕ in atTop,
      let L := 1 + Real.log n
      let U := (n:ℝ)^((1:ℝ)/120000)
      let m := ⌊(n:ℝ)/L^12⌋₊
      let s := (Icc 1 n).filter (fun r => Nat.Prime r ∧ (r:ℝ) ≤ L)
      Size n U ∧ WindowOK n m s U ∧
      ∀ d : ℕ, d.Prime → L < d → (d:ℝ) ≤ L^2 → WindowOK n m (insert d s) U := by
  obtain ⟨C,hC,hτ⟩ :=
    LixiangAnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow
      (show (0:ℝ) < 1/480000 by norm_num)
  have hl : Tendsto (fun n : ℕ => 1+Real.log n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/120000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/120000)).comp tendsto_natCast_atTop_atTop
  have hr' : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/240000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/240000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,hl.eventually (eventually_ge_atTop 2),
      hl.eventually WindowSize.count_small,hr.eventually (eventually_ge_atTop 100),
      hr'.eventually (eventually_ge_atTop C),hr'.eventually (eventually_ge_atTop 2),
      hl.eventually (smalllog 1 480000 (by norm_num) (by norm_num))] with n hn hL hc hu hdiv h2 hlog
  let U := (n:ℝ)^((1:ℝ)/120000)
  let V := (n:ℝ)^((1:ℝ)/240000)
  let L := 1+Real.log (n:ℝ)
  let s := (Icc 1 n).filter fun r => Nat.Prime r ∧ (r:ℝ) ≤ L
  have hp : primes s := fun _ h => (mem_filter.mp h).2.1
  have hcut : ∀ p ∈ s, (p:ℝ) ≤ L := fun p h => (mem_filter.mp h).2.2
  change 2 ≤ L at hL
  change 2 ≤ V at h2
  change C ≤ V at hdiv
  have hl0 : 0 < L := by linarith only [hL]
  have hn0 : 0 < (n:ℝ) := by positivity
  have hv0 : 0 < V := by unfold V; positivity
  have he : V*V=U := by unfold V U; rw [← Real.rpow_add hn0]; norm_num
  have hlogV : L / 480000 ≤ Real.log V := by
    unfold V
    rw [Real.log_rpow hn0]
    unfold L at hL ⊢
    linarith only [hL]
  change 480000 * Real.log L ≤ L ^ (1:ℝ) at hlog
  rw [Real.rpow_one] at hlog
  have hLV : L ≤ V := (Real.log_le_log_iff hl0 hv0).mp (by linarith only [hlog,hlogV])
  have hVU : V ≤ U := (le_mul_of_one_le_right hv0.le (show 1 ≤ V by linarith only [h2])).trans_eq he
  have hcnt : 2 * (2:ℝ)^s.card ≤ U := by
    have hz : (2:ℝ)^s.card ≤ V :=
      (hc s hp hcut).trans ((Real.exp_le_exp.mpr hlogV).trans_eq (Real.exp_log hv0))
    exact (mul_le_mul h2 hz (by positivity) hv0.le).trans_eq he
  have hsize : Size n U := by
    refine ⟨hu,?_,hn,hLV.trans hVU,?_⟩
    · unfold U
      rw [← Real.rpow_mul_natCast hn0.le]
      norm_num
    · intro t ht
      by_cases ht0 : t=0
      · subst t
        simpa [τ] using hv0.le.trans hVU
      refine (hτ t (Nat.pos_of_ne_zero ht0)).trans ?_
      have hpow : (t:ℝ)^((1:ℝ)/480000) ≤ V := by
        refine (Real.rpow_le_rpow (by positivity) (show (t:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast ht)
          (by norm_num : (0:ℝ) ≤ 1/480000)).trans ?_
        rw [← Real.rpow_natCast_mul hn0.le]
        unfold V
        norm_num
      exact (mul_le_mul hdiv hpow (by positivity) hv0.le).trans_eq he
  exact ⟨hsize,WindowSize.windows hsize hL rfl hp hcut hcnt⟩
-- SPDX-License-Identifier: Apache-2.0
-- Residue counting adapted from gfhdhytghd, Conjectures.TriangleLogSaving.Ts03.
-- The progression is chosen by CRT before testing whether the interval is empty.
namespace LatticeCount
variable {n m a b g A B N e p q u v r : ℕ} {s t : Finset ℕ} {U : ℝ}

lemma exact_keep (n m a b : ℕ) (hs : primes s) :
    ((keep n m a b s).card:ℝ) =
      ∑ t ∈ s.powerset, sg t * ((part n m a b s (pr t)).card:ℝ) := by
  calc _ = ∑ v ∈ row n m a b s, if v.2.Coprime (pr s) then (1:ℝ) else 0 := by
           rw [← sum_filter]; simp [keep]
       _ = ∑ v ∈ row n m a b s, ∑ t ∈ s.powerset,
             if pr t ∣ v.2 then sg t else 0 := sum_congr rfl fun v _ => hs.mobius v.2
       _ = _ := by
         rw [sum_comm]
         refine sum_congr rfl fun t _ => ?_
         rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
         rfl

lemma allowed (z : Factors a b n g A B N) (hNA : N.Coprime A)
    (he : e ∣ pr s) (h : (p,q) ∈ part n m a b s e) : e.Coprime (N*A) := by
  obtain ⟨hm, hq⟩ := mem_filter.mp h
  obtain ⟨heq, _, _, _, hp, _⟩ := (row_mem z.apos z.bpos).mp hm
  have hc : e.Coprime A := by
    have hc' := hNA
    rw [← z.equation.mp heq, Nat.coprime_mul_left_add_left, Nat.coprime_mul_iff_left] at hc'
    exact hc'.2.of_dvd_left hq
  have hmod := (z.rem heq hq).of_dvd (dvd_mul_left e B)
  have hn : N.Coprime e := by
    rw [Nat.Coprime, ← hmod.gcd_eq]
    exact Nat.coprime_mul_iff_left.mpr ⟨hc.symm, hp.of_dvd_right he⟩
  exact Nat.coprime_mul_iff_right.mpr ⟨hn.symm, hc⟩

lemma residue (hAB : A.Coprime B) (hNB : N.Coprime B) (hc : e.Coprime (N*A)) :
    ∃ p, Nat.ModEq (B*e) (A*p) N ∧ p.Coprime (B*e) := by
  obtain ⟨hN, hA⟩ := Nat.coprime_mul_iff_right.mp hc
  have cap := Nat.coprime_mul_iff_right.mpr ⟨hAB, hA.symm⟩
  obtain ⟨x, h₁, h₂⟩ := Nat.chineseRemainder cap 0 N
  obtain ⟨p, rfl⟩ := Nat.modEq_zero_iff_dvd.mp h₁
  have hcp : (A*p).Coprime (B*e) := by
    rw [Nat.Coprime, h₂.gcd_eq]
    exact Nat.coprime_mul_iff_right.mpr ⟨hNB, hN.symm⟩
  exact ⟨p, h₂, (Nat.coprime_mul_iff_left.mp hcp).2⟩

lemma fiber_card (z : Factors a b n g A B N) (hd : A.Coprime e)
    (hr : Nat.ModEq (B*e) (A*p) N) :
    (part n m a b s e).card =
    ((TwoSieve.slice (lo n m a) (hi n m a b) (B*e) p s).filter (fun r => (a+b)*r ≠ n)).card := by
  have cp := (Nat.coprime_mul_iff_right.mpr ⟨z.cp,hd⟩).symm
  refine card_bij (fun v _ => v.1) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_filter.mp h
    obtain ⟨hxy,hx',l,u,hc,hne⟩ := (row_mem z.apos z.bpos).mp hx
    have he := Nat.ModEq.cancel_left_of_coprime cp ((z.rem hxy hy).trans hr.symm)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hx',u⟩,he⟩,hc⟩,l⟩,hne⟩
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' hxx
    change x = x' at hxx
    subst x'
    have h1 := ((row_mem z.apos z.bpos).mp (mem_filter.mp h).1).1
    have h2 := ((row_mem z.apos z.bpos).mp (mem_filter.mp h').1).1
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left z.bpos (Nat.add_left_cancel (h1.trans h2.symm)))
  · intro x hx
    simp only [TwoSieve.slice,clean,ap,mem_filter,mem_Icc] at hx
    obtain ⟨⟨⟨⟨⟨hx,hx'⟩,he⟩,hc⟩,l⟩,hne⟩ := hx
    have hle := (Nat.le_add_right ..).trans ((high z.apos hx).mp hx')
    obtain ⟨y,hxy,hy⟩ := z.recover hle ((he.mul_left A).trans hr)
    exact ⟨(x,y),mem_filter.mpr ⟨(row_mem z.apos z.bpos).mpr ⟨hxy,hx,l,hx',hc,hne⟩,hy⟩,rfl⟩

lemma remove_one (V : Finset ℕ) (hr : 0 < r) (n : ℕ) :
    |((V.filter (fun p => r*p ≠ n)).card:ℝ) - V.card| ≤ 1 := by
  have hcard : (V.filter (fun p => r*p = n)).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => Nat.eq_of_mul_eq_mul_left hr ?_
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have hsum : ((V.filter (fun p => r*p = n)).card:ℝ) +
      ((V.filter (fun p => r*p ≠ n)).card:ℝ) = V.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := V) (fun p => r*p = n)
  have hcast : ((V.filter (fun p => r*p = n)).card:ℝ) ≤ 1 := by exact_mod_cast hcard
  rw [← hsum, sub_add_cancel_right, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  exact hcast

lemma pad (u v r p : ℕ) (s : Finset ℕ) :
    TwoSieve.slice u v r p s = TwoSieve.slice u (max u v) r p s := by
  ext x
  by_cases hx : u < x
  · simp [TwoSieve.slice,clean,ap,hx,le_max_iff,not_le.mpr hx]
  · simp [TwoSieve.slice,hx]

lemma slice_est (hs : primes s) (hr : 0 < r) (hp : p.Coprime r) (huv : u ≤ v) :
    |rho (pr s * r) * ((TwoSieve.slice u v r p s).card:ℝ) -
        ((v:ℝ)-u) / r.totient| ≤ 2 * rho (pr s * r) * (2:ℝ)^s.card := by
  have hx : |rho (pr s * r) * ((clean v r p s).card:ℝ) - (v:ℝ) / r.totient| ≤
      rho (pr s * r) * (2:ℝ)^s.card := rough_ap hs v r p hr hp
  have hy : |rho (pr s * r) * ((clean u r p s).card:ℝ) - (u:ℝ) / r.totient| ≤
      rho (pr s * r) * (2:ℝ)^s.card := rough_ap hs u r p hr hp
  rw [slice_card _ _ _ _ _ huv, mul_sub, sub_div, sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add hx hy).trans_eq (by ring))

lemma count_est (hs : primes s) (z : Factors a b n g A B N) (hNB : N.Coprime B)
    (he : 0 < e) (hed : e ∣ pr s) (hc : e.Coprime (N*A)) :
    let u := lo n m a
    let v := max u (hi n m a b)
    |rho (pr s * B) * ((part n m a b s e).card:ℝ) -
        ((v:ℝ)-u) / (B*e).totient| ≤
      rho (pr s * B) + 2 * rho (pr s * B) * (2:ℝ)^s.card := by
  obtain ⟨p, hr, hp⟩ := residue z.cp hNB hc
  have ha := (Nat.coprime_mul_iff_right.mp hc).2.symm
  intro u v
  let V := TwoSieve.slice u v (B*e) p s
  have hrr : rho (pr s * (B*e)) = rho (pr s * B) := by
    rw [← mul_assoc,rho_stable (Nat.mul_pos hs.pos z.hw) (dvd_mul_of_dvd_left hed _)]
  have hab := slice_est hs (Nat.mul_pos z.hw he) hp (show u ≤ v from le_max_left _ _)
  rw [hrr] at hab
  rw [fiber_card z ha hr, pad]
  apply (abs_sub_le _ (rho (pr s * B) * (V.card:ℝ)) _).trans
  refine add_le_add ?_ hab
  rw [← mul_sub, abs_mul, abs_of_pos (rho_pos (Nat.mul_pos hs.pos z.hw))]
  exact mul_le_of_le_one_right (rho_pos (Nat.mul_pos hs.pos z.hw)).le
    (remove_one V (Nat.add_pos_left z.apos b) n)

lemma endpoint_nat (ha : 0 < a) (hb : 0 < b) (hm : 2*m+2 ≤ n)
    (hlo : a*n.sqrt ≤ m) (hhi : b*n.sqrt ≤ m) :
    let u := lo n m a
    let v := max u (hi n m a b)
    a*u ≤ m ∧ m ≤ a*u+a ∧ a*v+m ≤ n ∧ n ≤ a*v+a+m+b := by
  have heq : lo n m a = m / a := by
    apply max_eq_left
    rw [Nat.le_div_iff_mul_le ha, mul_comm]
    exact hlo
  have hu : a * lo n m a ≤ m := by
    rw [heq, mul_comm]; exact Nat.div_mul_le_self m a
  have hul : m ≤ a * lo n m a + a := by
    rw [heq, mul_comm]
    exact (Nat.lt_div_mul_add (a := m) (b := a) ha).le
  let d := max (m+1) (b*(n.sqrt+1))
  have hd1 : m+1 ≤ d := le_max_left _ _
  have hd2 : d ≤ m+b := by
    unfold d
    rw [mul_add, mul_one]
    omega
  intro u v
  have hv : a * hi n m a b ≤ n-d := by
    rw [mul_comm]; exact Nat.div_mul_le_self (n-d) a
  have hvl : n-d ≤ a * hi n m a b + a := by
    rw [mul_comm]
    exact (Nat.lt_div_mul_add (a := n-d) (b := a) ha).le
  have hvv : a * hi n m a b ≤ a*v := Nat.mul_le_mul_left _ (le_max_right _ _)
  refine ⟨hu, hul, ?_, by omega⟩
  rcases le_total u (hi n m a b) with h | h
  · rw [show v = hi n m a b from max_eq_right h]
    omega
  · rw [show v = u from max_eq_left h]
    change a * lo n m a + m ≤ n
    omega

lemma endpoint_est (z : Factors a b n g A B N) (he : 0 < e)
    (hm : 2*m+2 ≤ n) (hlo : a*n.sqrt ≤ m) (hhi : b*n.sqrt ≤ m) :
    let u := lo n m a
    let v := max u (hi n m a b)
    |((v:ℝ)-u)/(B*e).totient - ((n:ℝ)-2*m)/a/(B*e).totient| ≤ 2 * rho (B*e) := by
  intro u v
  obtain ⟨hu, hul, hv, hvl⟩ := endpoint_nat z.apos z.bpos hm hlo hhi
  have ha : (0:ℝ) < a := by exact_mod_cast z.apos
  have h₁ : (a:ℝ)*u ≤ m := by exact_mod_cast hu
  have h₂ : (m:ℝ) ≤ (a:ℝ)*u+a := by exact_mod_cast hul
  have h₃ : (a:ℝ)*v+m ≤ n := by exact_mod_cast hv
  have h₄ : (n:ℝ) ≤ (a:ℝ)*v+a+m+b := by exact_mod_cast hvl
  have h₅ : a ≤ a*(B*e) := Nat.le_mul_of_pos_right a (Nat.mul_pos z.hw he)
  have h₆ : b ≤ a*(B*e) := by
    have hga : g ≤ a := z.ea ▸ Nat.le_mul_of_pos_right _ z.hA
    rw [← z.eb]
    exact Nat.mul_le_mul hga (Nat.le_mul_of_pos_right _ he)
  have h₇ : (a:ℝ) ≤ a*((B*e:ℕ):ℝ) := by exact_mod_cast h₅
  have h₈ : (b:ℝ) ≤ a*((B*e:ℕ):ℝ) := by exact_mod_cast h₆
  have hδ : |((v:ℝ)-u) - ((n:ℝ)-2*m)/a| ≤ 2*((B*e:ℕ):ℝ) := by
    rw [← mul_le_mul_iff_right₀ ha, ← abs_of_pos ha, ← abs_mul, abs_of_pos ha,
      mul_sub, mul_div_cancel₀ _ ha.ne', abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h₇,h₈]
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (B*e).totient), rho, mul_div_assoc']
  exact div_le_div_of_nonneg_right hδ (Nat.cast_nonneg _)

lemma part_est (h : Size n U) (hw : WindowOK n m s U) (z : Factors a b n g A B N)
    (ha : a^3 ≤ n) (hb : b^3 ≤ n) (hNB : N.Coprime B)
    (ht : t ⊆ s) (hc : (pr t).Coprime (N*A)) :
    |rho (pr s * B) * ((part n m a b s (pr t)).card:ℝ) -
      ((n:ℝ)-2*m)/a/(B*pr t).totient| ≤ U^4 := by
  have hu := h.big
  have hu1 : 1 ≤ U := by linarith
  have ht' := hw.hs.mono ht
  have hed := pr_dvd ht
  have hB : B ≤ b := z.eb ▸ Nat.le_mul_of_pos_left _ z.hg
  have hb' : b ≤ n :=
    (le_self_pow₀ (show 1 ≤ b from z.bpos) (by decide : (3:ℕ) ≠ 0)).trans hb
  have hb2 : n ≤ n^2 := le_self_pow₀ ((show 1 ≤ 4 by decide).trans h.hn) (by decide)
  have htB := h.tau B ((hB.trans hb').trans hb2)
  have htS := (tau_pr hw.hs).trans hw.count
  have htT := (tau_mono hed hw.hs.pos).trans htS
  have hR : rho (pr s * B) ≤ U^2 := by
    rw [sq]
    exact (rho_le_tau _ (Nat.mul_pos hw.hs.pos z.hw)).trans
      ((tau_mul ..).trans (mul_le_mul htS htB (tau_nn _) (by linarith)))
  have hQ : rho (B * pr t) ≤ U^2 := by
    rw [sq]
    exact (rho_le_tau _ (Nat.mul_pos z.hw ht'.pos)).trans
      ((tau_mul ..).trans (mul_le_mul htB htT (tau_nn _) (by linarith)))
  have hx := count_est (m := m) hw.hs z hNB ht'.pos hed hc
  have hy := endpoint_est z ht'.pos hw.mid (hw.low a ha) (hw.low b hb)
  apply ((abs_sub_le _ _ _).trans (add_le_add hx hy)).trans
  have hR0 := rho_pos (Nat.mul_pos hw.hs.pos z.hw)
  calc _ ≤ U^2 + 2 * U^2 * U + 2 * U^2 := by have := hw.count; gcongr
       _ ≤ 5 * U^3 := by nlinarith only [mul_le_mul_of_nonneg_right hu1 (sq_nonneg U)]
       _ ≤ U * U^3 := by gcongr; linarith
       _ = U^4 := by ring

lemma term_est (h : Size n U) (hw : WindowOK n m s U) (z : Factors a b n g A B N)
    (ha : a^3 ≤ n) (hb : b^3 ≤ n) (hNA : N.Coprime A) (hNB : N.Coprime B)
    (ht : t ⊆ s) :
    |rho (pr s * B) * (sg t * ((part n m a b s (pr t)).card:ℝ)) -
      ((n:ℝ)-2*m) / a * (if (pr t).Coprime (N*A) then
        sg t / ((B*pr t).totient:ℝ) else 0)| ≤ U^4 := by
  by_cases hc : (pr t).Coprime (N*A)
  · rw [ite_eq_left hc, mul_left_comm, ← mul_div_assoc, mul_comm _ (sg t),
      mul_div_assoc, ← mul_sub, abs_mul, abs_sg, one_mul]
    exact part_est h hw z ha hb hNB ht hc
  · have hnil : part n m a b s (pr t) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      rintro ⟨p,q⟩ hv
      exact hc (allowed z hNA (pr_dvd ht) hv)
    simp only [hnil, card_empty, Nat.cast_zero, ite_eq_right hc, mul_zero, sub_zero, abs_zero]
    positivity

end LatticeCount

theorem lattice {n m a b g A B N : ℕ} {s : Finset ℕ} {U : ℝ} (h : Size n U)
    (hw : WindowOK n m s U) (z : Factors a b n g A B N)
    (ha : a^3 ≤ n) (hb : b^3 ≤ n) (hNA : N.Coprime A) (hNB : N.Coprime B) :
    |rho (pr s * B) * (keep n m a b s).card -
      ((n:ℝ)-2*m) / a * latticeFactor s A B N| ≤ U^20 := by
  have hu := h.big
  rw [LatticeCount.exact_keep _ _ _ _ hw.hs, latticeFactor,
    mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => U^4)
    (fun t ht => LatticeCount.term_est h hw z ha hb hNA hNB (mem_powerset.mp ht))).trans ?_)
  rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc _ ≤ U * U^4 := mul_le_mul_of_nonneg_right hw.count (by positivity)
       _ = U^5 := by ring
       _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

end CellMod
end
