import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Theta
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Positive
import Conjectures.CenterManuscripts.HqqDenominatorGuard.SeriesExpansion

-- Twists.Division.Defs
section

/-! The two determinant convolutions of RankTheory/Analytic.md.
For positive d, e each solution of M = d k² + e m lies in the
displayed box, including k = m = 0 at M = 0. -/

namespace HqqPT.Division
open Finset UpperHalfPlane HqqPT.Theta
noncomputable section

def conv (d e : ℕ) (a : ℕ → ℂ) (M : ℕ) : ℂ :=
  ∑ k ∈ Icc (-(M:ℤ)) (M:ℤ), ∑ m ∈ range (M+1),
    if M = d * k.natAbs^2 + e * m then a m else 0

end
end HqqPT.Division

end

-- Twists.Division.Series
section

/-!
Formal division at full level. All infinite sums in the coefficient
identities have finite support. No estimate on the input a is used.
The actual quotient will be obtained from a unit of QSeriesFunction.
-/

namespace HqqPT.Division

open Finset UpperHalfPlane Function.Periodic Modular LaurentSeries
open scoped LaurentSeries
noncomputable section

variable {d e N : ℕ} {a : ℕ → ℂ}

def deg (d : ℕ) (k : ℤ) : ℕ := d * k.natAbs^2

def box (M : ℕ) := Icc (-(M:ℤ)) (M:ℤ)

theorem mem_box (hd : 0 < d) {k : ℤ} {M : ℕ} (hk : deg d k ≤ M) : k ∈ box M := by
  have h₁ : k.natAbs ≤ k.natAbs^2 := Nat.le_self_pow two_ne_zero _
  have h₂ : k.natAbs^2 ≤ deg d k := Nat.le_mul_of_pos_left _ hd
  rw [box,mem_Icc]
  omega

def shell (d M : ℕ) := (box M).filter fun k => deg d k = M

theorem shell_iff (hd : 0 < d) {k : ℤ} {M : ℕ} : k ∈ shell d M ↔ deg d k = M :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_box hd h.le,h⟩⟩

def counts (d M : ℕ) : ℂ := ∑ _k ∈ shell d M, (1:ℂ)

def padded (e : ℕ) (a : ℕ → ℂ) (n : ℕ) := if e ∣ n then a (n/e) else 0

def formal (a : ℕ → ℂ) := HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk a)

theorem coeff_formal (a : ℕ → ℂ) (n : ℕ) : (formal a).coeff (n:ℤ) = a n := by
  simp [formal]

theorem coeff_neg (a : ℕ → ℂ) {n : ℤ} (hn : n < 0) : (formal a).coeff n = 0 :=
  le_orderTop_iff.mp (zero_le_orderTop_coe (PowerSeries.mk a)) _ hn

theorem counts_box (hd : 0 < d) {n : ℤ} {M : ℕ} (hn : n ≤ (M:ℤ)) :
    (formal (counts d)).coeff n =
      ∑ k ∈ box M, if (deg d k : ℤ) = n then (1:ℂ) else 0 := by
  by_cases h : n < 0
  · rw [coeff_neg _ h]
    exact (sum_eq_zero fun k _ => ite_eq_right (by omega)).symm
  lift n to ℕ using le_of_not_gt h
  rw [coeff_formal,counts,← sum_filter]
  congr 1
  ext k
  rw [shell_iff hd,mem_filter,Nat.cast_inj]
  exact ⟨fun hk => ⟨mem_box hd (by omega : deg d k ≤ M),hk⟩,And.right⟩

theorem coeff_conv (hd : 0 < d) (he : 0 < e) (a : ℕ → ℂ) (M : ℕ) :
    (formal (counts d) * formal (padded e a)).coeff (M:ℤ) = conv d e a M := by
  let F (n : ℕ) := (formal (counts d)).coeff ((M:ℤ)-n) * a (n/e)
  have hsum : HasSum (fun n => if e ∣ n then F n else 0)
      ((formal (counts d) * formal (padded e a)).coeff (M:ℤ)) := by
    refine (hasSum_coeff_mul_ofPowerSeries (formal (counts d)) (padded e a) M).congr_fun ?_
    intro n
    simp only [padded,mul_ite,mul_zero,F]
  have h := (hasSum_ite_dvd_iff he.ne').mp hsum
  have hh : HasSum (fun m => (formal (counts d)).coeff ((M:ℤ)-(↑(e*m):ℤ)) * a m)
      ((formal (counts d) * formal (padded e a)).coeff (M:ℤ)) := by
    refine h.congr_fun ?_
    intro m
    simp only [F,Nat.mul_div_cancel_left _ he]
  have hz (m : ℕ) (hm : m ∉ range (M+1)) :
      (formal (counts d)).coeff ((M:ℤ)-(↑(e*m):ℤ)) * a m = 0 := by
    rw [mem_range] at hm
    have hm' := Nat.le_mul_of_pos_left m he
    rw [coeff_neg _ (by omega),zero_mul]
  rw [hh.unique (hasSum_sum_of_ne_finset_zero hz),conv,sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [counts_box hd (by omega : (M:ℤ)-(↑(e*m):ℤ) ≤ M),sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have heq : (deg d k : ℤ) = (M:ℤ)-(↑(e*m):ℤ) ↔ M = d*k.natAbs^2 + e*m := by
    unfold deg
    omega
  simp only [ite_mul,one_mul,zero_mul,heq]

theorem factor {g : QSeriesFunction N} (hg : (1:ℤ) ≤ g.series.orderTop)
    (hd : 0 < d) (he : 0 < e) (h₀ : a 0 = 0)
    (hc : ∀ M : ℕ, 0 < M → g.series.coeff M = conv d e a M) :
    g.series = formal (counts d) * formal (padded e a) := by
  ext j
  by_cases hj : j < 0
  · have hp : (0:ℤ) ≤ (formal (counts d) * formal (padded e a)).orderTop :=
      le_orderTop_mul (zero_le_orderTop_coe _) (zero_le_orderTop_coe _)
    exact (le_orderTop_iff.mp hg j (by omega)).trans (le_orderTop_iff.mp hp j hj).symm
  lift j to ℕ using le_of_not_gt hj
  rw [coeff_conv hd he]
  rcases eq_zero_or_pos j with rfl | hj'
  · rw [le_orderTop_iff.mp hg _ (by simp)]
    simp [conv,h₀]
  exact hc j hj'

theorem padded_sum (he : 0 < e) {q s : ℂ} :
    HasSum (fun n => padded e a n * q ^ n) s ↔
      HasSum (fun n => a n * (q ^ e) ^ n) s := by
  simp only [padded,ite_mul,zero_mul,hasSum_ite_dvd_iff he.ne',
    Nat.mul_div_cancel_left _ he,pow_mul]

theorem counts_sum (hd : 0 < d) {q s : ℂ}
    (h : HasSum (fun k : ℤ => q ^ deg d k) s) :
    HasSum (fun n => counts d n * q ^ n) s := by
  let F (k : ℤ) := q ^ deg d k
  have hs : HasSum F s := h
  refine (hs.tsum_fiberwise (deg d)).congr_fun ?_
  intro n
  have he : (deg d) ⁻¹' {n} = (↑(shell d n) : Set ℤ) := by
    ext k
    exact (shell_iff hd).symm
  rw [he,Finset.tsum_subtype',counts,sum_mul]
  exact sum_congr rfl fun k hk => by simp only [F,(shell_iff hd).mp hk,one_mul]

/-- Division is justified by the scalar theta having no zeros on ℍ.
The formal factorization then identifies the quotient on the entire
punctured disc, even for arbitrary input coefficients. -/
theorem divide [NeZero N] {g : QSeriesFunction N} (hg : (1:ℤ) ≤ g.series.orderTop)
    (hd : 0 < d) (he : 0 < e) (h₀ : a 0 = 0)
    (hc : ∀ M : ℕ, 0 < M → g.series.coeff M = conv d e a M)
    {F : ℍ → ℂ} (hf : HasQExpansion N F (formal (counts d))) (hn : ∀ z, F z ≠ 0)
    (z : ℍ) :
    HasSum (fun m => a m * (qParam N z ^ e) ^ m) (g z / F z) := by
  have hu := hf.toQSeriesFunction.isUnit_of_ne_zero hn
  obtain ⟨G,hG⟩ := (hu.dvd : hf.toQSeriesFunction ∣ g)
  have hh := congrArg QSeriesFunction.series hG
  rw [map_mul,QSeriesFunction.series_toQSeriesFunction,factor hg hd he h₀ hc] at hh
  have ht : formal (counts d) ≠ 0 := by
    rw [← QSeriesFunction.series_toQSeriesFunction hf,ne_eq,QSeriesFunction.series_eq_zero]
    exact hu.ne_zero
  have hs : HasQExpansion N G (formal (padded e a)) :=
    (mul_left_cancel₀ ht hh).symm ▸ G.hasQExpansion
  have heq : g z / F z = G z := by
    rw [hG]
    change F z * G z / F z = G z
    exact mul_div_cancel_left₀ _ (hn z)
  rw [heq,← padded_sum he]
  simpa only [PowerSeries.coeff_mk] using (hasQExpansion_ofPowerSeries_iff.mp hs z)

end
end HqqPT.Division

/-!
Nonvanishing of the scalar theta on the punctured disc.
RankTheory/Analytic.md uses the duplication identity. Under the map
(x,y) ↦ (x+y,x−y), the image consists of pairs of equal parity. Outside
the image the two orders of the variables cancel. Iteration takes a
putative zero to the cusp where the constant coefficient is one.
-/

namespace HqqPT.Division

open UpperHalfPlane Function.Periodic Filter Topology Modular LaurentSeries
open Real (pi)
open scoped LaurentSeries
noncomputable section

def term (q : ℂ) (n : ℤ) := q ^ n.natAbs^2
def unary (q : ℂ) := ∑' n : ℤ, term q n

variable {q : ℂ}

theorem sq_cast (k : ℤ) : (↑(k.natAbs^2) : ℤ) = k^2 := by
  rw [Nat.cast_pow,← Int.abs_eq_natAbs,sq_abs]

theorem sq_cast_complex (k : ℤ) : (↑(k.natAbs^2) : ℂ) = (k:ℂ)^2 := by
  rw [← Int.cast_natCast,sq_cast,Int.cast_pow]

theorem term_eq (h : ℝ) (z : ℂ) (k : ℤ) :
    term (qParam h z) k = Complex.exp (2*Real.pi*Complex.I*(k:ℂ)^2*z/h) := by
  rw [term,qParam,← Complex.exp_nat_mul,sq_cast_complex]
  congr 1
  ring

theorem unary_sum (hq : q ∈ Complex.puncturedDisc) : HasSum (term q) (unary q) := by
  obtain ⟨z,rfl⟩ := Complex.exists_qParam_eq (by norm_num : (0:ℝ) < 1) hq.1 hq.2
  apply Summable.hasSum
  refine (Positive.sum_gauss (by norm_num : (0:ℝ) < 2) z).congr ?_
  intro n
  rw [term_eq,Positive.gauss]
  push_cast
  congr 1
  ring

theorem inside_pow (hq : q ∈ Complex.puncturedDisc) {d : ℕ} (hd : 0 < d) :
    q ^ d ∈ Complex.puncturedDisc := by
  refine ⟨mem_ball_zero_iff.mpr ?_,pow_ne_zero d (show q ≠ 0 from hq.2)⟩
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq.1) hd.ne'

theorem inside_neg (hq : q ∈ Complex.puncturedDisc) : -q ∈ Complex.puncturedDisc :=
  ⟨mem_ball_zero_iff.mpr (by rw [norm_neg];exact mem_ball_zero_iff.mp hq.1),
    neg_ne_zero.mpr (show q ≠ 0 from hq.2)⟩

theorem unary_expansion (N : ℕ) [NeZero N] {d : ℕ} (hd : 0 < d) :
    HasQExpansion N (fun z => unary (qParam N z ^ d)) (formal (counts d)) := by
  apply hasQExpansion_ofPowerSeries_iff.mpr
  intro z
  simp only [PowerSeries.coeff_mk]
  apply counts_sum hd
  refine (unary_sum (inside_pow (qParam_mem_puncturedDisc z) hd)).congr_fun ?_
  intro k
  rw [deg,pow_mul,term]

theorem unary_tendsto : Tendsto unary (𝓝[≠] 0) (𝓝 1) := by
  have h : HasQExpansion 1 (fun z => unary (qParam 1 z)) (formal (counts 1)) := by
    simpa using unary_expansion 1 (d := 1) (by decide)
  have h₀ : (formal (counts 1)).coeff 0 = 1 := by
    rw [counts_box (d := 1) (M := 0) (by decide) (by simp)]
    simp [box,deg]
  have ht := (hasSumNearZero_eval h.mem_convergent).tendsto_coeff_zero
    (zero_le_orderTop_coe _)
  rw [h₀] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q hq hq'
  obtain ⟨z,rfl⟩ := Complex.exists_qParam_eq (by norm_num : (0:ℝ) < 1) hq' hq
  exact h.eval_qParam z

private def eps (n : ℤ) : ℂ := if n % 2 = 0 then 1 else -1

private theorem term_neg (q : ℂ) (n : ℤ) : term (-q) n = eps n * term q n := by
  unfold term eps
  have hs : n.natAbs^2 % 2 = n.natAbs % 2 := by
    rw [sq,Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one n.natAbs with h | h <;> rw [h]
  split
  · obtain ⟨k,hk⟩ : Even (n.natAbs^2) := Nat.even_iff.mpr (by omega)
    rw [hk,← two_mul,pow_mul,neg_sq,← pow_mul,one_mul]
  · obtain ⟨k,hk⟩ : Odd (n.natAbs^2) := Nat.odd_iff.mpr (by omega)
    rw [hk,pow_succ,pow_succ,pow_mul,neg_sq,← pow_mul,mul_neg,neg_one_mul]

private def shear (p : ℤ × ℤ) := (p.1+p.2,p.1-p.2)

private theorem shear_inj : Function.Injective shear := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  simp only [shear,Prod.mk.injEq] at he
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)

private def wt (q : ℂ) (p : ℤ × ℤ) := term q p.1 * term (-q) p.2

private theorem off_shear (q : ℂ) (p : ℤ × ℤ) (h : p ∉ Set.range shear) :
    wt q p + wt q p.swap = 0 := by
  have he : p.1 % 2 ≠ p.2 % 2 := by
    intro hh
    apply h
    exact ⟨((p.1+p.2)/2,(p.1-p.2)/2),Prod.ext (by dsimp [shear];omega)
      (by dsimp [shear];omega)⟩
  have hs : eps p.1 = -eps p.2 := by
    unfold eps
    split_ifs <;> norm_num <;> omega
  simp only [wt,Prod.fst_swap,Prod.snd_swap,term_neg,hs]
  ring

private theorem on_shear (q : ℂ) (p : ℤ × ℤ) :
    wt q (shear p) + wt q (shear p).swap =
      2 * (term (-(q^2)) p.1 * term (-(q^2)) p.2) := by
  have hp : eps (p.1+p.2) = eps p.1 * eps p.2 := by
    unfold eps
    split_ifs <;> norm_num <;> omega
  have hm : eps (p.1-p.2) = eps p.1 * eps p.2 := by
    unfold eps
    split_ifs <;> norm_num <;> omega
  have hn : (p.1+p.2).natAbs^2 + (p.1-p.2).natAbs^2 =
      2*p.1.natAbs^2 + 2*p.2.natAbs^2 := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
      sq_cast,sq_cast,sq_cast,sq_cast]
    push_cast
    ring
  have hw : term q (p.1+p.2) * term q (p.1-p.2) =
      term (q^2) p.1 * term (q^2) p.2 := by
    unfold term
    rw [← pow_add,hn,pow_add,pow_mul,pow_mul]
  simp only [wt,shear,Prod.fst_swap,Prod.snd_swap,term_neg,hp,hm]
  linear_combination 2 * eps p.1 * eps p.2 * hw

theorem duplicate (hq : q ∈ Complex.puncturedDisc) :
    unary q * unary (-q) = unary (-(q^2)) ^ 2 := by
  have h := unary_sum hq
  have k := unary_sum (inside_neg hq)
  have l := unary_sum (inside_neg (inside_pow hq (by decide : 0 < 2)))
  have hm : HasSum (wt q) (unary q * unary (-q)) :=
    h.mul k (summable_mul_of_summable_norm h.summable.norm k.summable.norm)
  have hn := hm.add ((Equiv.prodComm ℤ ℤ).hasSum_iff.mpr hm)
  have ht := (shear_inj.hasSum_iff (off_shear q)).mpr hn
  have hs := l.mul l (summable_mul_of_summable_norm l.summable.norm l.summable.norm)
  have he := ht.unique ((hs.mul_left 2).congr_fun fun p => on_shear q p)
  rw [← two_mul,← sq] at he
  exact mul_left_cancel₀ two_ne_zero he

theorem unary_ne (hq : q ∈ Complex.puncturedDisc) : unary q ≠ 0 := by
  intro hz
  have step {w : ℂ} (hw : w ∈ Complex.puncturedDisc) (he : unary w = 0) :
      unary (-(w^2)) = 0 := by
    have ht := duplicate hw
    rw [he,zero_mul] at ht
    exact eq_zero_of_pow_eq_zero ht.symm
  let f (n : ℕ) := -(q ^ (2^(n+1) : ℕ))
  have hall (n : ℕ) : unary (f n) = 0 := by
    induction n with
    | zero => simpa [f] using step hq hz
    | succ n ih =>
      have hm : f n ∈ Complex.puncturedDisc := inside_neg (inside_pow hq (by positivity))
      have he : f (n+1) = -((f n)^2) := by
        unfold f
        rw [neg_sq,← pow_mul,pow_succ 2 (n+1)]
      rw [he]
      exact step hm ih
  have ht : Tendsto f atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (mem_ball_zero_iff.mp hq.1)
      have hp : Tendsto (fun n : ℕ => 2^(n+1) : ℕ → ℕ) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp (tendsto_add_atTop_nat 1)
      simpa only [f,Function.comp_def,neg_zero] using (h.comp hp).neg
    · exact Eventually.of_forall fun n => neg_ne_zero.mpr (pow_ne_zero _ (show q ≠ 0 from hq.2))
  have h := unary_tendsto.comp ht
  rw [show unary ∘ f = fun _ => 0 from funext hall] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

end
end HqqPT.Division

/-!
The scalar series θ(a z) in the convention exp(2πi a n² z).
We use the one-dimensional Gaussian inversion of Positive.Gaussian
on the trivial residue class. Only the positive scale enters the
constant, so all the z-dependent square roots are Theta.rootFactor.
-/

namespace HqqPT.Division

open UpperHalfPlane Function.Periodic Filter Topology Modular ModularGroup Theta
noncomputable section

def stretch (a : ℝ) (ha : 0 < a) (z : ℍ) : ℍ :=
  ⟨(a:ℂ)*z, by simpa using mul_pos ha z.im_pos⟩

@[simp] theorem coe_stretch (a : ℝ) (ha : 0 < a) (z : ℍ) :
    ((stretch a ha z):ℂ) = (a:ℂ)*z := rfl

@[simp] theorem im_stretch (a : ℝ) (ha : 0 < a) (z : ℍ) :
    (stretch a ha z).im = a * z.im := by simp [stretch]

theorem eventually_high {p : ℍ → Prop} (h : ∀ᶠ z in atImInfty, p z) :
    ∃ R : ℝ, ∀ z : ℍ, R ≤ z.im → p z := by
  change {z : ℍ | p z} ∈ Filter.comap (fun z : ℍ => z.im) atTop at h
  obtain ⟨s,hs,hsub⟩ := h
  obtain ⟨r,hr⟩ := mem_atTop_sets.mp hs
  exact ⟨r,fun z hz => hsub (show z.im ∈ s from hr _ hz)⟩

theorem goes_high {w : ℍ → ℍ} {a : ℝ} (ha : 0 < a)
    (h : ∀ z, (w z).im = a*z.im) : Tendsto w atImInfty atImInfty := by
  change Tendsto w _ (Filter.comap (fun z : ℍ => z.im) atTop)
  rw [tendsto_comap_iff]
  refine tendsto_atTop.2 fun b => ?_
  have hi : Tendsto (fun z : ℍ => z.im) atImInfty atTop := tendsto_comap
  filter_upwards [hi.eventually (eventually_ge_atTop (b/a))] with z hz
  change b ≤ (w z).im
  rw [h,mul_comm]
  exact (div_le_iff₀ ha).mp hz

theorem stretch_high (a : ℝ) (ha : 0 < a) : Tendsto (stretch a ha) atImInfty atImInfty :=
  goes_high ha (im_stretch a ha)

def theta (a : ℝ) (z : ℍ) := unary (qParam 1 ((a:ℂ)*z))

theorem theta_ne (a : ℝ) (ha : 0 < a) (z : ℍ) : theta a z ≠ 0 := by
  apply unary_ne
  simpa using qParam_mem_puncturedDisc (N := 1) (stretch a ha z)

theorem theta_limit (a : ℝ) (ha : 0 < a) : Tendsto (theta a) atImInfty (𝓝 1) := by
  unfold theta
  simpa only [Function.comp_def,coe_stretch,Nat.cast_one] using
    unary_tendsto.comp ((tendsto_qParam 1).comp (stretch_high a ha))

theorem theta_gauss (a : ℝ) (z : ℍ) :
    theta a z = ∑' n : ℤ, Positive.gauss (2*a) z n := by
  apply tsum_congr
  intro n
  rw [term_eq,Positive.gauss]
  push_cast
  congr 1
  ring

def constant (a : ℝ) := Positive.scaleRoot (1/(2*a))

theorem constant_ne (a : ℝ) (ha : 0 < a) : constant a ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr (by positivity)))

theorem theta_S (a : ℝ) (ha : 0 < a) (z : ℍ) :
    theta a (S • z) = constant a * rootFactor z * theta (1/(4*a)) z := by
  have h := Positive.gauss_progression (α := 2*a) (β := 1/(2*a))
    (by positivity) (by push_cast;field_simp) z (0 : ZMod 1)
  rw [theta_gauss,theta_gauss,show (2:ℝ)*(1/(4*a)) = 1/(2*a) by ring]
  simpa [constant,Positive.liftZ,Positive.wave] using h

theorem sheet_limit {N : ℕ} [NeZero N] (g : positive N) (X : Modular.HqqCM.MatMod N) :
    Tendsto (g.val X) atImInfty (𝓝 0) := by
  have h₀ : (g.val X).series.coeff 0 = 0 :=
    LaurentSeries.le_orderTop_iff.mp (g.prop.2 X) 0 (by decide)
  rw [← h₀]
  exact (g.val X).hasQExpansion.tendsto_coeff_zero
    (LaurentSeries.le_orderTop_mono (g.prop.2 X))

theorem bounded_sq {f : ℍ → ℂ} (h : Tendsto (fun z => (f z)^2) atImInfty (𝓝 0)) :
    boundedStrip f := by
  obtain ⟨R,hR⟩ := eventually_high (h.eventually (Metric.ball_mem_nhds _ one_pos))
  refine ⟨1,R,fun z hz _ => ?_⟩
  have he : ‖(f z)^2‖ < 1 := mem_ball_zero_iff.mp (hR z hz)
  rw [norm_pow] at he
  nlinarith

end
end HqqPT.Division

/-!
The I and S sheets. Evaluating at 8z and z/8 respectively produces
the parameters q₈ and q₁₆. The S-transformation gives the constant
−1 / (64 √(1/(4u))) in front of the second quotient.
-/

namespace HqqPT.Division

open UpperHalfPlane ModularGroup Modular Function.Periodic Theta Filter Topology
noncomputable section

variable {u : ℕ} [NeZero (64*u)] {a b : ℕ → ℂ}

def eight := stretch 8 (by norm_num)
def eighth := stretch (1/8) (by norm_num)

theorem eight_S (z : ℍ) : eight (S • z) = S • eighth z := by
  apply UpperHalfPlane.ext
  unfold eight eighth
  have ih (t : ℍ) : (↑(S • t) : ℂ) = (-(t:ℂ))⁻¹ := by rw [modular_S_smul]
  rw [coe_stretch,ih,ih,coe_stretch]
  push_cast
  have := z.ne_zero
  field_simp

def first (g : positive (64*u)) (z : ℍ) : ℂ :=
  g.val 1 (eight z) / theta (2*u) z

def second (g : positive (64*u)) (z : ℍ) : ℂ :=
  g.val (turnS (64*u)) (eighth z) / theta (1/(8*u)) z

def multiplier (u : ℕ) : ℂ := -1/(64*constant (2*u))

theorem reflected (hu : 0 < u) (g : positive (64*u)) (z : ℍ) :
    reflect (first g) z = multiplier u * second g z := by
  have hc := constant_ne (2*u) (by positivity)
  have hj := Positive.root_ne z
  have ht := theta_ne (1/(8*u)) (by positivity) z
  have he : ((eighth z):ℂ)^2 = -(rootFactor z)^4 / 64 := by
    rw [show 4 = 2 * (2:ℕ) by rfl,pow_mul,rootFactor_sq,eighth,coe_stretch]
    push_cast
    rw [mul_pow (-Complex.I),neg_sq,Complex.I_sq]
    ring
  rw [reflect,first,eight_S,atS,he,theta_S _ (by positivity),
    show (4:ℝ)*(2*u) = 8*u by ring,multiplier,second]
  field_simp

theorem primary (hu : 0 < u) (g : positive (64*u)) (h₀ : a 0 = 0)
    (hI : ∀ M : ℕ, 0 < M → (g.val 1).series.coeff (M:ℤ) = conv (16*u^2) u a M) :
    expansion a (first g) := by
  intro z
  have hu' : (u:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  have hq := divide (g.prop.2 1) (by positivity : 0 < 16*u^2) hu h₀ hI
    (unary_expansion (64*u) (by positivity : 0 < 16*u^2))
    (fun w => unary_ne (inside_pow (qParam_mem_puncturedDisc w) (by positivity))) (eight z)
  have hx : qParam (64*u : ℕ) (eight z) ^ u = qParam 8 z := by
    rw [eight,coe_stretch,qParam,← Complex.exp_nat_mul,qParam]
    congr 1
    push_cast
    field_simp
    ring
  have hy : qParam (64*u : ℕ) (eight z) ^ (16*u^2) =
      qParam 1 ((↑(2*u : ℝ):ℂ)*z) := by
    rw [eight,coe_stretch,qParam,← Complex.exp_nat_mul,qParam]
    congr 1
    push_cast
    field_simp
    ring
  rw [hx,hy] at hq
  exact hq

theorem secondary (hu : 0 < u) (g : positive (64*u)) (h₀ : b 0 = 0)
    (hS : ∀ M : ℕ, 0 < M →
      (g.val (turnS (64*u))).series.coeff (M:ℤ) = conv 64 (32*u) b M) (z : ℍ) :
    HasSum (fun n => b n * qParam 16 z ^ n) (second g z) := by
  have hu' : (u:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  have hq := divide (g.prop.2 (turnS (64*u))) (by decide : 0 < 64)
    (by positivity : 0 < 32*u) h₀ hS (unary_expansion (64*u) (by decide : 0 < 64))
    (fun w => unary_ne (inside_pow (qParam_mem_puncturedDisc w) (by decide))) (eighth z)
  have hx : qParam (64*u : ℕ) (eighth z) ^ (32*u) = qParam 16 z := by
    rw [eighth,coe_stretch,qParam,← Complex.exp_nat_mul,qParam]
    congr 1
    push_cast
    field_simp
    ring
  have hy : qParam (64*u : ℕ) (eighth z) ^ (64:ℕ) =
      qParam 1 ((↑(1/(8*u) : ℝ):ℂ)*z) := by
    rw [eighth,coe_stretch,qParam,← Complex.exp_nat_mul,qParam]
    congr 1
    push_cast
    field_simp
  rw [hx,hy] at hq
  exact hq

theorem reflect_shift (hu : 0 < u) (g : positive (64*u))
    (hb : ∀ n, n % 4 ≠ 1 → b n = 0)
    (hS : ∀ M : ℕ, 0 < M →
      (g.val (turnS (64*u))).series.coeff (M:ℤ) = conv 64 (32*u) b M) (z : ℍ) :
    reflect (first g) ((4:ℝ) +ᵥ z) = Complex.I * reflect (first g) z := by
  have hi : qParam 16 (↑(4:ℝ) : ℂ) = Complex.I := by
    rw [qParam]
    refine (congrArg Complex.exp ?_).trans Complex.exp_pi_div_two_mul_I
    push_cast
    ring
  have hpow {n : ℕ} (hn : n % 4 = 1) : Complex.I ^ n = Complex.I := by
    calc
      _ = Complex.I ^ (n % 4 + 4*(n/4)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,Complex.I_pow_four,one_pow,hn,pow_one,mul_one]
  have hs := secondary hu g (hb 0 (by decide)) hS
  have he : second g ((4:ℝ) +ᵥ z) = Complex.I * second g z := by
    apply (hs _).unique
    refine ((hs z).mul_left Complex.I).congr_fun fun n => ?_
    by_cases hn : n % 4 = 1
    · rw [coe_vadd,Complex.qParam_add,hi,mul_pow,hpow hn]
      ring
    · rw [hb n hn,zero_mul,zero_mul,mul_zero]
  rw [reflected hu,reflected hu,he,mul_left_comm]

theorem bounded_reflect (hu : 0 < u) (g : positive (64*u)) :
    boundedStrip (reflect (first g)) := by
  have h : Tendsto (second g) atImInfty (𝓝 0) := by
    have ht := (sheet_limit g (turnS (64*u))).comp (stretch_high (1/8) (by norm_num))
    simpa only [Function.comp_def,zero_div] using!
      ht.div (theta_limit (1/(8*u)) (by positivity)) one_ne_zero
  apply bounded_sq
  simpa only [reflected hu,zero_pow two_ne_zero,mul_zero] using
    (h.const_mul (multiplier u)).pow 2

end
end HqqPT.Division

/-!
At the cusp 1/2 put w = 2−1/z and v = (2z−1)/4. We have
8 S w + 4 = S v and 2u S w + u = (u/4) S v. After the shifts
the numerator transforms to a positive sheet and the denominator
to a theta with argument v/u. We square the quotient to avoid
combining square roots across a branch cut.
-/

namespace HqqPT.Division

open UpperHalfPlane ModularGroup Modular Modular.HqqCM Function.Periodic Theta Filter Topology
open scoped MatrixGroups
noncomputable section

variable {u N : ℕ}

private def w (z : ℍ) := (2:ℝ) +ᵥ (S • z)
private def v (z : ℍ) := (-(1/4):ℝ) +ᵥ stretch (1/2) (by norm_num) z

private theorem v_high : Tendsto v atImInfty atImInfty :=
  goes_high (by norm_num : (0:ℝ) < 1/2) fun z => by simp [v]

private theorem w_mul (z : ℍ) : (w z:ℂ) * z = 4 * v z := by
  rw [w,v,coe_vadd,coe_vadd,coe_stretch,modular_S_smul]
  push_cast
  have := z.ne_zero
  field_simp
  ring

private theorem shape (z : ℍ) : (4:ℝ) +ᵥ eight (S • w z) = S • v z := by
  apply UpperHalfPlane.ext
  rw [coe_vadd,eight,coe_stretch,modular_S_smul,modular_S_smul]
  push_cast
  have hw := (w z).ne_zero
  have hv := (v z).ne_zero
  have he : (w z : ℂ) * (4 * (v z:ℂ) + 1) = 8 * (v z:ℂ) := by
    have ht : 4 * (v z:ℂ) + 1 = 2 * (z:ℂ) := by
      rw [v,coe_vadd,coe_stretch]
      push_cast
      ring
    rw [ht,mul_left_comm,w_mul]
    ring
  field_simp
  linear_combination he

private def fourth (N : ℕ) := reduce N (T ^ (4:ℤ) : SL(2,ℤ))

private theorem shifted_sheet [NeZero N] (g : positive N) (z : ℍ) :
    g.val 1 (eight (S • w z)) =
      (v z:ℂ)^2 * g.val (turnS N * fourth N) (v z) := by
  have ht := apply_smul_of_mem_forms g.prop.1 (T ^ (4:ℤ)) 1 (eight (S • w z))
  have hd : denom (T ^ (4:ℤ) : SL(2,ℤ)) (eight (S • w z)) = 1 := by
    rw [ModularGroup.denom_apply,ModularGroup.coe_T_zpow]
    simp
  have hs : (T ^ (4:ℤ) : SL(2,ℤ)) • eight (S • w z) = S • v z := by
    simpa only [modular_T_zpow_smul,Int.cast_ofNat] using shape z
  rw [mul_one,hd,one_zpow,one_mul,hs] at ht
  have h := atS (N := N) ⟨_,right_positive g.prop (fourth N)⟩ (v z)
  change g.val (1 * fourth N) (S • v z) = _ at h
  rw [one_mul] at h
  exact ht.symm.trans h

private theorem q_shift (x : ℂ) (n : ℕ) : qParam 1 (x+n) = qParam 1 x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,← add_assoc,Complex.qParam_add_one,ih]

private theorem shifted_theta (u : ℕ) (z : ℍ) :
    theta (2*u) (S • w z) = theta (u/4) (S • v z) := by
  have h := congrArg (fun y : ℍ => (y:ℂ)) (shape z)
  simp only [coe_vadd,eight,coe_stretch] at h
  unfold theta
  rw [← q_shift _ u,← h]
  congr 2
  push_cast
  ring

private theorem factors_sq (z : ℍ) :
    (rootFactor (v z) * rootFactor (w z)^3 * rootFactor z^3)^2 =
      64 * Complex.I * (v z:ℂ)^4 := by
  have hw : (rootFactor (w z) * rootFactor z)^2 = -4 * (v z:ℂ) := by
    rw [mul_pow,rootFactor_sq,rootFactor_sq,mul_mul_mul_comm,
      neg_mul_neg,Complex.I_mul_I,w_mul]
    ring
  rw [mul_assoc,← mul_pow,mul_pow,rootFactor_sq,← pow_mul,
    Nat.mul_comm 3 2,pow_mul,hw]
  ring

private theorem last_sq [NeZero (64*u)] (hu : 0 < u) (g : positive (64*u)) (z : ℍ) :
    (lastCusp (first g) z)^2 =
      (g.val (turnS (64*u) * fourth (64*u)) (v z) / theta (1/u) (v z))^2 /
      (constant (u/4)^2 * 64 * Complex.I) := by
  have hc := constant_ne (u/4) (by positivity)
  have ht := theta_ne (1/u) (by positivity) (v z)
  have hv := (v z).ne_zero
  have hi := Complex.I_ne_zero
  change (g.val 1 (eight (S • w z)) / theta (2*u) (S • w z) /
    rootFactor (w z)^3 / rootFactor z^3)^2 = _
  rw [shifted_sheet,shifted_theta,theta_S _ (by positivity),
    show (4:ℝ)*(u/4) = u by ring,← div_mul_eq_div_div,← div_mul_eq_div_div]
  have he : constant (u/4) * rootFactor (v z) * theta (1/u) (v z) *
      (rootFactor (w z)^3 * rootFactor z^3) =
      constant (u/4) * theta (1/u) (v z) *
        (rootFactor (v z) * rootFactor (w z)^3 * rootFactor z^3) := by ring
  rw [he,div_pow,mul_pow (constant (u/4) * theta (1/u) (v z)),factors_sq]
  field_simp

theorem bounded_last [NeZero (64*u)] (hu : 0 < u) (g : positive (64*u)) :
    boundedStrip (lastCusp (first g)) := by
  have h := ((sheet_limit g (turnS (64*u) * fourth (64*u))).div
    (theta_limit (1/u) (by positivity)) one_ne_zero).comp v_high
  apply bounded_sq
  simp only [last_sq hu]
  simpa only [Function.comp_def,Pi.div_apply,zero_div,zero_pow two_ne_zero] using!
    (h.pow 2).div_const (constant (u/4)^2 * 64 * Complex.I)

end
end HqqPT.Division

/-! Analytic quotient for the two formal determinant identities from
RankTheory/Analytic.md and RankTheory/Kernel.md, sections 1 and 3. -/

namespace HqqPT.Division
open Finset UpperHalfPlane HqqPT.Theta
noncomputable section

theorem series {u t : ℕ} [NeZero (64*u)] (hu : 0 < u)
    (ht : t = 1 ∨ t = 3) (g : positive (64*u)) (a b : ℕ → ℂ)
    (ha : ∀ n, n % 8 ≠ t → a n = 0)
    (hb : ∀ n, n % 4 ≠ 1 → b n = 0)
    (hI : ∀ M : ℕ, 0 < M →
      (g.val 1).series.coeff (M:ℤ) = conv (16*u^2) u a M)
    (hS : ∀ M : ℕ, 0 < M →
      (g.val (turnS (64*u))).series.coeff (M:ℤ) = conv 64 (32*u) b M) :
    ∃ f : ℍ → ℂ, Theta.Series t a f := by
  have h₀ := ha 0 (by omega)
  exact ⟨first g,ha,primary hu g h₀ hI,reflect_shift hu g hb hS,
    bounded_reflect hu g,bounded_last hu g⟩

end
end HqqPT.Division

end

-- Twists.Pic.Rule
section

/-! Weakly holomorphic modular functions defined over the rationals.
We only need Galois compatibility of the Laurent coefficients and can
therefore invert a family of modular units on the invertible sheets. -/

namespace HqqPT.Pic
open SetLike Theta Modular Modular.HqqCM UpperHalfPlane
open Matrix hiding zpow_neg
open scoped MatrixGroups

noncomputable section
variable {N : ℕ} [NeZero N] {k l : ℤ} {f g : Family N}

structure Rule (k : ℤ) (f : Family N) : Prop where
  modular : f ∈ forms N (MatMod N) k
  conjugate : ∀ (σ : ℂ ≃+* ℂ) Y,
    QSeriesFunction.IsConjugate (f Y) σ (f (cyclotomicMatrix N σ * Y))

theorem rule_of_mem (h : f ∈ arithmeticForms N k) : Rule k f :=
  ⟨h.mem_forms,h.isConjugate⟩

theorem Rule.mul (hf : Rule k f) (hg : Rule l g) : Rule (k+l) (f*g) :=
  ⟨mul_mem_graded hf.modular hg.modular,fun σ Y =>
    (hf.conjugate σ Y).mul (hg.conjugate σ Y)⟩

theorem Rule.neg (hf : Rule k f) : Rule k (-f) := by
  refine ⟨neg_mem hf.modular,fun σ Y => ?_⟩
  have e := hf.conjugate σ Y
  unfold QSeriesFunction.IsConjugate at e ⊢
  rw [Pi.neg_apply,Pi.neg_apply,map_neg,map_neg,map_neg,e]

theorem Rule.add (hf : Rule k f) (hg : Rule k g) : Rule k (f+g) :=
  ⟨add_mem hf.modular hg.modular,fun σ Y =>
    (hf.conjugate σ Y).add (hg.conjugate σ Y)⟩

theorem rule_one : Rule (N := N) 0 1 := rule_of_mem (one_mem_graded (arithmeticForms N))

theorem Rule.inverse (hf : Rule k f) (hn : ∀ Y, IsUnit Y → ∀ z : ℍ, f Y z ≠ 0) :
    ∃ g : Family N, Rule (-k) g ∧ ∀ Y, IsUnit Y → f Y * g Y = 1 := by
  classical
  have hu (Y : MatMod N) (h : IsUnit Y) : IsUnit (f Y) :=
    QSeriesFunction.isUnit_of_ne_zero (hn Y h)
  let g (Y : MatMod N) : QSeriesFunction N := if h : IsUnit Y then
    ↑(hu Y h).unit⁻¹ else 0
  have one (Y : MatMod N) (h : IsUnit Y) : f Y * g Y = 1 := by
    rw [show g Y = ↑(hu Y h).unit⁻¹ from dite_eq_left h]
    exact (hu Y h).unit.mul_inv
  have nil (Y : MatMod N) (h : ¬ IsUnit Y) : g Y = 0 := dite_eq_right h
  have atz (Y : MatMod N) (h : IsUnit Y) (z : ℍ) : g Y z = (f Y z)⁻¹ := by
    have e := congrArg (fun F : QSeriesFunction N => F z) (one Y h)
    exact eq_inv_of_mul_eq_one_right (by simpa using e)
  refine ⟨g,⟨?_,?_⟩,one⟩
  · intro γ Y z
    change g (reduce N γ * Y) (γ • z) = _
    by_cases hy : IsUnit Y
    · rw [atz _ ((isUnit_reduce N γ).mul hy),atz _ hy,
        apply_smul_of_mem_forms hf.modular,mul_inv,zpow_neg]
    rw [nil _ (mt (isUnit_reduce N γ).mul_left_iff.mp hy),nil Y hy]
    simp
  intro σ Y
  have hm := isUnit_cyclotomicMatrix N σ
  by_cases hy : IsUnit Y
  · have o := one Y hy
    have o' := one _ (hm.mul hy)
    have he := hf.conjugate σ Y
    unfold QSeriesFunction.IsConjugate at he ⊢
    let R := LaurentSeries.mapRingHom (σ : ℂ →+* ℂ)
    have ho : R (f Y).series * R (g Y).series = 1 := by
      rw [← map_mul,← map_mul,o,map_one,map_one]
    have ho' : (f (cyclotomicMatrix N σ * Y)).series * (g (cyclotomicMatrix N σ * Y)).series = 1 :=
      by rw [← map_mul,o',map_one]
    change R (f Y).series = _ at he
    rw [he] at ho
    exact (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ho) (ho.trans ho'.symm))
  rw [nil _ hy,nil _ (mt hm.mul_left_iff.mp hy)]
  exact map_zero _

end
end HqqPT.Pic

end

-- Twists.Pic.Diagonal
section

/-! A finite tensor expression for the diagonal on full-level sheets.
It works at elliptic values too, since the individual factors are allowed
to have different weights. -/

namespace HqqPT.Pic
open Theta Modular Modular.HqqCM Matrix Finset
open scoped MatrixGroups

noncomputable section

abbrev Sheet (N : ℕ) := (MatMod N)ˣ
abbrev Two (N : ℕ) := Sheet N → Sheet N → QSeriesFunction N

variable {N : ℕ} [NeZero N]

def atom (f g : Family N) : Two N := fun A B => f A * g B

inductive Tensorial : Two N → Prop
  | atom {r : ℤ} {f g : Family N} (hr : Even r) (hf : Rule (-r) f) (hg : Rule r g) :
      Tensorial (Pic.atom f g)
  | add {F G : Two N} (hF : Tensorial F) (hG : Tensorial G) : Tensorial (F+G)

theorem Tensorial.one : Tensorial (1 : Two N) := by
  have e : (1 : Two N) = Pic.atom (1 : Family N) 1 := by
    funext A B
    simp [Pic.atom]
  rw [e]
  exact Tensorial.atom (r := 0) (by decide) rule_one rule_one

theorem Tensorial.atom_mul {r : ℤ} {f g : Family N} {H : Two N}
    (hr : Even r) (hf : Rule (-r) f) (hg : Rule r g) (hh : Tensorial H) :
    Tensorial (Pic.atom f g * H) := by
  induction hh with
  | @atom s u v hs hu hv =>
    have e : Pic.atom f g * Pic.atom u v = Pic.atom (f*u) (g*v) := by
      funext A B
      exact mul_mul_mul_comm (f A) (g B) (u A) (v B)
    rw [e]
    exact Tensorial.atom (hr.add hs) (by rw [neg_add]; exact hf.mul hu) (hg.mul hv)
  | add _ _ ha hb => rw [mul_add]; exact ha.add hb

theorem Tensorial.mul {F G : Two N} (hf : Tensorial F) (hg : Tensorial G) :
    Tensorial (F*G) := by
  induction hf with
  | atom hr a b => exact Tensorial.atom_mul hr a b hg
  | add _ _ ha hb => rw [add_mul]; exact ha.add hb

theorem Tensorial.product {ι : Type} (s : Finset ι) (F : ι → Two N)
    (h : ∀ i ∈ s, Tensorial (F i)) : Tensorial (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Tensorial.one
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

def different (T : Sheet N) : Prop := ¬ (T.val = 1 ∨ T.val = -1)

theorem some_vector {T : Sheet N} (ht : different T) :
    ∃ v : Column N, v ≠ 0 ∧ T.val *ᵥ v ≠ v ∧ T.val *ᵥ v ≠ -v := by
  by_contra! h
  apply ht
  apply eq_or_eq_neg_of_mulVec
  · intro v
    simpa only [mul_one] using mul_mulVec_eq_zero_iff v T.val 1 T.isUnit
  intro v _ hn
  rw [one_mulVec] at hn ⊢
  exact or_iff_not_imp_left.mpr (h v hn)

theorem separates {T : Sheet N} (ht : different T) :
    ∃ f g : Family N, Rule 2 f ∧ Rule 2 g ∧
      (∀ A, IsUnit A → ∀ z, f A z ≠ g A z) ∧
      ∀ A : Sheet N, f (A*T : Sheet N) = g A := by
  obtain ⟨v,hv,he,he'⟩ := some_vector ht
  let w := T.val *ᵥ v
  have hw : w ≠ 0 := ((mulVec_injective_of_isUnit T.isUnit).eq_iff' (mulVec_zero _)).not.mpr hv
  refine ⟨torsionForm v,torsionForm w,rule_of_mem (torsionForm_mem_arithmeticForms _),
    rule_of_mem (torsionForm_mem_arithmeticForms _),fun A hA z e => ?_,fun A =>
      QSeriesFunction.ext fun z => by
        rw [torsionForm_apply,torsionForm_apply,Units.val_mul,← mulVec_mulVec]⟩
  rw [torsionForm_apply,torsionForm_apply] at e
  have h0 := mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (by norm_num)
    (NeZero.ne (N:ℂ)))) e
  have hi := mulVec_injective_of_isUnit hA
  have hw' : A *ᵥ w ≠ 0 := (hi.eq_iff' (mulVec_zero _)).not.mpr hw
  have hv' : A *ᵥ v ≠ 0 := (hi.eq_iff' (mulVec_zero _)).not.mpr hv
  rcases (torsionValue_eq_iff hw' hv').mp h0.symm with eq | eq
  · exact he (hi eq)
  exact he' (hi (eq.trans (mulVec_neg v A).symm))

theorem local_factor {T : Sheet N} (ht : different T) :
    ∃ D : Two N, Tensorial D ∧ (∀ A B : Sheet N, B.val = A.val ∨ B.val = -A.val → D A B = 1) ∧
      ∀ A, D A (A*T) = 0 := by
  obtain ⟨f,g,hf,hg,hne,he⟩ := separates ht
  have hd : Rule 2 (f + -g) := hf.add hg.neg
  obtain ⟨u,hu,hinv⟩ := hd.inverse (by
    intro Y hy z
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr (hne Y hy z))
  have hzero : Rule 0 (u * -g) := by simpa using hu.mul hg.neg
  refine ⟨atom u f + atom (u * -g) 1,(Tensorial.atom (r := 2) (by decide) hu hf).add
    (Tensorial.atom (r := 0) (by decide) hzero rule_one),?_,?_⟩
  · intro A B hab
    have heq : f B = f A := by
      rcases hab with e|e
      · rw [e]
      rw [e,apply_neg_of_mem_forms hf.modular (by decide)]
    simp only [Pi.add_apply,atom,Pi.one_apply,Pi.neg_apply,Pi.mul_apply,mul_one,heq,← mul_add]
    rw [mul_comm]
    exact hinv A A.isUnit
  intro A
  simp only [Pi.add_apply,atom,Pi.mul_apply,Pi.neg_apply,Pi.one_apply,he,mul_one,
    mul_neg,add_neg_cancel]

def diagonal (N : ℕ) : Two N := fun A B =>
  if B.val = A.val ∨ B.val = -A.val then 1 else 0

theorem diagonal_tensorial : Tensorial (diagonal N) := by
  classical
  let s := univ.filter (different (N := N))
  choose! D hd he hz using fun T (h : T ∈ s) => local_factor (mem_filter.mp h).2
  have eq : diagonal N = ∏ T ∈ s, D T := by
    funext A B
    simp only [diagonal,Finset.prod_apply]
    split
    · rename_i h
      exact (prod_eq_one fun i hi => he i hi A B h).symm
    rename_i h
    let T := A⁻¹ * B
    have hT : B = A*T := by rw [show T=A⁻¹*B from rfl,mul_inv_cancel_left]
    have ht : T ∈ s := by
      refine mem_filter.mpr ⟨mem_univ _,fun e => h ?_⟩
      have v : B.val = A.val*T.val := (congrArg Units.val hT).trans (Units.val_mul A T)
      rcases e with e|e
      · exact Or.inl (by rw [v,e,mul_one])
      exact Or.inr (by rw [v,e,mul_neg_one])
    have ht0 : D T A B = 0 := by rw [hT]; exact hz T ht A
    exact (prod_eq_zero ht ht0).symm
  rw [eq]
  exact Tensorial.product s D hd

end
end HqqPT.Pic

end

-- Twists.Pic.Differential
section

/-!
A weight zero function gives a weight two form whose constant term is
zero, with no need to choose a basis of weakly holomorphic forms.
-/

namespace HqqPT.Pic
open Modular Modular.HqqCM LaurentSeries ModularForm UpperHalfPlane Derivative
open Real Function.Periodic
open scoped MatrixGroups LaurentSeries Manifold

noncomputable section

variable {N : ℕ} [NeZero N] {k l : ℤ} {F G : QSeriesFunction N}

def ScalarMod (k : ℤ) (F : QSeriesFunction N) : Prop :=
  ∀ (γ : SL(2,ℤ)) (z : ℍ), F (γ • z) = denom γ z ^ k * F z

theorem ScalarMod.mul (h : ScalarMod k F) (g : ScalarMod l G) : ScalarMod (k+l) (F*G) := by
  intro γ z
  simp only [map_mul,Pi.mul_apply,h γ z,g γ z,zpow_add₀ (denom_ne_zero γ z),mul_mul_mul_comm]

theorem ScalarMod.sub (h : ScalarMod k F) (g : ScalarMod k G) : ScalarMod k (F-G) := by
  intro γ z
  simp only [map_sub,Pi.sub_apply,h γ z,g γ z,mul_sub]

theorem ScalarMod.smul (h : ScalarMod k F) (a : ℂ) : ScalarMod k (a • F) := by
  intro γ z
  rw [map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,h γ z,mul_left_comm]

theorem ScalarMod.zero : ScalarMod k (0 : QSeriesFunction N) := fun _ _ => by simp

theorem ScalarMod.slash (h : ScalarMod k F) (γ : SL(2,ℤ)) :
    F.toFun ∣[k] γ = F.toFun := by
  funext z
  rw [SL_slash_apply,h γ z,zpow_neg,mul_right_comm,
    mul_inv_cancel₀ (zpow_ne_zero _ (denom_ne_zero γ z)),one_mul]

theorem ScalarMod.multiple (h : ScalarMod k F) {m : ℤ} (hm : ¬ (N:ℤ) ∣ m) :
    F.series.coeff m = 0 :=
  F.hasQExpansion.coeff_eq_zero_of_not_dvd (fun z => by
    have t := h ModularGroup.T z
    rw [ModularGroup.denom_apply] at t
    simpa [ModularGroup.T] using t) hm

theorem weight_two_zero (h : ScalarMod 2 F) (ho : (0:ℤ) ≤ F.series.orderTop) : F = 0 := by
  have bound : IsBoundedAtImInfty F.toFun := by
    obtain ⟨u,-,hu⟩ := F.hasQExpansion.exists_norm_le ho UpperHalfPlane.I
    exact isBoundedAtImInfty_iff.mpr ⟨‖F u‖,_,hu⟩
  let f : ModularForm 𝒮ℒ 2 :=
    { toFun := F.toFun
      slash_action_eq' := fun _ hg => by
        obtain ⟨γ,rfl⟩ := hg
        exact h.slash γ
      holo' := F.mdifferentiable
      bdd_at_cusps' := fun hc => by
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [h.slash]
        exact bound }
  have eq : f = 0 := rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero f
  apply QSeriesFunction.ext
  intro z
  change f z = _
  rw [eq,map_zero]
  rfl

def differential (F : QSeriesFunction N) : QSeriesFunction N :=
  ((hasQExpansion_single (N := N) 1 ((N:ℂ)⁻¹)).mul
    (hasQExpansion_eval (derivative_mem_convergent F.hasQExpansion.mem_convergent))).toQSeriesFunction

theorem differential_eq (F : QSeriesFunction N) :
    (differential F).toFun = normalizedDerivOfComplex F := by
  funext z
  have h : (N:ℂ) ≠ 0 := NeZero.ne _
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  change (N:ℂ)⁻¹ * qParam N z ^ (1:ℤ) * (derivative ℂ F.series).eval (qParam N z) = _
  rw [normalizedDerivOfComplex,(F.hasQExpansion.hasDerivAt z).deriv,zpow_one]
  field_simp

theorem differential_coeff (F : QSeriesFunction N) (m : ℤ) :
    (differential F).series.coeff m = (N:ℂ)⁻¹ * (m:ℂ) * F.series.coeff m := by
  change (HahnSeries.single (1:ℤ) ((N:ℂ)⁻¹) * derivative ℂ F.series).coeff m = _
  rw [HahnSeries.coeff_single_mul]
  simp [mul_assoc]

theorem ScalarMod.differential (h : ScalarMod 0 F) : ScalarMod 2 (Pic.differential F) := by
  intro γ z
  have e := normalizedDerivOfComplex_SL_slash (k := 0) (γ := γ) F.mdifferentiable
  rw [h.slash γ] at e
  have p := congrFun e z
  simp only [Pi.sub_apply,SL_slash_apply,Int.cast_zero,zero_mul,sub_zero,zero_add] at p
  rw [differential_eq,p]
  rw [mul_left_comm,← zpow_add₀ (denom_ne_zero γ z),add_neg_cancel,zpow_zero,mul_one]

end
end HqqPT.Pic

end

-- Twists.Pic.Residue
section

/-! Residue at infinity of a weakly holomorphic level-one differential.
Subtract derivatives of modular functions until every pole is gone. -/

namespace HqqPT.Pic
open Modular Modular.HqqCM LaurentSeries UpperHalfPlane
open scoped MatrixGroups LaurentSeries

noncomputable section

variable {N : ℕ} [NeZero N] {k : ℤ} {F G : QSeriesFunction N}

theorem monomial_modular (N : ℕ) [NeZero N] (a b : ℕ) (d : ℤ)
    (h : 4*a + 6*b + 12*d = k) : ScalarMod k (levelOneMonomial N a b d) := by
  subst k
  intro γ z
  exact levelOneMonomial_mem_forms (N := N) (ι := MatMod N) a b d γ 1 z

theorem at_order (a b : ℕ) (d : ℤ) (hk : 4*a+6*b+12*d=k) (m : ℤ)
    (hm : m ≤ N*d) (hd : (N:ℤ) ∣ m) :
    ∃ H : QSeriesFunction N, ScalarMod k H ∧ StartsWith H.series m 1 ∧
      ∀ σ : ℂ ≃+* ℂ, QSeriesFunction.IsConjugate H σ H := by
  obtain ⟨t,rfl⟩ := hd
  have ht := le_of_mul_le_mul_left hm (by exact_mod_cast NeZero.pos N : (0:ℤ)<N)
  let l := (d-t).toNat
  have hl : (l:ℤ) = d-t := Int.toNat_of_nonneg (sub_nonneg.mpr ht)
  refine ⟨levelOneMonomial N (a+3*l) b t,monomial_modular _ _ _ _ ?_,
    startsWith_levelOneMonomial _ _ _ _,fun _ => mapRingHom_levelOneMonomial ..⟩
  push_cast
  omega

theorem diff_leading {m : ℤ} (h : StartsWith F.series m 1) :
    StartsWith (differential F).series m ((N:ℂ)⁻¹ * m) := by
  refine ⟨le_orderTop_iff.mpr fun j hj => ?_,?_⟩
  · rw [differential_coeff,h.eq_zero j hj,mul_zero]
  rw [differential_coeff,h.coeff_eq,mul_one]

theorem remove_term (h : ScalarMod 2 F) (m : ℤ) (hm : m < 0) :
    ∃ H : QSeriesFunction N, ScalarMod 2 H ∧
      StartsWith H.series m (F.series.coeff m) ∧ H.series.coeff 0 = 0 := by
  by_cases hd : (N:ℤ) ∣ m
  · obtain ⟨A,hA,ha,-⟩ := at_order 0 0 0 (k := 0) (by norm_num) m (by simpa using hm.le) hd
    have hn : (N:ℂ)⁻¹ * (m:ℂ) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (NeZero.ne _)) (Int.cast_ne_zero.mpr hm.ne)
    let c := F.series.coeff m / ((N:ℂ)⁻¹ * (m:ℂ))
    refine ⟨_,hA.differential.smul c,?_,?_⟩
    · rw [QSeriesFunction.series_smul]
      simpa only [c,div_mul_cancel₀ _ hn] using (diff_leading ha).smul c
    simp [QSeriesFunction.series_smul,differential_coeff]
  refine ⟨0,ScalarMod.zero,?_,by simp⟩
  rw [h.multiple hd]
  exact ⟨by simp,by simp⟩

theorem ScalarMod.residue (h : ScalarMod 2 F) : F.series.coeff 0 = 0 := by
  obtain ⟨A,hA⟩ := exists_neg_le_orderTop F.series
  induction A generalizing F with
  | zero =>
    have he := weight_two_zero h (by simpa using hA)
    simp [he]
  | succ A ih =>
    obtain ⟨G,hG,hg,hg'⟩ := remove_term h (-(A.succ:ℤ)) (by omega)
    have ord : (-(A:ℤ)) ≤ (F-G).series.orderTop := by
      rw [map_sub]
      exact StartsWith.le_orderTop_sub ⟨hA,rfl⟩ hg
        (by change -(A:ℤ) ≤ -(A.succ:ℤ)+1; omega)
    simpa [hg'] using ih (h.sub hG) ord

end
end HqqPT.Pic

end

-- Twists.Pic.ScalarDuality
section

/-! Formal Laurent series duality on the scalar modular curve. -/
namespace HqqPT.Pic
open Modular Modular.HqqCM LaurentSeries
open scoped LaurentSeries

noncomputable section

variable {N : ℕ} [NeZero N] {k : ℤ} {φ : ℂ⸨X⸩}

structure Compatible (N : ℕ) [NeZero N] (k : ℤ) (φ : ℂ⸨X⸩) : Prop where
  multiple : ∀ m : ℤ, ¬(N:ℤ) ∣ m → φ.coeff m = 0
  orthogonal : ∀ G : QSeriesFunction N, ScalarMod (2-k) G → (φ*G.series).coeff 0 = 0

theorem ScalarMod.compatible {F : QSeriesFunction N} (h : ScalarMod k F) :
    Compatible N k F.series := by
  refine ⟨fun _ hn => h.multiple hn,fun G hg => ?_⟩
  have hw : ScalarMod 2 (F*G) := by simpa using h.mul hg
  rw [← map_mul,hw.residue]

theorem Compatible.sub (h : Compatible N k φ) {F : QSeriesFunction N} (hf : ScalarMod k F) :
    Compatible N k (φ-F.series) := by
  constructor
  · intro m hm
    rw [HahnSeries.coeff_sub,h.multiple m hm,hf.multiple hm,sub_zero]
  intro G hg
  rw [sub_mul,HahnSeries.coeff_sub,h.orthogonal G hg,hf.compatible.orthogonal G hg,sub_zero]

theorem complementary (hk : Even k) :
    ∃ (a b a' b' : ℕ) (d : ℤ),
      4*a+6*b+12*d=k ∧ 4*a'+6*b'+12*(-1-d)=2-k := by
  obtain ⟨q,h⟩ := hk
  let b := (q % 2).toNat
  let t := (q-3*b)/2
  let a := (t % 3).toNat
  refine ⟨a,b,2-a,1-b,t/3,?_⟩
  dsimp only [a,t,b]
  omega

theorem Compatible.beyond (h : Compatible N k φ) (a' b' : ℕ) (d : ℤ)
    (hk : 4*a'+6*b'+12*(-1-d)=2-k)
    (ho : ((N:ℤ)*d + 1) ≤ φ.orderTop) : φ = 0 := by
  by_contra hn
  have hd : (N:ℤ) ∣ φ.order := by
    by_contra hne
    exact hn (HahnSeries.coeff_order_eq_zero.mp (h.multiple _ hne))
  have he : (N:ℤ)*d + 1 ≤ φ.order := by
    exact (HahnSeries.le_order_iff_forall hn).mpr (le_orderTop_iff.mp ho)
  have hle : -φ.order ≤ (N:ℤ)*(-1-d) := by
    obtain ⟨m,hm⟩ := hd
    have hd' : d < m := lt_of_mul_lt_mul_left (by omega : (N:ℤ)*d < N*m)
      (Int.natCast_nonneg N)
    rw [hm,← mul_neg]
    exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg N)
  obtain ⟨H,hH,lead,-⟩ := at_order a' b' _ hk (-φ.order) hle (dvd_neg.mpr hd)
  have e := ((startsWith_order φ).mul lead).coeff_eq
  rw [add_neg_cancel,mul_one,h.orthogonal H hH] at e
  exact hn (HahnSeries.coeff_order_eq_zero.mp e.symm)

theorem Compatible.synthesis (h : Compatible N k φ) (hk : Even k) (σ : ℂ ≃+* ℂ) :
    ∃ F : QSeriesFunction N, ScalarMod k F ∧ mapRingHom (σ : ℂ →+* ℂ) φ = F.series := by
  obtain ⟨a,b,a',b',d,ha,hb⟩ := complementary hk
  obtain ⟨r,hr⟩ := exists_neg_le_orderTop φ
  suffices ∀ n : ℕ, ∀ ψ : ℂ⸨X⸩, Compatible N k ψ → ((N:ℤ)*d+1-n) ≤ ψ.orderTop →
      ∃ F : QSeriesFunction N, ScalarMod k F ∧ mapRingHom (σ : ℂ →+* ℂ) ψ = F.series by
    exact this ((N*d+1+r : ℤ).toNat) φ h (le_orderTop_mono hr (by
      change (N:ℤ)*d + 1 - ((N*d+1+r : ℤ).toNat:ℤ) ≤ -(r:ℤ)
      omega))
  intro n
  induction n with
  | zero =>
    intro ψ hp e
    rw [hp.beyond a' b' d hb (by simpa using e)]
    exact ⟨0,ScalarMod.zero,by simp⟩
  | succ n ih =>
    intro ψ hp e
    let m := (N:ℤ)*d+1-n.succ
    have he : m ≤ ψ.orderTop := e
    by_cases hd : (N:ℤ) ∣ m
    · obtain ⟨H,hH,lead,hfix⟩ := at_order a b d ha m (by unfold m; omega) hd
      let c := ψ.coeff m
      let K := c • H
      have st : StartsWith K.series m c := by
        simpa [K] using lead.smul c
      obtain ⟨F,hF,hf⟩ := ih (ψ-K.series) (hp.sub (hH.smul c))
        (StartsWith.le_orderTop_sub ⟨he,rfl⟩ st (by
          change (N:ℤ)*d + 1 - (n:ℤ) ≤ (N:ℤ)*d + 1 - (n.succ:ℤ) + 1
          omega))
      refine ⟨F - - (σ c • H),hF.sub ?_,?_⟩
      · rw [← neg_smul]
        exact hH.smul _
      have eq : mapRingHom (σ : ℂ →+* ℂ) K.series = (σ c • H).series := by
        have fx := hfix σ
        unfold QSeriesFunction.IsConjugate at fx
        simp only [K,QSeriesFunction.series_smul,smul_eq_algebraMap_mul,map_mul,
          mapRingHom_algebraMap,fx]
        rfl
      rw [map_sub,eq] at hf
      rw [sub_neg_eq_add,map_add,← hf,sub_add_cancel]
    have inc := startsWith_zero_iff.mp
      (show StartsWith ψ m 0 from ⟨he,hp.multiple m hd⟩)
    exact ih ψ hp (le_orderTop_mono inc (by
      change (N:ℤ)*d + 1 - (n:ℤ) ≤ (N:ℤ)*d + 1 - (n.succ:ℤ) + 1
      omega))

theorem Compatible.realize (h : Compatible N k φ) (hk : Even k) :
    ∃ F : QSeriesFunction N, ScalarMod k F ∧ φ = F.series := by
  obtain ⟨F,hF,hf⟩ := h.synthesis hk (RingEquiv.refl ℂ)
  exact ⟨F,hF,by ext m; exact congrArg (fun x : ℂ⸨X⸩ => x.coeff m) hf⟩

end
end HqqPT.Pic

end

-- Twists.Pic.Traces
section

/-!
From scalar trace identities to a form on the full set of sheets.
This also gives an elementary q-expansion principle over the rationals.
-/

namespace HqqPT.Pic
open Theta Modular Modular.HqqCM Matrix Finset LaurentSeries SetLike
open scoped LaurentSeries MatrixGroups

noncomputable section

abbrev Formal (N : ℕ) := Sheet N → ℂ⸨X⸩

variable {N : ℕ} [NeZero N] {k l : ℤ} {x : Formal N} {f g : Family N}

def paired (x : Formal N) (g : Family N) : ℂ⸨X⸩ :=
  ∑ B : Sheet N, (g B).series * x B

def traceTest (k : ℤ) (x : Formal N) : Prop :=
  ∀ {r : ℤ}, Even r → ∀ {g : Family N}, Rule r g →
    ∃ H : QSeriesFunction N, ScalarMod (k+r) H ∧ paired x g = H.series

def aggregate (f : Family N) := ∑ B : Sheet N, f B

theorem aggregate_modular (h : f ∈ forms N (MatMod N) k) : ScalarMod k (aggregate f) := by
  intro γ z
  simp only [aggregate,map_sum,Finset.sum_apply,mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft (sheetSL N γ))]
  refine sum_congr rfl fun B _ => ?_
  exact apply_smul_of_mem_forms h γ B z

theorem aggregate_product (f g : Family N) :
    (aggregate (g*f)).series = paired (fun B => (f B).series) g := by
  simp only [aggregate,paired,map_sum,Pi.mul_apply,map_mul]

theorem traceTest.action (ht : traceTest k x) {A : Two N} (ha : Tensorial A) :
    ∃ f ∈ forms N (MatMod N) k, ∀ C : Sheet N,
      (f C).series = ∑ B : Sheet N, (A C B).series * x B := by
  induction ha with
  | @atom r u v hr hu hv =>
    obtain ⟨H,hH,he⟩ := ht hr hv
    have hconstant : (fun _ => H) ∈ forms N (MatMod N) (k+r) := fun γ _ z => hH γ z
    refine ⟨u * (fun _ => H),?_,fun C => ?_⟩
    · have e := mul_mem_graded hu.modular hconstant
      rwa [show -r+(k+r)=k by ring] at e
    simp only [Pi.mul_apply,map_mul,← he,paired,mul_sum,atom,mul_assoc]
  | add _ _ h h' =>
    obtain ⟨f,hf,e⟩ := h
    obtain ⟨g,hg,d⟩ := h'
    exact ⟨f+g,add_mem hf hg,fun C => by
      simp only [Pi.add_apply,map_add,e,d,add_mul,sum_add_distrib]⟩

theorem pair_count (x : Formal N) (even : ∀ B : Sheet N, x (-B) = x B) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ A : Sheet N,
      (∑ B : Sheet N, (diagonal N A B).series * x B) = c • x A := by
  classical
  have point (A B : Sheet N) :
      (diagonal N A B).series * x B = if B = A ∨ B = -A then x B else 0 := by
    have he : B.val = A.val ∨ B.val = -A.val ↔ B = A ∨ B = -A :=
      or_congr Units.ext_iff.symm (show B.val = (-A).val ↔ B = -A from Units.ext_iff.symm)
    unfold diagonal
    split
    · rename_i h
      rw [map_one,one_mul,if_pos (he.mp h)]
    rename_i h
    rw [map_zero,zero_mul,if_neg (mt he.mpr h)]
  simp_rw [point]
  by_cases h : (-1 : MatMod N) = 1
  · have hn (A : Sheet N) : -A = A := by
      apply Units.ext
      change -A.val = A.val
      rw [← neg_one_mul A.val,h,one_mul]
    exact ⟨1,one_ne_zero,fun A => by simp [hn]⟩
  have hn (A : Sheet N) : -A ≠ A := by
    intro e
    have he := congrArg Units.val e
    change -A.val = A.val at he
    apply h
    exact A.isUnit.mul_left_inj.mp (by simpa only [neg_one_mul,one_mul] using he)
  refine ⟨2,by norm_num,fun A => ?_⟩
  have split (B : Sheet N) :
      (if B = A ∨ B = -A then x B else 0) =
        (if B = A then x B else 0) + (if B = -A then x B else 0) := by
    by_cases hb : B = A
    · simp [hb,(hn A).symm]
    simp [hb]
  simp only [split,sum_add_distrib]
  rw [show (2:ℂ) = 1+1 by norm_num,LaurentSeries.smul_eq_algebraMap_mul,map_add,map_one,add_mul,one_mul]
  simp [even]

theorem traceTest.form (ht : traceTest k x) (he : ∀ B : Sheet N, x (-B) = x B) :
    ∃ f ∈ forms N (MatMod N) k, ∀ B : Sheet N, (f B).series = x B := by
  obtain ⟨g,hg,h⟩ := ht.action diagonal_tensorial
  obtain ⟨c,hc,e⟩ := pair_count x he
  exact ⟨c⁻¹ • g,Submodule.smul_mem _ _ hg,fun B => by
    rw [Pi.smul_apply,QSeriesFunction.series_smul,h,e,inv_smul_smul₀ hc]⟩

def limited (f : Family N) (A : MatMod N) : QSeriesFunction N := by
  classical
  exact if IsUnit A then f A else 0

theorem limited_positive (h : f ∈ forms N (MatMod N) 2)
    (v : ∀ B : Sheet N, (1:ℤ) ≤ (f B).series.orderTop) : limited f ∈ positive N := by
  classical
  constructor
  · intro γ A z
    change limited f (reduce N γ * A) (γ • z) = _
    by_cases he : IsUnit A
    · simpa only [limited,ite_eq_left ((isUnit_reduce N γ).mul he),ite_eq_left he]
        using apply_smul_of_mem_forms h γ A z
    simp [limited,he,mt (isUnit_reduce N γ).mul_left_iff.mp he]
  intro A
  unfold limited
  split
  · rename_i hA
    exact v hA.unit
  simp

theorem traceTest.positive_form (ht : traceTest 2 x) (he : ∀ B : Sheet N, x (-B) = x B)
    (v : ∀ B : Sheet N, (1:ℤ) ≤ (x B).orderTop) :
    ∃ g : positive N, ∀ B : Sheet N, (g.val B).series = x B := by
  obtain ⟨f,hf,e⟩ := ht.form he
  refine ⟨⟨limited f,limited_positive hf (fun B => by rw [e]; exact v B)⟩,fun B => ?_⟩
  change (limited f B).series = x B
  unfold limited
  rw [ite_eq_left B.isUnit,e]

end
end HqqPT.Pic

end

-- Twists.Pic.Descent
section

/-! Galois conjugation of holomorphic weight-two differentials.
The coefficient map on the scalar trace is exactly the one on level-one
Laurent series, since the cyclotomic change permutes the sheets. -/

namespace HqqPT.Pic
open Theta Modular Modular.HqqCM Matrix Finset LaurentSeries SetLike
open scoped LaurentSeries MatrixGroups

noncomputable section

variable {N : ℕ} [NeZero N] {r : ℤ} {b : Family N}

def movedSeries (σ : ℂ ≃+* ℂ) (f : positive N) : Formal N := fun A =>
  mapRingHom (σ : ℂ →+* ℂ)
    (f.val ((cyclo N σ)⁻¹ * A : Sheet N)).series

theorem movedSeries_change (σ : ℂ ≃+* ℂ) (f : positive N) (A : Sheet N) :
    movedSeries σ f (cyclo N σ * A) =
    mapRingHom (σ : ℂ →+* ℂ) (f.val A).series := by
  rw [movedSeries,inv_mul_cancel_left]

theorem paired_moved (σ : ℂ ≃+* ℂ) (f : positive N) (hb : Rule r b) :
    paired (movedSeries σ f) b =
      mapRingHom (σ : ℂ →+* ℂ) (aggregate (b*f.val)).series := by
  rw [aggregate_product,paired,paired,map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (cyclo N σ)).symm _ _ ?_
  intro B
  obtain ⟨A,rfl⟩ := (Equiv.mulLeft (cyclo N σ)).surjective B
  rw [Equiv.symm_apply_apply]
  change (b (cyclo N σ * A : Sheet N)).series * movedSeries σ f (cyclo N σ * A) = _
  rw [movedSeries_change,map_mul]
  have he := hb.conjugate σ A.val
  unfold QSeriesFunction.IsConjugate at he
  rw [he]
  rfl

theorem traceTest_moved (σ : ℂ ≃+* ℂ) (f : positive N) :
    traceTest 2 (movedSeries σ f) := by
  intro r hr b hb
  rw [paired_moved σ f hb,add_comm]
  have h := aggregate_modular (mul_mem_graded hb.modular f.prop.1)
  exact h.compatible.synthesis (hr.add (by decide)) σ

theorem moved_even (σ : ℂ ≃+* ℂ) (f : positive N) (A : Sheet N) :
    movedSeries σ f (-A) = movedSeries σ f A := by
  unfold movedSeries
  rw [mul_neg]
  change mapRingHom (σ : ℂ →+* ℂ)
    (f.val (-((cyclo N σ)⁻¹ * A : Sheet N).val)).series = _
  rw [apply_neg_of_mem_forms f.prop.1 (by decide)]

theorem moved_positive (σ : ℂ ≃+* ℂ) (f : positive N) (A : Sheet N) :
    (1:ℤ) ≤ (movedSeries σ f A).orderTop := by
  apply le_orderTop_iff.mpr
  intro j hj
  rw [movedSeries,coeff_mapRingHom,le_orderTop_iff.mp (f.prop.2 _) j hj,map_zero]

theorem descent : Descent N := by
  intro σ f
  obtain ⟨g,hg⟩ := traceTest.positive_form (traceTest_moved σ f)
    (moved_even σ f) (moved_positive σ f)
  refine ⟨g,fun B j => ?_⟩
  rw [hg,movedSeries_change]
  rfl

theorem form_of_test {z : Table N} (hz : certifies (allTests N) z) (w : Weight N) :
    realizes z (both w) :=
  kernel_form descent hz w

end
end HqqPT.Pic

end

-- Twists.Pic.Compute
section

/-! A finite-pole residue formula from the leading coefficient of Dj. -/

namespace HqqPT.Pic
open Modular Modular.HqqCM LaurentSeries UpperHalfPlane
open scoped LaurentSeries MatrixGroups

noncomputable section
variable {N : ℕ} [NeZero N] {F G : QSeriesFunction N}

def linearFactor (N : ℕ) [NeZero N] (c : ℂ) : ℂ⸨X⸩ :=
  (jFunction N - algebraMap ℂ (QSeriesFunction N) c).series

theorem linear_factor_ne (N : ℕ) [NeZero N] (c : ℂ) : linearFactor N c ≠ 0 :=
  (startsWith_jFunction_sub N c).ne_zero one_ne_zero

theorem j_modular (N : ℕ) [NeZero N] : ScalarMod 0 (jFunction N) :=
  monomial_modular N 3 0 (-1) (by norm_num)

theorem dj_leading (N : ℕ) [NeZero N] :
    StartsWith (differential (jFunction N)).series (-(N:ℤ)) (-1) := by
  have h := diff_leading (startsWith_jFunction N)
  simpa [NeZero.ne (N:ℂ)] using h

def finiteCT {N : ℕ} [NeZero N] (c : ℂ) (φ : ℂ⸨X⸩) : ℂ := (φ / linearFactor N c).coeff 0

theorem finiteCT_dj (N : ℕ) [NeZero N] (c : ℂ) :
    finiteCT (N := N) c (differential (jFunction N)).series = -1 := by
  have h := dj_leading N
  have e := startsWith_jFunction_sub N c
  have v := e.inv one_ne_zero
  have z := (h.mul v).coeff_eq
  simpa [finiteCT,linearFactor,div_eq_mul_inv] using z

theorem finiteCT_step (c : ℂ) (hf : ScalarMod 2 F) :
    finiteCT (N := N) c (F * jFunction N).series =
      c * finiteCT (N := N) c F.series := by
  have e : (F * jFunction N).series / linearFactor N c =
      F.series + c • (F.series / linearFactor N c) := by
    rw [LaurentSeries.smul_eq_algebraMap_mul,← mul_div_assoc,
      div_eq_iff (linear_factor_ne N c),add_mul,
      div_mul_cancel₀ _ (linear_factor_ne N c),map_mul]
    simp only [linearFactor,map_sub,QSeriesFunction.series_algebraMap,algebraMap_eq_hahnSeriesC,
      show algebraMap ℂ ℂ c = c from rfl]
    ring
  rw [finiteCT,finiteCT,e,HahnSeries.coeff_add,hf.residue,zero_add,HahnSeries.coeff_smul,
    smul_eq_mul]

def resolver (N : ℕ) [NeZero N] (n : ℕ) : QSeriesFunction N :=
  differential (jFunction N) * jFunction N ^ n

theorem resolver_step (N : ℕ) [NeZero N] (n : ℕ) :
    resolver N (n+1) = resolver N n * jFunction N := by
  simp only [resolver,pow_succ,mul_assoc]

theorem resolver_modular (N : ℕ) [NeZero N] (n : ℕ) : ScalarMod 2 (resolver N n) := by
  induction n with
  | zero => simpa [resolver] using (j_modular N).differential
  | succ n ih => rw [resolver_step]; exact ih.mul (j_modular N)

theorem resolver_lead (N : ℕ) [NeZero N] (n : ℕ) :
    StartsWith (resolver N n).series (-((n+1:ℕ):ℤ)*N) (-1) := by
  rw [resolver,map_mul,map_pow]
  have lead := (dj_leading N).mul ((startsWith_jFunction N).pow n)
  rw [one_pow,mul_one,show -(N:ℤ)+(n:ℤ) * -(N:ℤ) = -((n+1:ℕ):ℤ)*N by push_cast; ring] at lead
  exact lead

def ResidueAt (z : ℍ) (F : QSeriesFunction N) : Prop :=
  finiteCT (N := N) (jInvariant z) F.series * differential (jFunction N) z + F z = 0

theorem resolver_residue (N : ℕ) [NeZero N] (n : ℕ) (z : ℍ) : ResidueAt z (resolver N n) := by
  induction n with
  | zero =>
    unfold ResidueAt resolver
    rw [pow_zero,mul_one,finiteCT_dj]
    ring
  | succ n ih =>
    unfold ResidueAt at ih ⊢
    rw [resolver_step,finiteCT_step _ (resolver_modular N n),map_mul,Pi.mul_apply,coe_jFunction]
    linear_combination jInvariant z * ih

theorem ResidueAt.smul {z : ℍ} (h : ResidueAt z F) (c : ℂ) : ResidueAt z (c • F) := by
  unfold ResidueAt finiteCT at h ⊢
  have aux (φ ψ : ℂ⸨X⸩) : (c • φ) / ψ = c • (φ/ψ) := by
    rw [LaurentSeries.smul_eq_algebraMap_mul,LaurentSeries.smul_eq_algebraMap_mul,mul_div_assoc]
  rw [QSeriesFunction.series_smul,aux,HahnSeries.coeff_smul,smul_eq_mul,map_smul,
    Pi.smul_apply,smul_eq_mul, mul_assoc,← mul_add,h,mul_zero]

theorem residue_at (h : ScalarMod 2 F) (z : ℍ) : ResidueAt z F := by
  obtain ⟨A,ho⟩ := exists_neg_le_orderTop F.series
  induction A generalizing F with
  | zero =>
    rw [weight_two_zero h (by simpa using ho)]
    simp [ResidueAt,finiteCT]
  | succ A ih =>
    by_cases hd : N ∣ A.succ
    · let n := A.succ/N
      have eq : n*N = A.succ := Nat.div_mul_cancel hd
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by
        intro e; rw [e,zero_mul] at eq; omega)
      let c := -(F.series.coeff (-(A.succ:ℤ)))
      let G := c • resolver N m
      have hg : ScalarMod 2 G := (resolver_modular N m).smul c
      have hg' : ResidueAt z G := (resolver_residue N m z).smul c
      have lead : StartsWith G.series (-(A.succ:ℤ)) (F.series.coeff (-(A.succ:ℤ))) := by
        have hmn : -((m+1:ℕ):ℤ)*N = -(A.succ:ℤ) := by
          rw [hm] at eq
          rw [neg_mul]
          exact congrArg Neg.neg (by exact_mod_cast eq)
        have l := (resolver_lead N m).smul c
        rw [hmn] at l
        simpa [G,c] using l
      have low : (-(A:ℤ)) ≤ (F-G).series.orderTop := by
        rw [map_sub]
        exact StartsWith.le_orderTop_sub ⟨ho,rfl⟩ lead
          (by change -(A:ℤ) ≤ -(A.succ:ℤ)+1; omega)
      have hfg := ih (h.sub hg) low
      unfold ResidueAt finiteCT at hfg hg' ⊢
      rw [map_sub,sub_div,HahnSeries.coeff_sub,map_sub,Pi.sub_apply] at hfg
      linear_combination hfg + hg'
    have hz := h.multiple (m := -(A.succ:ℤ)) (dvd_neg.not.mpr (by exact_mod_cast hd))
    have inc : (-(A:ℤ)) ≤ F.series.orderTop := by
      refine le_orderTop_iff.mpr fun m hm => ?_
      change m < -(A:ℤ) at hm
      by_cases he : m = -(A.succ:ℤ)
      · rwa [he]
      exact le_orderTop_iff.mp ho m (by omega)
    exact ih h inc

end
end HqqPT.Pic

end

-- Twists.Pic.Parts
section

/-! Algebraic dual of the space of principal parts at finitely many cusps.
The functional may have infinite support in the coefficient index. -/

namespace HqqPT.Pic
open LaurentSeries Finset
open scoped LaurentSeries Classical

noncomputable section

abbrev FamilySeries (ι : Type) := ι → ℂ⸨X⸩

variable {ι : Type} [Fintype ι]

def clean (ι : Type) : Submodule ℂ (FamilySeries ι) :=
  { carrier := {x | ∀ i, (0:ℤ) ≤ (x i).orderTop}
    zero_mem' := fun i => by simp, add_mem' := fun hx hy i => le_orderTop_add (hx i) (hy i)
    smul_mem' := fun c _ hx i => le_orderTop_smul (hx i) c }

def pairSeries (x y : FamilySeries ι) : ℂ⸨X⸩ := ∑ i, x i * y i

def coefficientPair (y : FamilySeries ι) : FamilySeries ι →ₗ[ℂ] ℂ where
  toFun x := (pairSeries x y).coeff 0
  map_add' x z := by
    simp only [pairSeries,Pi.add_apply,add_mul,sum_add_distrib,HahnSeries.coeff_add]
  map_smul' c x := by
    have mul (a b : ℂ⸨X⸩) : (c • a) * b = c • (a*b) := by
      rw [LaurentSeries.smul_eq_algebraMap_mul,LaurentSeries.smul_eq_algebraMap_mul,mul_assoc]
    simp only [pairSeries,Pi.smul_apply,mul,← Finset.smul_sum,
      HahnSeries.coeff_smul,RingHom.id_apply]

theorem coefficientPair_zero {y : FamilySeries ι}
    (h : ∀ i, (1:ℤ) ≤ (y i).orderTop)
    {x : FamilySeries ι} (hx : x ∈ clean ι) : coefficientPair y x = 0 := by
  change (∑ i, x i * y i).coeff 0 = 0
  rw [HahnSeries.coeff_sum]
  exact sum_eq_zero fun i _ => le_orderTop_iff.mp
    (le_orderTop_mul (hx i) (h i) (n := 1)) 0 (by decide)

def principalPart (i : ι) (j : ℤ) : FamilySeries ι := fun k =>
  if i=k then HahnSeries.single j 1 else 0

theorem principalPart_clean (i : ι) {m : ℤ} (hm : 0 ≤ m) :
    principalPart i m ∈ clean ι := by
  intro j
  unfold principalPart
  split
  · exact (startsWith_single _ _).le_orderTop hm
  simp

def dualSeries (L : Module.Dual ℂ (FamilySeries ι)) : FamilySeries ι :=
  fun i => HahnSeries.ofPowerSeries ℤ ℂ
    (PowerSeries.mk fun n => L (principalPart i (-(n:ℤ))))

variable {L : Module.Dual ℂ (FamilySeries ι)}

theorem dualSeries_coeff (hl : clean ι ≤ LinearMap.ker L) (i : ι) (j : ℤ) :
    (dualSeries L i).coeff j = L (principalPart i (-j)) := by
  rw [dualSeries,PowerSeries.coeff_coe]
  split
  · exact (LinearMap.mem_ker.mp (hl (principalPart_clean i (by omega)))).symm
  rw [PowerSeries.coeff_mk,Int.natCast_natAbs,abs_of_nonneg (by omega)]

theorem dualSeries_positive (hl : clean ι ≤ LinearMap.ker L) (i : ι) :
    (1:ℤ) ≤ (dualSeries L i).orderTop := by
  rw [le_orderTop_iff]
  intro j hj
  rw [dualSeries_coeff hl]
  exact hl (principalPart_clean i (by omega))

theorem coefficientPair_atom (hl : clean ι ≤ LinearMap.ker L) (i : ι) (j : ℤ) :
    coefficientPair (dualSeries L) (principalPart i j) = L (principalPart i j) := by
  change (pairSeries _ _).coeff 0 = _
  simp [pairSeries,principalPart,ite_mul,HahnSeries.coeff_single_mul,dualSeries_coeff hl]

theorem functional_zero (hl : clean ι ≤ LinearMap.ker L)
    (ha : ∀ i j, L (principalPart i j) = 0) (x : FamilySeries ι) : L x = 0 := by
  obtain ⟨n,ho⟩ := exists_neg_le_orderTop_of_finite x
  induction n generalizing x with
  | zero => exact hl (show x ∈ clean ι from fun i => by simpa using ho i)
  | succ n ih =>
    let m : ℤ := -(n.succ : ℤ)
    let p := ∑ i, ((x i).coeff m) • principalPart i m
    have he (i) : p i = HahnSeries.single m ((x i).coeff m) := by
      simp [p,Finset.sum_apply,Pi.smul_apply,principalPart,smul_ite]
      ext j
      simp [HahnSeries.coeff_single]
    have hu : L p = 0 := by simp [p,ha]
    have hn (i) : (-(n:ℤ)) ≤ ((x-p) i).orderTop := by
      rw [Pi.sub_apply,he]
      exact StartsWith.le_orderTop_sub ⟨ho i,rfl⟩ (startsWith_single ..)
        (by change -(n:ℤ) ≤ -(n.succ:ℤ)+1; omega)
    simpa [hu] using ih (x-p) hn

theorem expansion_of_functional (hl : clean ι ≤ LinearMap.ker L) (x : FamilySeries ι) :
    (pairSeries x (dualSeries L)).coeff 0 = L x := by
  have h : clean ι ≤ LinearMap.ker (coefficientPair (dualSeries L) - L) := by
    intro y hy
    rw [LinearMap.mem_ker,LinearMap.sub_apply,coefficientPair_zero (dualSeries_positive hl) hy,
      LinearMap.mem_ker.mp (hl hy),sub_zero]
  exact sub_eq_zero.mp (functional_zero h
    (fun i j => sub_eq_zero.mpr (coefficientPair_atom hl i j)) x)

end
end HqqPT.Pic

end

-- Twists.Pic.Average
section

/-! Symmetrizing a formal principal-parts functional under −1 and T. -/

namespace HqqPT.Pic
open Theta Modular Modular.HqqCM LaurentSeries Finset
open Matrix.SpecialLinearGroup (hqq_translation)
open ZMod (stdAddChar)
open scoped LaurentSeries MatrixGroups

noncomputable section

variable {N : ℕ} [NeZero N]

def indexT (b : ZMod N) : (MatMod N)ˣ :=
  ((Matrix.isUnit_iff_isUnit_det (hqq_translation b).val).mpr
    (by rw [(hqq_translation b).property]; exact isUnit_one)).unit

def phase (b : ZMod N) : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩ :=
  LaurentSeries.rescale (stdAddChar.val_isUnit b).unit

theorem phase_coeff (b : ZMod N) (φ : ℂ⸨X⸩) (m : ℤ) :
    (phase b φ).coeff m = stdAddChar (b * m : ZMod N) * φ.coeff m := by
  change (↑((stdAddChar.val_isUnit b).unit ^ m) : ℂ) * φ.coeff m = _
  simp [← AddChar.map_zsmul_eq_zpow,mul_comm]

structure AtCusp (x : FamilySeries (MatMod N)ˣ) : Prop where
  even : ∀ A, x (-A) = x A
  period : ∀ b : ZMod N, ∀ A, phase b (x (indexT b * A)) = x A

def seriesOn (f : Family N) : FamilySeries (MatMod N)ˣ := fun A => (f A).series

theorem atCusp_forms {f : Family N} {k : ℤ} (hf : f ∈ forms N (MatMod N) k) (hk : Even k) :
    AtCusp (seriesOn f) where
  even A := by
    change (f (-A.val)).series = _
    rw [apply_neg_of_mem_forms hf hk]; rfl
  period b A := by
    ext m
    rw [phase_coeff]
    exact (coeff_series_eq_stdAddChar_mul hf b A.val m).symm

variable {x y : FamilySeries (MatMod N)ˣ}

theorem AtCusp.mul (hx : AtCusp x) (hy : AtCusp y) : AtCusp (x*y) where
  even A := by simp only [Pi.mul_apply,hx.even,hy.even]
  period b A := by simp only [Pi.mul_apply,map_mul,hx.period,hy.period]

theorem AtCusp.inverse (hx : AtCusp x) : AtCusp (x⁻¹) where
  even A := by simp only [Pi.inv_apply,hx.even]
  period b A := by simp only [Pi.inv_apply,map_inv₀,hx.period]

def reflectSum (y : FamilySeries (MatMod N)ˣ) : FamilySeries (MatMod N)ˣ :=
  fun A => y A + y (-A)

def average (y : FamilySeries (MatMod N)ˣ) : FamilySeries (MatMod N)ˣ :=
  fun A => ∑ b : ZMod N, phase b (reflectSum y (indexT b * A))

theorem average_even (y : FamilySeries (MatMod N)ˣ) (A : (MatMod N)ˣ) :
    average y (-A) = average y A := by
  unfold average
  refine sum_congr rfl fun b _ => ?_
  simp only [mul_neg,reflectSum,neg_neg,add_comm]

theorem average_positive (hy : ∀ A, (1:ℤ) ≤ (y A).orderTop) (B : (MatMod N)ˣ) :
    (1:ℤ) ≤ (average y B).orderTop := by
  refine le_orderTop_iff.mpr fun j hj => ?_
  have h0 (A) := le_orderTop_iff.mp (hy A) j hj
  simp [average,HahnSeries.coeff_sum,phase_coeff,reflectSum,h0]

theorem pair_reflect (hx : AtCusp x) (y : FamilySeries (MatMod N)ˣ) :
    pairSeries x (reflectSum y) = pairSeries x y + pairSeries x y := by
  simp only [pairSeries,reflectSum,mul_add,sum_add_distrib]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun A => by
    rw [show (Equiv.neg _) A = -A from rfl,hx.even]

theorem pair_phase (hx : AtCusp x) (y : FamilySeries (MatMod N)ˣ) (b : ZMod N) :
    (∑ A, x A * phase b (y (indexT b * A))) = phase b (pairSeries x y) := by
  rw [pairSeries,map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (indexT b)) _ _ fun A => ?_
  rw [show (Equiv.mulLeft (indexT b)) A = indexT b * A from rfl,map_mul,hx.period]

theorem pair_average (hx : AtCusp x) (y : FamilySeries (MatMod N)ˣ) (j : ℤ) :
    (pairSeries x (average y)).coeff j =
      (if (N:ℤ) ∣ j then (N:ℂ) else 0) *
        ((pairSeries x y).coeff j + (pairSeries x y).coeff j) := by
  unfold pairSeries average
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [pair_phase hx, pair_reflect hx, HahnSeries.coeff_sum,phase_coeff,
    HahnSeries.coeff_add]
  rw [← sum_mul,sum_stdAddChar]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd,pairSeries,HahnSeries.coeff_sum]

theorem pair_average_zero (hx : AtCusp x) (y : FamilySeries (MatMod N)ˣ) :
    (pairSeries x (average y)).coeff 0 = 0 ↔ (pairSeries x y).coeff 0 = 0 := by
  rw [pair_average hx]
  simp [NeZero.ne N,← two_mul]

end
end HqqPT.Pic

end

-- Twists.Pic.Boundary
section

/-! Principal parts on the full level. The only tests are weight-two
holomorphic differentials, obtained by formal linear duality at infinity. -/

namespace HqqPT.Pic
open Theta Modular Modular.HqqCM LaurentSeries Finset SetLike
open scoped LaurentSeries MatrixGroups

noncomputable section

variable {N : ℕ} [NeZero N] {x y : Formal N} {r : ℤ} {b : Family N}

theorem trace_of_vanishing
    (h : ∀ f ∈ forms N (MatMod N) 0, (pairSeries (seriesOn f) y).coeff 0 = 0) :
    traceTest 2 (average y) := by
  intro r hr b hb
  have ht := atCusp_forms hb.modular hr
  have hv : Compatible N (2+r) (paired (average y) b) := by
    constructor
    · intro j hj
      change (pairSeries (seriesOn b) (average y)).coeff j = 0
      rw [pair_average ht _ j,ite_eq_right hj,zero_mul]
    intro G hG
    have ho : (fun _ => G) ∈ forms N (MatMod N) (2-(2+r)) := fun γ _ z => hG γ z
    let f : Family N := b * fun _ => G
    have hf : f ∈ forms N (MatMod N) 0 := by
      have e := mul_mem_graded hb.modular ho
      rwa [show r+(2-(2+r))=0 by ring] at e
    have eq : paired (average y) b * G.series = pairSeries (seriesOn f) (average y) := by
      simp only [paired,pairSeries,seriesOn,f,Pi.mul_apply,map_mul,sum_mul,mul_right_comm]
    rw [eq]
    exact (pair_average_zero (atCusp_forms hf (by decide)) _).mpr (h f hf)
  exact hv.realize ((by decide : Even (2:ℤ)).add hr)

def expandSheets (N : ℕ) [NeZero N] : Family N →ₗ[ℂ] Formal N where
  toFun := seriesOn
  map_add' f g := by funext B; simp [seriesOn]
  map_smul' c f := by funext B; simp [seriesOn]

def allowable (N : ℕ) [NeZero N] : Submodule ℂ (Formal N) :=
  (forms N (MatMod N) 0).map (expandSheets N) ⊔ clean (Sheet N)

def CuspTest (x : Formal N) : Prop :=
  ∀ g : positive N, (pairSeries x (seriesOn g.val)).coeff 0 = 0

theorem principal_parts (hx : AtCusp x) (ht : CuspTest x) :
    ∃ f ∈ forms N (MatMod N) 0, x - seriesOn f ∈ clean (Sheet N) := by
  suffices h : x ∈ allowable N by
    obtain ⟨u,⟨f,hf,rfl⟩,v,hv,he⟩ := Submodule.mem_sup.mp h
    refine ⟨f,hf,?_⟩
    rw [← he]
    change expandSheets N f + v - expandSheets N f ∈ _
    simpa only [add_sub_cancel_left] using hv
  by_contra hn
  obtain ⟨L,hne,hL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have ker : allowable N ≤ LinearMap.ker L := Submodule.map_le_iff_le_comap.mp hL.le
  have reg : clean (Sheet N) ≤ LinearMap.ker L :=
    (show clean (Sheet N) ≤ allowable N from le_sup_right).trans ker
  have van (f : Family N) (hf : f ∈ forms N (MatMod N) 0) :
      (pairSeries (seriesOn f) (dualSeries L)).coeff 0 = 0 := by
    rw [expansion_of_functional reg]
    exact ker (Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨f,hf,rfl⟩))
  obtain ⟨g,hg⟩ := traceTest.positive_form (trace_of_vanishing van) (average_even _)
    (average_positive (dualSeries_positive reg))
  have eq : seriesOn g.val = average (dualSeries L) := funext hg
  have hz := ht g
  rw [eq,pair_average_zero hx,expansion_of_functional reg] at hz
  exact hne hz

end
end HqqPT.Pic

end

-- Twists.Pic.Fibre
section

/-! Interpolating just one unramified sheet over a point of the j-line. -/

namespace HqqPT.Pic
open Theta Modular Modular.HqqCM Matrix Finset UpperHalfPlane SetLike
open scoped MatrixGroups Classical

noncomputable section
variable {N : ℕ} [NeZero N] {f g : Family N} {z : ℍ}

def RegularAt (N : ℕ) [NeZero N] (z : ℍ) : Prop :=
  levelOneMonomial N 1 1 (-1) z ≠ 0

def sourceMark (N : ℕ) [NeZero N] (z : ℍ) (f : Family N) : Prop :=
  f ∈ forms N (MatMod N) 0 ∧
    ∀ B : Sheet N, f B z = if different B then 0 else 1

theorem separate_at_one {B : Sheet N} (h : different B) :
    ∃ f ∈ forms N (MatMod N) 2, f 1 z ≠ f B z := by
  obtain ⟨f,g,hf,-,ne,eq⟩ := separates h
  have he : f B = g 1 := by simpa only [one_mul,Units.val_one] using eq 1
  exact ⟨f,hf.modular,by rw [he]; exact ne 1 isUnit_one z⟩

theorem lower_weight {B : Sheet N} {H : QSeriesFunction N}
    (hH : (fun _ => H) ∈ forms N (MatMod N) (-2)) (hz : H z ≠ 0)
    (hf : f ∈ forms N (MatMod N) 2) (he : f 1 z ≠ f B z) :
    ∃ F ∈ forms N (MatMod N) 0, F 1 z ≠ F B z := by
  have m := mul_mem_graded hH hf
  rw [show (-2:ℤ)+2 = 0 by decide] at m
  refine ⟨_,m,?_⟩
  change (H * f 1) z ≠ (H * f B) z
  rw [map_mul,map_mul,Pi.mul_apply,Pi.mul_apply]
  exact fun e => he (mul_left_cancel₀ hz e)

theorem lowering_form (N : ℕ) [NeZero N] :
    (fun _ => levelOneMonomial N 1 1 (-1)) ∈ forms N (MatMod N) (-2) := by
  have h := levelOneMonomial_mem_forms (N := N) (ι := MatMod N) 1 1 (-1)
  norm_num at h
  exact h

theorem distinguish (hz : RegularAt N z) {B : Sheet N} (h : different B) :
    ∃ f ∈ forms N (MatMod N) 0, f 1 z ≠ f B z := by
  obtain ⟨f,hf,he⟩ := separate_at_one (z := z) h
  exact lower_weight (lowering_form N) hz hf he

theorem drop_sheet (hz : RegularAt N z) {B : Sheet N} (h : different B) :
    ∃ f ∈ forms N (MatMod N) 0, f 1 z = 1 ∧ f B z = 0 := by
  obtain ⟨f,hf,ne⟩ := distinguish hz h
  let c := f B z
  let g : Family N := fun _ => algebraMap ℂ (QSeriesFunction N) c
  have hg : g ∈ forms N (MatMod N) 0 := mem_forms_zero.mpr fun _ _ _ => rfl
  let d := (f 1 z - c)⁻¹
  refine ⟨d • (f-g),Submodule.smul_mem _ d (sub_mem hf hg),?_,?_⟩
  · change (d • (f 1 - g 1)) z = _
    rw [map_smul,Pi.smul_apply,map_sub,Pi.sub_apply]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr ne)
  change (d • (f B - g B)) z = _
  rw [map_smul,Pi.smul_apply,map_sub,Pi.sub_apply]
  change d • (f B z - f B z) = _
  rw [sub_self,smul_zero]

theorem weak_prod {ι : Type} (s : Finset ι) (f : ι → Family N)
    (hf : ∀ i ∈ s, f i ∈ forms N (MatMod N) 0) :
    (∏ i ∈ s, f i) ∈ forms N (MatMod N) 0 := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact one_mem_graded (forms N (MatMod N))
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact mul_mem_graded (hf i (mem_insert_self _ _)) (ih fun j hj => hf _ (mem_insert_of_mem hj))

theorem sourceMark_exists (hz : RegularAt N z) : ∃ f : Family N, sourceMark N z f := by
  let s := univ.filter (different (N := N))
  choose! H hH e v using fun i (hi : i ∈ s) => drop_sheet hz (mem_filter.mp hi).2
  let f := ∏ i ∈ s, H i
  have hf : f ∈ forms N (MatMod N) 0 := weak_prod s H hH
  have mul (Y : MatMod N) : f Y z = ∏ i ∈ s, H i Y z := by
    simp only [f,Finset.prod_apply,map_prod]
  have one : f 1 z = 1 := (mul 1).trans (prod_eq_one e)
  refine ⟨f,hf,fun B => ?_⟩
  by_cases h : different B
  · have he : B ∈ s := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [ite_eq_left h,mul]
    exact prod_eq_zero he (v B he)
  rw [ite_eq_right h]
  unfold different at h
  rcases not_not.mp h with e|e
  · rw [e,one]
  rw [e,apply_neg_of_mem_forms hf (by decide),one]

def copies (N : ℕ) [NeZero N] : ℂ := ∑ B : Sheet N, if different B then (0:ℂ) else 1

theorem sourceMark.test (h : sourceMark N z f) (hg : g ∈ forms N (MatMod N) 2) :
    (∑ B : Sheet N, g B z * f B z) = copies N * g 1 z := by
  rw [copies,sum_mul]
  refine sum_congr rfl fun B _ => ?_
  rw [h.2]
  split
  · rw [zero_mul,mul_zero]
  rename_i hb
  unfold different at hb
  rcases not_not.mp hb with e|e
  · rw [e,mul_one,one_mul]
  rw [e,apply_neg_of_mem_forms hg (by decide),mul_one,one_mul]

end
end HqqPT.Pic

end

-- Twists.Pic.Logarithm
section

/-!
The obstruction to a prescribed collection of simple interior poles
is just the sum of pullbacks of the holomorphic differentials.
The common factor at a marked point is the normalized derivative of j.
-/

namespace HqqPT.Pic
open Theta Modular Modular.HqqCM LaurentSeries Finset UpperHalfPlane SetLike
open scoped MatrixGroups LaurentSeries

noncomputable section

variable {N : ℕ} [NeZero N] {z : ℍ} {f : Family N}

def polarSeries (z : ℍ) (f : Family N) : Formal N :=
  fun A => (f A).series / linearFactor N (jInvariant z)

theorem AtCusp.sum {ι : Type} (s : Finset ι) (x : ι → Formal N)
    (h : ∀ i ∈ s, AtCusp (x i)) : AtCusp (∑ i ∈ s, x i) where
  even A := by
    simp only [Finset.sum_apply]
    exact sum_congr rfl fun i hi => (h i hi).even A
  period b A := by
    simp only [Finset.sum_apply,map_sum]
    exact sum_congr rfl fun i hi => (h i hi).period b A

theorem AtCusp.smul {x : Formal N} (h : AtCusp x) (c : ℂ) : AtCusp (c • x) where
  even A := by simp only [Pi.smul_apply,h.even]
  period b A := by
    simp only [Pi.smul_apply,LaurentSeries.smul_eq_algebraMap_mul,map_mul,AlgHom.commutes,h.period]

def difference (N : ℕ) [NeZero N] (z : ℍ) : QSeriesFunction N :=
  jFunction N - algebraMap ℂ (QSeriesFunction N) (jInvariant z)

theorem difference_apply (N : ℕ) [NeZero N] (z w : ℍ) :
    difference N z w = jInvariant w - jInvariant z := by
  rw [difference,map_sub,Pi.sub_apply,coe_jFunction]
  rfl

theorem difference_modular (N : ℕ) [NeZero N] (z : ℍ) :
    ScalarMod 0 (difference N z) := by
  intro γ w
  rw [difference_apply,difference_apply,jInvariant_smul,zpow_zero,one_mul]

theorem polar_period (hf : f ∈ forms N (MatMod N) 0) (z : ℍ) :
    AtCusp (polarSeries z f) := by
  let g : Family N := fun _ => difference N z
  have hg : g ∈ forms N (MatMod N) 0 := fun γ _ w => difference_modular N z γ w
  have e : polarSeries z f = seriesOn f * (seriesOn g)⁻¹ := by
    funext A
    exact div_eq_mul_inv _ _
  rw [e]
  exact (atCusp_forms hf (by decide)).mul (atCusp_forms hg (by decide)).inverse

theorem polar_sum (g f : Family N) (z : ℍ) :
    coefficientPair (seriesOn g) (polarSeries z f) =
      finiteCT (N := N) (jInvariant z) (aggregate (g*f)).series := by
  change (pairSeries _ _).coeff 0 = _
  simp only [pairSeries,seriesOn,polarSeries,finiteCT,aggregate,map_sum,Pi.mul_apply,
    map_mul,Finset.sum_div,mul_div_assoc,mul_comm]

set_option maxHeartbeats 1200000 in
theorem polar_coefficient (hf : sourceMark N z f) (g : positive N) :
    coefficientPair (seriesOn g.val) (polarSeries z f) * differential (jFunction N) z =
      -(copies N * g.val 1 z) := by
  rw [polar_sum]
  have h : ScalarMod 2 (aggregate (g.val*f)) :=
    aggregate_modular (mul_mem_graded g.prop.1 hf.1)
  have e : aggregate (g.val*f) z = copies N * g.val 1 z := by
    simpa only [aggregate,map_sum,Finset.sum_apply,Pi.mul_apply,map_mul] using hf.test g.prop.1
  have r := residue_at h z
  unfold ResidueAt at r
  rw [e] at r
  exact eq_neg_of_add_eq_zero_left r

variable {ι : Type} [Fintype ι]

def principalSum (p : ι → ℍ) (a : ι → ℂ) (h : ι → Family N) : Formal N :=
  ∑ i, (a i * differential (jFunction N) (p i)) • polarSeries (p i) (h i)

theorem obstruction {p : ι → ℍ} {a : ι → ℂ} {h : ι → Family N}
    (hh : ∀ i, sourceMark N (p i) (h i))
    (ho : ∀ g : positive N, (∑ i, a i * g.val 1 (p i)) = 0) :
    CuspTest (principalSum p a h) := by
  intro g
  change coefficientPair (seriesOn g.val) _ = _
  rw [principalSum,map_sum]
  calc
    _ = -copies N * (∑ i, a i * g.val 1 (p i)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul,smul_eq_mul,mul_assoc,mul_comm (differential _ _),polar_coefficient (hh i) g]
      ring
    _ = 0 := by rw [ho,mul_zero]

theorem logarithm (p : ι → ℍ) (a : ι → ℂ) (hp : ∀ i, RegularAt N (p i))
    (ho : ∀ g : positive N, (∑ i, a i * g.val 1 (p i)) = 0) :
    ∃ (h : ι → Family N) (f : Family N),
      (∀ i, sourceMark N (p i) (h i)) ∧ f ∈ forms N (MatMod N) 0 ∧
      principalSum p a h - seriesOn f ∈ clean (Sheet N) := by
  choose h hh using fun i => sourceMark_exists (hp i)
  have hx : AtCusp (principalSum p a h) :=
    AtCusp.sum _ _ fun i _ => (polar_period (hh i).1 _).smul _
  obtain ⟨f,hf,he⟩ := principal_parts hx (obstruction hh ho)
  exact ⟨h,f,hh,hf,he⟩

end
end HqqPT.Pic

end
