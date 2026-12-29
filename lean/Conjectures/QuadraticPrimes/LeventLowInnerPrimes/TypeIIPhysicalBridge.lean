import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.TypeIIAffineReduction
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.FareyMultiplicityAndGram

-- 只读交付，未运行编译。三个带宽均向上取整。
-- 下游 Scale.hlo 配合现有 H 会要求 4 * (x / U) ≤ K，与这里的带宽不相容。
noncomputable section
open Matrix MeasureTheory Finset
open scoped MatrixGroups Classical SchwartzMap ContDiff
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes.TypeIIPhysicalBridge
open FareyGram

structure Bounds (H : ℝ → ℝ) (A D : ℝ) : Prop where
  sm : ContDiff ℝ 1 H
  supp : Function.support H ⊆ Set.Icc (1/2) 2
  val : ∀ t, |H t| ≤ A
  der : ∀ t, |deriv H t| ≤ D

private theorem bounded {f : ℝ → ℝ} (hc : Continuous f)
    (hs : Function.support f ⊆ Set.Icc 1 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, |f t| ≤ A := by
  obtain ⟨A,h⟩ := (isCompact_Icc : IsCompact (Set.Icc (1 : ℝ) 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|A|, abs_nonneg _, fun t => ?_⟩
  by_cases e : f t = 0
  · simp [e]
  rw [← Real.norm_eq_abs]
  exact (h t (hs e)).trans (le_abs_self _)

private theorem family {f : ℝ → ℝ} (hc : ContDiff ℝ ∞ f)
    (hs : Function.support f ⊆ Set.Icc 1 2) :
    ∃ A D : ℝ, ∀ H, typeIIWeightFamily f H → Bounds H A D := by
  have hd : ContDiff ℝ 1 (deriv f) := (contDiff_infty_iff_deriv.mp hc).2.of_le (by simp)
  have h₁ : Function.support (deriv f) ⊆ Set.Icc 1 2 :=
    support_deriv_subset.trans (closure_minimal hs isClosed_Icc)
  obtain ⟨A,ha,a⟩ := bounded hc.continuous hs
  obtain ⟨B,hb,b⟩ := bounded hd.continuous h₁
  obtain ⟨C,hc',c⟩ := bounded (hd.continuous_deriv le_rfl)
    (support_deriv_subset.trans (closure_minimal h₁ isClosed_Icc))
  refine ⟨A+2*B,B+4*C,?_⟩
  rintro H (rfl | ⟨v,⟨hv,hw'⟩,rfl⟩)
  · refine ⟨hc.of_le (by simp), fun t ht => ⟨by linarith [(hs ht).1],(hs ht).2⟩,
      fun t => by linarith [a t], fun t => by linarith [b t]⟩
  have s : Function.support (typeIISlice f v) ⊆ Set.Icc (1/2) 2 := by
    intro t ht
    obtain ⟨l,r⟩ := h₁ (show deriv f (v*t) ≠ 0 from fun e => ht (by simp [typeIISlice,e]))
    have : 0 ≤ t := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ v*t) (by linarith)
    constructor <;> nlinarith
  have ds : Function.support (deriv (typeIISlice f v)) ⊆ Set.Icc (1/2) 2 :=
    support_deriv_subset.trans (closure_minimal s isClosed_Icc)
  refine ⟨contDiff_id.mul (hd.comp (show ContDiff ℝ 1 (fun t : ℝ => v*t) by fun_prop)),s,?_,?_⟩
  · intro t
    by_cases e : typeIISlice f v t = 0
    · change |typeIISlice f v t| ≤ _
      rw [e,abs_zero]; positivity
    obtain ⟨l,r⟩ := s e
    simpa only [typeIISlice,abs_mul] using
      (mul_le_mul (abs_le.mpr ⟨by linarith,r⟩) (b (v*t)) (abs_nonneg _) (by norm_num)).trans
        (show 2*B ≤ A+2*B by linarith)
  · intro t
    change |deriv (typeIISlice f v) t| ≤ _
    by_cases e : deriv (typeIISlice f v) t = 0
    · rw [e,abs_zero]; positivity
    obtain ⟨l,r⟩ := ds e
    have d := (hd.differentiable (by simp) (v*t)).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_mul v)
    have he : deriv (typeIISlice f v) t = deriv f (v*t) + t*(deriv (deriv f) (v*t)*v) := by
      change deriv (fun i => i * deriv f (v * i)) t = _
      simpa [Pi.mul_def, Function.comp_def] using ((hasDerivAt_id' t).mul d).deriv
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add (b _) ?_)
    rw [abs_mul,abs_mul]
    have h := mul_le_mul (c (v*t)) (abs_le.mpr ⟨by linarith,hw'⟩) (abs_nonneg _) hc'
    exact (mul_le_mul (abs_le.mpr ⟨by linarith,r⟩) h (by positivity) (by norm_num)).trans_eq
      (by ring)

theorem weights (w : 𝓢(ℝ, ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc 1 2) :
    ∃ A D : ℝ, ∀ H, typeIIWeightFamily (fun t => (w t).re) H → Bounds H A D :=
  family (typeII_real_window w hw).1 (typeII_real_window w hw).2

theorem moduli : ∃ B : ℝ, ∀ U P Φ, typeIIModulusFamily U P Φ → ∀ q, |Φ q| ≤ B := by
  have h := smoothModulusWeight_properties (show (1:ℝ) < 5/4 by norm_num)
  obtain ⟨A,D,ha⟩ := family h.1 (by
    intro t ht
    have e : t ∈ Set.Ioo (1:ℝ) ((5/4)^2) := by
      by_contra z
      exact ht (h.2.2 _ z)
    exact ⟨e.1.le,by linarith [e.2]⟩)
  refine ⟨A,?_⟩
  rintro U P Φ (rfl | ⟨v,hv,rfl⟩) q
  · exact (ha _ (Or.inl rfl)).val (U*q/P)
  · exact (ha _ (Or.inr ⟨v,hv,rfl⟩)).val (U*q/P)

variable {H : ℝ → ℝ} {A D L x U Q : ℝ}

private theorem step (hc : ContDiff ℝ 1 H) (hd : ∀ t, |deriv H t| ≤ D)
    (hl : 0 < L) (s t : ℝ) (a : s ≤ t) (b : t ≤ s+1) :
    |H (t/L) - H (s/L)| ≤ D*(1/L) := by
  simpa only [one_mul,show s+(t-s) = t by ring] using
    row_weight_affine_shift_error hc ((abs_nonneg _).trans (hd 0))
      (by simpa only [Real.norm_eq_abs] using hd) hl 1 s (t-s) (by linarith) (by linarith)

def Good (L A D : ℝ) (w : PhysicalBand) :=
  ⌊L/2⌋₊ ≤ w.K ∧ w.K ≤ ⌈L⌉₊ ∧ w.M = A ∧ w.variation ≤ 30*(A+D)

private theorem piece (h : Bounds H A D) (hl : 64 ≤ L)
    (s : ℝ) (ls : 1/2 ≤ s) (us : s ≤ 1) (f : ℝ → ℝ)
    (hf : ∀ t, |f t| ≤ 1)
    (hs : ∀ t, 1/2 ≤ t → t ≤ 2 → f t ≠ 0 → s ≤ t ∧ t ≤ 2*s)
    (hd : ∀ a b, a ≤ b → |f b - f a| ≤ 6*(b-a)) :
    ∃ w : PhysicalBand, Good L A D w ∧ ∀ k : ℤ, w.f k = H (k/L)*f (k/L) := by
  have l : 0 < L := by linarith
  have a := (abs_nonneg _).trans (h.val 0)
  have d := (abs_nonneg _).trans (h.der 0)
  let K := ⌈s*L⌉₊
  have k : s*L ≤ (K : ℝ) := Nat.le_ceil _
  have kl : 5 ≤ K := by exact_mod_cast (show (5:ℝ) ≤ K by nlinarith)
  let w : PhysicalBand := ⟨K,kl,fun i => H (i/L)*f (i/L),A,a,fun i => by
    rw [abs_mul]
    exact (mul_le_mul (h.val _) (hf _) (abs_nonneg _) a).trans_eq (mul_one _),by
    intro i hi
    obtain ⟨p,q⟩ := mul_ne_zero_iff.mp hi
    obtain ⟨m,n⟩ := h.supp p
    obtain ⟨u,v⟩ := hs _ m n q
    have e := (le_div_iff₀ l).mp u
    have ip : 0 ≤ i := by exact_mod_cast (show (0:ℝ) ≤ i by nlinarith)
    rw [abs_of_nonneg ip]
    have ik : K ≤ i.toNat := Nat.ceil_le.mpr (by rw [← Int.cast_natCast,Int.toNat_of_nonneg ip]; exact e)
    exact ⟨by omega, by exact_mod_cast (show (i:ℝ) ≤ 2*K by linarith [(div_le_iff₀ l).mp v])⟩⟩
  refine ⟨w,⟨?_,Nat.ceil_mono (by nlinarith : s*L ≤ L),rfl,?_⟩,fun _ => rfl⟩
  · change ⌊L/2⌋₊ ≤ K
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ L/2)).trans (by nlinarith : L/2 ≤ K)
  have card : (w.steps.card : ℝ) ≤ 5*L := by
    change ((Icc (-(2*(K:ℤ))-1) (2*K)).card : ℝ) ≤ _
    rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    have u : (K:ℝ) < s*L+1 := Nat.ceil_lt_add_one (by nlinarith)
    nlinarith
  have diff (i : ℤ) : |w.f (i+1)-w.f i| ≤ (D+6*A)*(1/L) := by
    let t := (i:ℝ)/L
    let u := ((i:ℝ)+1)/L
    have e : u-t = 1/L := by unfold u t; ring
    have p : t ≤ u := sub_nonneg.mp (by rw [e]; positivity)
    have z := hd t u p
    rw [e] at z
    have y : |H u-H t| ≤ D*(1/L) := step h.sm h.der l i (i+1) (by linarith) le_rfl
    change |H (((i+1:ℤ):ℝ)/L)*f (((i+1:ℤ):ℝ)/L) - H t*f t| ≤ _
    push_cast
    change |H u*f u-H t*f t| ≤ _
    rw [show H u*f u-H t*f t = (H u-H t)*f u + H t*(f u-f t) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul y (hf u) (abs_nonneg _) (by positivity))
      (mul_le_mul (h.val t) z (abs_nonneg _) a)).trans_eq (by ring)
  unfold PhysicalBand.variation
  refine (sum_le_sum (fun i _ => diff i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right card (by positivity)).trans ?_
  field_simp
  linarith

private def ramp (t : ℝ) := max 0 (min 1 t)
private theorem ran (t : ℝ) : 0 ≤ ramp t ∧ ramp t ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
private theorem inc {a b : ℝ} (h : a ≤ b) :
    0 ≤ ramp b-ramp a ∧ ramp b-ramp a ≤ b-a := by
  simp only [ramp,max_def,min_def]
  split_ifs <;> constructor <;> linarith

theorem bands (h : Bounds H A D) (hl : 64 ≤ L) :
    ∃ a b c : PhysicalBand, Good L A D a ∧ Good L A D b ∧ Good L A D c ∧
      ∀ k : ℤ, a.f k+b.f k+c.f k = H (k/L) := by
  have lo (t : ℝ) (ht : t ≤ 0) : ramp t = 0 := max_eq_left ((min_le_right _ _).trans ht)
  have hi (t : ℝ) (ht : 1 ≤ t) : ramp t = 1 := by simp [ramp,min_eq_left ht]
  obtain ⟨a,ha,ea⟩ := piece h hl (1/2) le_rfl (by norm_num) (fun t => 1-ramp (4*t-3))
    (fun t => abs_le.mpr (by constructor <;> linarith [(ran (4*t-3)).1,(ran (4*t-3)).2]))
    (fun t l _ e => ⟨l,by by_contra! z; exact e (by rw [hi (4*t-3) (by linarith),sub_self])⟩)
    (fun s t e => by
      obtain ⟨p,q⟩ := inc (show 4*s-3 ≤ 4*t-3 by linarith)
      rw [abs_le]; constructor <;> linarith)
  obtain ⟨b,hb,eb⟩ := piece h hl (3/4) (by norm_num) (by norm_num)
    (fun t => ramp (4*t-3)-ramp (2*t-2))
    (fun t => by
      obtain ⟨u,v⟩ := ran (4*t-3)
      obtain ⟨p,q⟩ := ran (2*t-2)
      rw [abs_le]; constructor <;> linarith)
    (fun t _ _ e => by
      constructor <;> by_contra! z
      · exact e (by rw [lo (4*t-3) (by linarith),lo (2*t-2) (by linarith),sub_self])
      · exact e (by rw [hi (4*t-3) (by linarith),hi (2*t-2) (by linarith),sub_self]))
    (fun s t e => by
      obtain ⟨u,v⟩ := inc (show 4*s-3 ≤ 4*t-3 by linarith)
      obtain ⟨p,q⟩ := inc (show 2*s-2 ≤ 2*t-2 by linarith)
      rw [abs_le]; constructor <;> linarith)
  obtain ⟨c,hc,ec⟩ := piece h hl 1 (by norm_num) le_rfl (fun t => ramp (2*t-2))
    (fun t => by rw [abs_of_nonneg (ran _).1]; exact (ran _).2)
    (fun t _ r e => ⟨by by_contra! z; exact e (lo (2*t-2) (by linarith)),by linarith⟩)
    (fun s t e => by
      obtain ⟨p,q⟩ := inc (show 2*s-2 ≤ 2*t-2 by linarith)
      rw [abs_le]; constructor <;> linarith)
  exact ⟨a,b,c,ha,hb,hc,fun k => by rw [ea,eb,ec]; ring⟩

private theorem riemann' (hc : ContDiff ℝ 1 H) (hs : Function.support H ⊆ Set.Icc (1/2) 2)
    (hd : ∀ t, |deriv H t| ≤ D) (hl : 1 ≤ L) :
    |(∑' i : ℤ, H (i/L)) - L*(∫ t, H t)| ≤ 4*D ∧
    (∑' i : ℤ, H (i/L)) = ∑ i ∈ Icc (0:ℤ) (⌈2*L⌉+1), H (i/L) := by
  have l : 0 < L := by linarith
  have d := (abs_nonneg _).trans (hd 0)
  let F (t : ℝ) := H (t/L)
  have cf : Continuous F := hc.continuous.comp (continuous_id.div_const L)
  have er (n : ℕ) :
      |(∑ i ∈ range n, F i) - ∫ t in (0:ℝ)..n, F t| ≤ n*(D*(1/L)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (n:ℝ) ≤ (n:ℝ)+1 := by linarith
      have z : ‖∫ t in (n:ℝ)..((n:ℝ)+1), F t-F n‖ ≤ D*(1/L) := by
        rw [intervalIntegral.integral_of_le hn]
        have h : ∀ᵐ t ∂volume.restrict (Set.Ioc (n:ℝ) ((n:ℝ)+1)), ‖F t-F n‖ ≤ D*(1/L) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_eq_abs]
          exact step hc hd l _ _ ht.1.le ht.2
        have m := MeasureTheory.norm_integral_le_of_norm_le_const (f := fun t => F t-F n) h
        rw [Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc,add_sub_cancel_left] at m
        simpa using m
      rw [intervalIntegral.integral_sub (cf.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,Real.norm_eq_abs] at z
      simp only [smul_eq_mul,add_sub_cancel_left,one_mul,abs_one,mul_one] at z
      rw [abs_sub_comm] at z
      rw [sum_range_succ,Nat.cast_succ,← intervalIntegral.integral_add_adjacent_intervals
        (cf.intervalIntegrable 0 n) (cf.intervalIntegrable n ((n:ℝ)+1)),add_sub_add_comm,add_mul,one_mul]
      exact (abs_add_le _ _).trans (add_le_add ih z)
  let n := ⌈2*L⌉.toNat+1
  have p : (0:ℤ) ≤ ⌈2*L⌉ := by exact_mod_cast (show (0:ℝ) ≤ (⌈2*L⌉:ℤ) by linarith [Int.le_ceil (2*L)])
  have e : (n:ℝ) = ((⌈2*L⌉:ℤ):ℝ)+1 := by
    unfold n
    rw [Nat.cast_add,Nat.cast_one,← Int.cast_natCast,Int.toNat_of_nonneg p]
  have u : 2*L < n := by linarith [Int.le_ceil (2*L)]
  have s {t : ℝ} (ht : F t ≠ 0) : 0 < t ∧ t ≤ 2*L := by
    obtain ⟨a,b⟩ := hs ht
    exact ⟨by linarith [(le_div_iff₀ l).mp a],(div_le_iff₀ l).mp b⟩
  have z (i : ℤ) (hi : H (i/L) ≠ 0) : i ∈ Icc (0:ℤ) ⌈2*L⌉ := by
    obtain ⟨a,b⟩ := s (t := i) hi
    exact mem_Icc.mpr ⟨by exact_mod_cast a.le,by exact_mod_cast b.trans (Int.le_ceil _)⟩
  refine ⟨?_,tsum_eq_sum (s := Icc (0:ℤ) (⌈2*L⌉+1)) (fun i hi => not_ne_iff.mp (fun h => hi
    (mem_Icc.mpr (by have := mem_Icc.mp (z i h); omega))))⟩
  have he : (∑ i ∈ range n, F i) = ∑' i : ℤ, H (i/L) := by
    rw [tsum_eq_sum (s := Icc (0:ℤ) ⌈2*L⌉) (fun i hi => not_ne_iff.mp (mt (z i) hi))]
    refine sum_bij (fun i _ => (i:ℤ)) ?_ (fun _ _ _ _ h => by omega) ?_ ?_
    · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; unfold n at hi; omega
    · intro i hi; rw [mem_Icc] at hi; exact ⟨i.toNat,mem_range.mpr (by unfold n; omega),by omega⟩
    · intro i _; simp [F]
  have ie : (∫ t in (0:ℝ)..n, F t) = L*(∫ t, H t) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    trans ∫ t, F t
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      by_contra h
      exact ht ⟨(s h).1,(s h).2.trans u.le⟩
    simpa only [F,div_eq_inv_mul,inv_inv,abs_of_pos l,smul_eq_mul] using
      Measure.integral_comp_mul_left H L⁻¹
  rw [← he,← ie]
  refine (er n).trans ((mul_le_mul_of_nonneg_right
    (show (n:ℝ) ≤ 4*L by linarith [Int.ceil_lt_add_one (2*L)]) (by positivity)).trans_eq ?_)
  field_simp <;> ring

theorem riemann (hc : ContDiff ℝ 1 H) (hs : Function.support H ⊆ Set.Icc (1/2) 2)
    (hd : ∀ t, |deriv H t| ≤ D) (hl : 1 ≤ L) :
    |(∑ i ∈ Icc (0:ℤ) (⌈2*L⌉+1), H (i/L)) - L*(∫ t,H t)| ≤ 4*D := by
  obtain ⟨e,r⟩ := riemann' hc hs hd hl
  rwa [← r]

local instance tupleFinBridge (q : ℕ) : Fintype (ProjectiveTuple q) := by
  letI (p : PairPrime q) : NeZero p.val := ⟨(pairPrime_prime p).ne_zero⟩
  unfold ProjectiveTuple ProjLine
  infer_instance

private theorem hit (a : SqMod) (g : SL2Z) (j : Fin a.val) :
    act g⁻¹ (aff a (-(j.val : ZMod a.val))) ∈ roots a.val ↔
      typeIIHit a.val g j.val := by
  let y := aff a (-(j.val : ZMod a.val))
  have e (p : PairPrime a.val) : y p = some (-((j.val:ℤ) : ZMod p.val)) := by
    let π := ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val)
    unfold y aff
    rw [← map_natCast π,ZMod.natCast_zmod_val,map_neg,map_natCast,Int.cast_natCast]
  rw [roots,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · intro h
    choose z hz using h
    have ez (p : PairPrime a.val) :
        pairLineAct p.val g (some (z p)) = some (-((j.val:ℤ) : ZMod p.val)) := by
      rw [← e,← (hz p).1]
      exact congrFun (show act g (act g⁻¹ y) = y by rw [compose,mul_inv_cancel,unit_act]) p
    refine ⟨z,fun p => ⟨(hz p).2,ez p⟩,?_⟩
    intro t ht
    have he : (fun p => some (t p)) = fun p => some (z p) :=
      (perm a.val g).injective (funext fun p => (ht p).2.trans (ez p).symm)
    exact funext fun p => Option.some.inj (congrFun he p)
  · rintro ⟨z,hz,_⟩ p
    have he : act g (fun p => some (z p)) = y := funext fun p => (hz p).2.trans (e p).symm
    refine ⟨z p,?_,(hz p).1⟩
    change act g⁻¹ y p = _
    rw [← he,compose,inv_mul_cancel,unit_act]

theorem alignment (P : CorrelationFamily) (a : SqMod) (g : SL2Z) :
    (∑ z ∈ roots a.val, win P a (act g z)) =
      ∑ j ∈ typeIIClasses a.val g, P.F a (-(j.val : ZMod a.val)) := by
  simp only [win]
  rw [sum_comm,typeIIClasses,sum_filter]
  symm
  refine sum_bij (fun j _ => -(j.val : ZMod a.val)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro i _ j _ e
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using
      congrArg ZMod.val (neg_inj.mp e)
  · intro y _
    exact ⟨⟨(-y).val,ZMod.val_lt _⟩,mem_univ _,by simp⟩
  · intro j _
    have eq (z : ProjectiveTuple a.val) (y) : act g z = y ↔ z = act g⁻¹ y := by
      constructor <;> rintro rfl <;> rw [compose] <;> simp
    simp only [eq,sum_ite_eq',hit]

theorem coords {u : ℕ} {r : Fin u} (hu : 1 < u) (hr : r ∈ quadraticRoots u) :
    typeIIRow u r (typeIILiftNat u r) := by
  rw [typeIILiftNat_eq hu]
  exact typeIILift_spec hu hr

theorem inject {u v : ℕ} {r : Fin u} {s : Fin v} (hu : 1 < u) (hv : 1 < v)
    (hr : r ∈ quadraticRoots u) (hs : s ∈ quadraticRoots v)
    (e : typeIILiftNat u r = typeIILiftNat v s) : u = v ∧ r.val = s.val := by
  have a := coords hu hr
  rw [e] at a
  have b := coords hv hs
  exact ⟨by exact_mod_cast a.2.2.1.symm.trans b.2.2.1,
    by exact_mod_cast a.2.2.2.symm.trans b.2.2.2⟩

theorem box {u : ℕ} (hu : u ∈ typeIIBox U) : U ≤ (u:ℝ) ∧ (u:ℝ) < 2*U :=
  ⟨Nat.ceil_le.mp (mem_Ico.mp hu).1,Nat.lt_ceil.mp (mem_Ico.mp hu).2⟩

theorem row {W : ℝ} (hw : 1 ≤ W) (hw' : 4*W < U)
    {u : ℕ} {r : Fin u} (hu : u ∈ typeIIBox U) (hr : r ∈ quadraticRoots u) :
    Row U W (typeIILiftNat u r) := by
  obtain ⟨l,h⟩ := box hu
  let g := typeIILiftNat u r
  have a : typeIIRow u r g := coords (by exact_mod_cast (show (1:ℝ) < u by linarith)) hr
  have p : (0:ℝ) < g 1 0 := by exact_mod_cast a.1
  have d : (0:ℝ) < g 1 1 := by exact_mod_cast a.2.1
  have s : (g 1 0:ℝ)^2+(g 1 1:ℝ)^2 = u := by exact_mod_cast a.2.2.1
  have b : (bot g:ℝ) = g 1 0 + (g 1 1:ℝ) := by simp [bot]
  refine ⟨normal_row a,?_,?_⟩
  · have e : (cutoff W:ℝ) ≤ Real.sqrt W := Nat.floor_le (Real.sqrt_nonneg _)
    suffices 2*Real.sqrt W < (bot g:ℝ) by
      exact_mod_cast (show 2*(cutoff W:ℝ) < (bot g:ℝ) by linarith)
    rw [b]
    by_contra! z
    nlinarith [Real.sq_sqrt (show 0 ≤ W by linarith),mul_pos p d,
      pow_le_pow_left₀ (by positivity) z 2]
  · change (bot g:ℝ) ≤ _
    rw [b]
    by_contra! z
    nlinarith [Real.sq_sqrt (show 0 ≤ U by linarith),pow_le_pow_left₀ (by positivity) z.le 2,
      sq_nonneg ((g 1 0:ℝ)-g 1 1)]

private theorem mass (hu : 1 < U) (hq : 1 ≤ Q) {R : ℝ} (hr : 0 ≤ R)
    (hR : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ 8*U*Q → (n.divisors.card:ℝ) ≤ R) :
    (∑ u ∈ typeIIBox U, ∑ q ∈ typeIISqBox Q, (rho (u*q):ℝ)) ≤ 4*U*Q*R := by
  let N := ⌊Real.sqrt (4*U*Q)⌋₊
  let I := Icc 1 N
  let T := typeIIBox U ×ˢ typeIISqBox Q
  let S := T.sigma (fun p => quadraticRoots (p.1*p.2))
  let V := (I ×ˢ I).sigma (fun p => (p.1^2+p.2^2).divisors)
  let G (p : Σ z : ℕ × ℕ, Fin (z.1*z.2)) := typeIILiftNat _ p.2
  let B (g : SL2Z) := ((g 1 0).toNat,(g 1 1).toNat)
  have aux (p) (hp : p ∈ S) :
      1 < p.1.1*p.1.2 ∧ Normal (G p) ∧
      (B (G p)).1^2+(B (G p)).2^2 = p.1.1*p.1.2 ∧ B (G p) ∈ I ×ˢ I := by
    obtain ⟨hz,ht⟩ := mem_sigma.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    obtain ⟨a,b⟩ := box ha
    obtain ⟨c,d⟩ := box (mem_filter.mp hb).1
    have m : 1 < p.1.1*p.1.2 := by
      have i : 1 < p.1.1 := by exact_mod_cast hu.trans_le a
      have j : 1 ≤ p.1.2 := by exact_mod_cast hq.trans c
      exact i.trans_le (Nat.le_mul_of_pos_right _ j)
    have y : typeIIRow _ _ (G p) := coords m ht
    have e : (B (G p)).1^2+(B (G p)).2^2 = p.1.1*p.1.2 := by
      apply Int.ofNat_inj.mp
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow]
      simp only [B,Int.toNat_of_nonneg y.1.le,Int.toNat_of_nonneg y.2.1.le,y.2.2.1]
    have z : ((p.1.1*p.1.2:ℕ):ℝ) ≤ 4*U*Q := by
      rw [Nat.cast_mul]
      nlinarith [mul_le_mul b.le d.le (Nat.cast_nonneg _) (by linarith)]
    have k (n : ℕ) (hn : n^2 ≤ p.1.1*p.1.2) : n ≤ N :=
      Nat.le_floor (Real.le_sqrt_of_sq_le ((show (n:ℝ)^2 ≤ ↑(p.1.1*p.1.2) by
        exact_mod_cast hn).trans z))
    refine ⟨m,normal_row y,e,mem_product.mpr ⟨mem_Icc.mpr ⟨?_,k _ (by omega)⟩,
      mem_Icc.mpr ⟨?_,k _ (by omega)⟩⟩⟩
    · change 1 ≤ (G p 1 0).toNat; have := y.1; omega
    · change 1 ≤ (G p 1 1).toNat; have := y.2.1; omega
  have inj {g h : SL2Z} (i : Normal g) (j : Normal h) (e : B g = B h) : g = h := by
    apply bottom_inj i j
    have a := congrArg (fun p : ℕ × ℕ => (p.1:ℤ)) e
    have b := congrArg (fun p : ℕ × ℕ => (p.2:ℤ)) e
    simp only [B,Int.toNat_of_nonneg i.c.le,Int.toNat_of_nonneg j.c.le,
      Int.toNat_of_nonneg i.d.le,Int.toNat_of_nonneg j.d.le] at a b
    rw [a,b]
  have le : S.card ≤ V.card := by
    refine card_le_card_of_injOn (fun p => ⟨B (G p),p.1.1⟩) ?_ ?_
    · intro p hp
      obtain ⟨m,_,e,h⟩ := aux p hp
      exact mem_sigma.mpr ⟨h,Nat.mem_divisors.mpr (by rw [e]; exact ⟨dvd_mul_right _ _,by omega⟩)⟩
    · rintro ⟨⟨u,q⟩,r⟩ hp ⟨⟨v,t⟩,s⟩ hs he
      obtain ⟨m,i,e,_⟩ := aux _ hp
      obtain ⟨n,j,f,_⟩ := aux _ hs
      have h := congrArg Sigma.fst he
      have a : u = v := congrArg (fun p : Σ _ : ℕ × ℕ, ℕ => p.2) he
      have b : u*q = v*t := e.symm.trans ((congrArg (fun p : ℕ × ℕ => p.1^2+p.2^2) h).trans f)
      change 1 < u*q at m
      subst v
      have : q = t := mul_left_cancel₀ (by intro z; simp [z] at m) b
      subst t
      have c : typeIILiftNat _ r = typeIILiftNat _ s := inj i j h
      have : r = s := Fin.ext (inject m m (mem_sigma.mp hp).2 (mem_sigma.mp hs).2 c).2
      subst s; rfl
  have hN : (N:ℝ)^2 ≤ 4*U*Q :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2).trans_eq
      (Real.sq_sqrt (by nlinarith))
  have hV : (V.card:ℝ) ≤ 4*U*Q*R := by
    unfold V
    rw [card_sigma,Nat.cast_sum]
    refine le_trans (b := ∑ _ ∈ I ×ˢ I, R) (sum_le_sum ?_) ?_
    · intro p hp
      obtain ⟨a,b⟩ := mem_product.mp hp
      obtain ⟨u,v⟩ := mem_Icc.mp a
      obtain ⟨w,z⟩ := mem_Icc.mp b
      apply hR
      · nlinarith
      · push_cast
        have i : (p.1:ℝ) ≤ N := by exact_mod_cast v
        have j : (p.2:ℝ) ≤ N := by exact_mod_cast z
        linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) i 2,pow_le_pow_left₀ (Nat.cast_nonneg _) j 2]
    · rw [sum_const,nsmul_eq_mul,card_product,show I.card = N by simp [I,Nat.card_Icc]]
      simpa [sq] using mul_le_mul_of_nonneg_right hN hr
  refine le_trans (b := (S.card:ℝ)) ?_ ((Nat.cast_le.mpr le).trans hV)
  simp only [S,T,card_sigma,sum_product,Nat.cast_sum,rho,le_refl]

private def center (w : PhysicalBand) (q : ℕ) (j : Fin q) :=
  (∑ k ∈ w.band.filter (fun (k : ℤ) => (k : ZMod q) = j.val), w.f k) -
    1/(q:ℝ) * ∑ k ∈ w.band, w.f k

private theorem finite_sum {f : ℤ → ℝ} {S : Finset ℤ} (h : ∀ k, k ∉ S → f k = 0) :
    HasSum f (∑ k ∈ S, f k) :=
  hasSum_sum_of_ne_finset_zero h

private theorem total (w : PhysicalBand) :
    HasSum w.f (∑ k ∈ w.band, w.f k) :=
  finite_sum (fun k hk => not_ne_iff.mp (fun h => hk ((w.mem k).mpr (w.supp k h))))

private theorem prog (w : PhysicalBand) {q : ℕ} (j : Fin q) :
    HasSum (fun m : ℤ => w.f (m*q+j.val))
      (∑ k ∈ w.band.filter (fun (k : ℤ) => (k : ZMod q) = j.val), w.f k) := by
  let f (m : ℤ) := m*q+j.val
  have hq : (q:ℤ) ≠ 0 := by have := j.isLt; omega
  have hi : Function.Injective f := fun _ _ h => mul_right_cancel₀ hq (add_right_cancel h)
  let S := w.band.filter (fun (k : ℤ) => (k : ZMod q) = j.val)
  have he (m) : f m ∈ S ↔ f m ∈ w.band := by simp [S,f]
  have e : (∑ k ∈ S, w.f k) = ∑ m ∈ S.preimage f hi.injOn, w.f (f m) := by
    symm
    refine sum_bij (fun m _ => f m) (fun m h => mem_preimage.mp h)
      (fun _ _ _ _ h => hi h) ?_ (fun _ _ => rfl)
    intro k hk
    have h : (q:ℤ) ∣ k-j.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,sub_eq_zero]
      exact (mem_filter.mp hk).2
    obtain ⟨m,hm⟩ := h
    have a : f m = k := by unfold f; rw [mul_comm,← hm,sub_add_cancel]
    exact ⟨m,mem_preimage.mpr (a.symm ▸ hk),a⟩
  rw [e]
  apply finite_sum
  intro m hm
  by_contra h
  exact hm (mem_preimage.mpr ((he m).mpr ((w.mem _).mpr (w.supp _ h))))

private theorem join_eq (a b c : PhysicalBand) (h : ∀ k : ℤ, a.f k+b.f k+c.f k = H (k/(x/U)))
    {q : ℕ} (j : Fin q) :
    typeIIProgressionAt H x U q j.val - (∫ t,H t)*x/(U*q) =
      center a q j + center b q j + center c q j +
        ((∑' i : ℤ,H (i/(x/U))) - x/U*(∫ t,H t))/q := by
  have e := (((prog a j).add (prog b j)).add (prog c j)).tsum_eq
  have t := (((total a).add (total b)).add (total c)).tsum_eq
  simp only [Pi.add_apply,h] at e t
  have r (m : ℤ) : (((m*q+j.val:ℤ):ℝ)/(x/U)) = U*((m:ℝ)*q+(j.val:ℝ))/x := by
    push_cast; rw [div_div_eq_mul_div]; ring
  simp only [r] at e
  unfold typeIIProgressionAt center
  rw [e,t,← div_div]
  ring

def coeff (Q : ℝ) (β : ℕ → ℂ) (Φ : ℕ → ℝ) (q : ℕ) : ℂ :=
  if q ∈ typeIISqBox Q then β q * Φ q else 0

def Fits (Q L A D B : ℝ) (β : ℕ → ℂ) (Φ : ℕ → ℝ) (P : CorrelationFamily) :=
  P.Q = ⌈Q⌉₊ ∧ P.β = coeff Q β Φ ∧ P.B = B ∧ Good L A D P.w

def cost (U : ℝ) (α : ℕ → ℂ) (P : CorrelationFamily) :=
  1/P.H * ‖∑ u ∈ typeIIBox U, α u *
    ∑ r ∈ quadraticRoots u, linear P (typeIILiftNat u r)‖

variable (α γ : ℕ → ℂ)
private def form (U Q : ℝ) (f : (q : ℕ) → Fin q → ℝ) :=
  ∑ u ∈ typeIIBox U, ∑ q ∈ typeIISqBox Q, α u * γ q *
    ((∑ r ∈ quadraticRoots u, ∑ j ∈ typeIIClasses q (typeIILiftNat u r), f q j : ℝ) : ℂ)

private theorem add (f g : (q : ℕ) → Fin q → ℝ) :
    form α γ U Q (f+g) = form α γ U Q f + form α γ U Q g := by
  simp only [form,Pi.add_apply,sum_add_distrib,Complex.ofReal_add,mul_add]

private theorem lin (P : CorrelationFamily) (hp : P.Q = ⌈Q⌉₊)
    (hz : ∀ q, q ∉ typeIISqBox Q → P.β q = 0) (g : SL2Z) :
    linear P g = (P.H : ℂ) * ∑ q ∈ typeIISqBox Q, P.β q *
      ((∑ j ∈ typeIIClasses q g, center P.w q j : ℝ) : ℂ) := by
  unfold linear
  have sub : P.mods.filter (fun a => a.val ∈ typeIISqBox Q) ⊆ P.mods := filter_subset _ _
  rw [← sum_subset sub (f := fun a => P.β a.val * ∑ z ∈ roots a.val, (win P a (act g z):ℂ))
    (fun a ha h => by rw [hz a.val (fun e => h (mem_filter.mpr ⟨ha,e⟩)),zero_mul]),mul_sum]
  refine sum_bij (fun a _ => a.val) (fun a h => (mem_filter.mp h).2)
    (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
  · intro q h
    obtain ⟨m,s⟩ := mem_filter.mp h
    refine ⟨⟨q,s⟩,mem_filter.mpr ⟨mem_subtype.mpr (mem_Icc.mpr ?_),h⟩,rfl⟩
    rw [hp]
    exact ⟨(mem_Ico.mp m).1,by exact_mod_cast (show (q:ℝ) ≤ 2*⌈Q⌉₊ by
      linarith [(box m).2,Nat.le_ceil Q])⟩
  · intro a _
    rw [← Complex.ofReal_sum,alignment]
    simp only [CorrelationFamily.F,physWindow,neg_neg,center,← mul_sum,Complex.ofReal_mul]
    ring

private theorem eval (P : CorrelationFamily) (hp : P.Q = ⌈Q⌉₊)
    (hz : ∀ q, q ∉ typeIISqBox Q → P.β q = 0) :
    ‖form α P.β U Q (center P.w)‖ = cost U α P := by
  have e : (∑ u ∈ typeIIBox U, α u *
      ∑ r ∈ quadraticRoots u, linear P (typeIILiftNat u r)) =
      (P.H:ℂ) * form α P.β U Q (center P.w) := by
    unfold form
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    simp only [lin P hp hz,Complex.ofReal_sum]
    rw [← mul_sum,sum_comm]
    simp only [mul_sum]
    simp only [mul_assoc,mul_left_comm,mul_comm]
  have p := zero_lt_one.trans_le P.Hge
  unfold cost
  rw [e,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le,← mul_assoc,one_div,
    inv_mul_cancel₀ p.ne',one_mul]

private theorem err {R E B : ℝ} (hu : 1 < U) (hq : 1 ≤ Q) (hr : 0 ≤ R)
    (hR : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ 8*U*Q → (n.divisors.card:ℝ) ≤ R)
    (ha : ∀ u, ‖α u‖ ≤ 1) (hb : ∀ q, ‖γ q‖ ≤ B) (he : |E| ≤ 4*D) :
    ‖form α γ U Q (fun q _ => E/q)‖ ≤ 16*B*D*U*R := by
  have p : 0 < Q := by linarith
  have b := (norm_nonneg _).trans (hb 0)
  have d : 0 ≤ D := by linarith [abs_nonneg E]
  let C := B*(4*D/Q)
  have hc : 0 ≤ C := by unfold C; positivity
  refine le_trans (b := (∑ u ∈ typeIIBox U, ∑ q ∈ typeIISqBox Q, (rho (u*q):ℝ))*C)
    ?_ ((mul_le_mul_of_nonneg_right (mass hu hq hr hR) hc).trans_eq (by unfold C; field_simp <;> ring))
  unfold form
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro u h
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro q k
  have i : 1 < u := by exact_mod_cast hu.trans_le (box h).1
  have j := (box (mem_filter.mp k).1).1
  have z := typeII_rho_classes i (mem_filter.mp k).2
  have e : (∑ r ∈ quadraticRoots u, ∑ _ ∈ typeIIClasses q (typeIILiftNat u r), E/q) =
      (rho (u*q):ℝ)*(E/q) := by
    simp only [z,typeIILiftNat_eq i,sum_const,nsmul_eq_mul,Nat.cast_sum,sum_mul]
  rw [e,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (rho (u*q))),abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
  have y : |E| / (q : ℝ) ≤ (4 * D) / Q := div_le_div₀ (by positivity) he p j
  exact (mul_le_mul (mul_le_mul (ha u) (hb q) (norm_nonneg _) zero_le_one)
    (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg _)) (by positivity) (by positivity)).trans_eq
    (by unfold C; ring)

theorem bridge {δ B C : ℝ} (hd : 0 < δ) (hc : 0 < C)
    (hC : ∀ n : ℕ, 1 ≤ n → (n.divisors.card:ℝ) ≤ C*(n:ℝ)^(δ/16))
    (hu : 1 < U) (hq : 1 ≤ Q) (hx : 0 < x) (hs : 8*U*Q ≤ x^2)
    (hl : 64 ≤ x/U) (hk : ⌈x/U⌉₊ ≤ 16*⌈Q⌉₊) (h : Bounds H A D)
    (Φ : ℕ → ℝ) (β : ℕ → ℂ) (ha : ∀ u, ‖α u‖ ≤ 1) (hb : ∀ q, ‖β q‖ ≤ 1)
    (hf : ∀ q, |Φ q| ≤ B) :
    ∃ P₁ P₂ P₃ : CorrelationFamily,
      Fits Q (x/U) A D B β Φ P₁ ∧ Fits Q (x/U) A D B β Φ P₂ ∧ Fits Q (x/U) A D B β Φ P₃ ∧
      ‖typeIISeparatedSum H Φ x U Q α β‖ ≤ cost U α P₁ + cost U α P₂ + cost U α P₃ +
        16*B*D*C*U*x^(δ/8) := by
  let b := coeff Q β Φ
  have bp := (abs_nonneg _).trans (hf 0)
  have bz (q) (e : q ∉ typeIISqBox Q) : b q = 0 := if_neg e
  have bb (q) : ‖b q‖ ≤ B := by
    by_cases e : q ∈ typeIISqBox Q
    · unfold b coeff
      rw [if_pos e,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul (hb q) (hf q) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [bz q e,norm_zero]; exact bp
  obtain ⟨u,v,w,i,j,k,z⟩ := bands h hl
  let P (a : PhysicalBand) (g : Good (x/U) A D a) : CorrelationFamily :=
    ⟨a,⌈Q⌉₊,g.2.1.trans hk,b,B,bp,fun q _ => bb q⟩
  refine ⟨P u i,P v j,P w k,⟨rfl,rfl,rfl,i⟩,⟨rfl,rfl,rfl,j⟩,⟨rfl,rfl,rfl,k⟩,?_⟩
  let E := (∑' i : ℤ,H (i/(x/U))) - x/U*(∫ t,H t)
  let f := form α b U Q
  let a := center u + center v + center w
  have e : typeIISeparatedSum H Φ x U Q α β = f (a + fun (q : ℕ) (_ : Fin q) => E/(q:ℝ)) := by
    unfold f form typeIISeparatedSum
    refine sum_congr rfl fun m _ => sum_congr rfl fun q hq' => ?_
    simp only [typeIIKernel,join_eq u v w z,b,coeff,if_pos hq',mul_assoc,a,Pi.add_apply,E]
  have le (n : ℕ) (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ 8*U*Q) :
      (n.divisors.card:ℝ) ≤ C*x^(δ/8) := by
    refine (hC n hn).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (hn'.trans hs) (by positivity : 0 ≤ δ/16)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hx.le]
    congr 1
    push_cast; ring
  have t := err α b hu hq (by positivity) le ha bb
    (show |E| ≤ 4*D from (riemann' h.sm h.supp h.der (by linarith : 1 ≤ x/U)).1)
  rw [e]
  unfold f a
  rw [add,add,add,← eval α (P u i) rfl bz,← eval α (P v j) rfl bz,← eval α (P w k) rfl bz]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) (t.trans_eq (by ring)))

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes.TypeIIPhysicalBridge
end
