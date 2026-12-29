import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.TypeIIPhysicalBridge

-- 已只读核对接口，未编译。带宽取整使用四分之一下界，除数估计统一放宽到 5000 * x ^ 4。
noncomputable section
open Matrix Finset Filter
open scoped MatrixGroups Classical SchwartzMap
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes
open TypeIIPhysicalBridge FareyGram

private theorem grow {a b : ℝ} (h : a < b) (c : ℝ) :
    ∀ᶠ x : ℝ in atTop, c*x^a ≤ x^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop c,
    eventually_gt_atTop (0:ℝ)] with x hx hp
  exact (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hp.le a)).trans_eq
    (by rw [← Real.rpow_add hp,sub_add_cancel])

private theorem shift {a b : ℝ} (h : a < b) (c : ℝ) :
    ∀ᶠ x : ℝ in atTop, c*x^a ≤ (x/16)^b := by
  filter_upwards [grow h (c*16^b),eventually_gt_atTop (0:ℝ)] with x hx hp
  rw [Real.div_rpow hp.le (by norm_num : (0:ℝ) ≤ 16),le_div_iff₀ (by positivity : 0 < (16:ℝ)^b)]
  linarith only [hx]

private theorem rootCount (a : SqMod) : (roots a.val).card ≤ a.val.divisors.card := by
  let S := roots a.val
  by_cases h : S.Nonempty
  · obtain ⟨z,hz⟩ := h
    let f (y : ProjectiveTuple a.val) (p : PairPrime a.val) := decide (y p = z p)
    have hi : Set.InjOn f S := by
      intro y hy w hw e
      funext p
      letI : Fact p.val.Prime := ⟨pairPrime_prime p⟩
      obtain ⟨i,hi,ei⟩ := (mem_filter.mp hy).2 p
      obtain ⟨j,hj,ej⟩ := (mem_filter.mp hw).2 p
      obtain ⟨k,hk,ek⟩ := (mem_filter.mp hz).2 p
      have t := congrFun e p
      simp only [f,decide_eq_decide,hi,hj,hk,Option.some.injEq] at t
      rw [hi,hj]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ei.trans ek.symm) with r | r <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ej.trans ek.symm) with s | s <;> grind
    calc
      _ ≤ (univ : Finset (PairPrime a.val → Bool)).card :=
        card_le_card_of_injOn f (fun _ _ => mem_univ _) hi
      _ = ∏ _p ∈ a.val.primeFactors, 2 := by
        simp [Fintype.card_fun,PairPrime,prod_const]
      _ ≤ _ := by
        rw [Nat.card_divisors a.property.ne_zero]
        refine prod_le_prod' fun p hp => ?_
        have : a.val.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
          (by simpa only [Nat.support_factorization] using hp)
        omega
  · change S.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]

variable {x t d U W : ℝ} {P : CorrelationFamily}

private def Cap (x t : ℝ) :=
  ∀ n : ℕ, (n:ℝ) ≤ 5000*x^4 → (n.divisors.card:ℝ) ≤ t

private theorem capAt (hd : 0 < d) : ∀ᶠ x : ℝ in atTop, Cap x (x^d) := by
  obtain ⟨c,hc0,hc⟩ := nat_divisors_card_le_rpow (show 0 < d/8 by positivity)
  filter_upwards [grow (show 4*(d/8) < d by linarith) (c*5000^(d/8)),
    eventually_gt_atTop (0:ℝ)] with x h hx
  intro n hn
  by_cases e : n = 0
  · subst n
    simpa using Real.rpow_nonneg hx.le d
  refine (hc n (by omega)).trans (le_trans ?_ h)
  rw [mul_assoc,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
    Real.rpow_natCast_mul hx.le,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5000) (by positivity : 0 ≤ x^4)]
  gcongr

private theorem discBound (hx : 1 ≤ x) (hw : W ≤ x) {s v : SL2Z}
    (hs : Cone ⌊Real.sqrt W⌋₊ s) (hv : Cone ⌊Real.sqrt W⌋₊ v) :
    ((disc (s⁻¹*v)).natAbs:ℝ) ≤ 5000*x^4 := by
  let L := ⌊Real.sqrt W⌋₊
  have hu := hs.u; have hb := hs.v; have iu := hv.u; have ib := hv.v
  unfold top at hu iu
  unfold bot at hb ib
  have a := hs.a; have b := hs.b; have c := hs.c; have e := hs.d
  have i := hv.a; have j := hv.b; have k := hv.c; have l := hv.d
  have h₁ : slSize s⁻¹ ≤ L := by
    obtain ⟨q,w,r,y⟩ := relative 1 s
    simp only [one_mul] at q w r y
    unfold slSize L
    rw [q,w,r,y]
    simp [Matrix.one_apply] <;> omega
  have h₂ : slSize v ≤ L := by unfold slSize L; omega
  let g := s⁻¹*v
  have hm : sl2MaxNorm g ≤ 2*x := by
    have h : slSize g ≤ 2*L*L := (size_mul _ _).trans (by gcongr)
    have r : (L:ℝ)^2 ≤ x := by
      have b : (L:ℝ) ≤ Real.sqrt x :=
        (Nat.floor_le (Real.sqrt_nonneg W)).trans (Real.sqrt_le_sqrt hw)
      exact (pow_le_pow_left₀ (by positivity) b 2).trans_eq (Real.sq_sqrt (by linarith))
    unfold sl2MaxNorm
    exact (Nat.cast_le.mpr h).trans (by push_cast; linarith)
  have q (i j) : (g i j:ℝ)^2 ≤ (2*x)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((entry_bound g i j).trans hm) 2
  change ((disc g).natAbs:ℝ) ≤ _
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,disc,rotDisc]
  push_cast
  rw [abs_of_nonneg (by positivity)]
  have r := pow_le_pow_left₀ (by positivity)
    (show (g 0 0:ℝ)^2+(g 0 1:ℝ)^2+(g 1 0:ℝ)^2+(g 1 1:ℝ)^2 ≤ 4*(2*x)^2 by
      linarith only [q 0 0,q 0 1,q 1 0,q 1 1]) 2
  linarith only [r,sq_nonneg ((g 0 0:ℝ)*g 1 1-(g 0 1:ℝ)*g 1 0),(by positivity : 0 ≤ x^4)]

private theorem sums {ι : Type} {s : Finset ι} {f : ι → ℝ} {b c : ℝ}
    (h : (s.card:ℝ) ≤ c) (hb : 0 ≤ b) (hf : ∀ i ∈ s, f i ≤ b) :
    ∑ i ∈ s, f i ≤ c*b := by
  refine (sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h hb

private theorem point (hx : 1 ≤ x) (ht : 1 ≤ t) (hc : Cap x t)
    (hq : (P.Q:ℝ) ≤ x) (hb : P.B ≤ t) (hm : P.w.M ≤ t)
    {u : ℕ} {r : Fin u} (hu : 1 < u) (hr : r ∈ quadraticRoots u)
    (ux : (u:ℝ) ≤ 2*x) :
    ‖linear P (typeIILiftNat u r)‖ ≤ 240*t^4*P.Q := by
  let g := typeIILiftNat u r
  let J (a : SqMod) := typeIIClasses a.val g
  have hp := P.Hnn; have mp := P.w.hM
  have tp : 0 < t := by linarith
  have xp : 0 < x := by linarith
  have hJ (a : SqMod) (ha : a ∈ P.mods) : ((J a).card:ℝ) ≤ t := by
    have aa : (a.val:ℝ) ≤ 2*P.Q := by exact_mod_cast (P.mod_mem ha).2
    have z : (J a).card ≤ rho (u*a.val) := by
      rw [typeII_rho_classes hu a.property]
      unfold J g
      rw [typeIILiftNat_eq hu]
      exact single_le_sum (f := fun s => (typeIIClasses a.val (typeIILift hu s)).card)
        (fun _ _ => Nat.zero_le _) hr
    refine (Nat.cast_le.mpr (z.trans (rho_le_divisor_count _))).trans (hc _ ?_)
    rw [Nat.cast_mul]
    linarith only [mul_le_mul ux (aa.trans (by linarith : 2*(P.Q:ℝ) ≤ 2*x))
      (Nat.cast_nonneg _) (by positivity),pow_le_pow_right₀ hx (by decide : 2 ≤ 4),sq_nonneg x]
  have pk : (∑ a ∈ P.mods, ∑ j ∈ J a, P.peak a (-(j.val:ZMod a.val))) ≤
      5*(P.w.K:ℝ)*(t*(t*(P.H*P.w.M))) := by
    unfold CorrelationFamily.peak
    conv_lhs => arg 2; ext a; rw [sum_comm]
    rw [sum_comm]
    refine sums (by exact_mod_cast P.w.card) (by positivity) ?_
    intro k hk
    let n := ((r.val:ℤ)+k*u)^2+1
    have hn : (n.natAbs:ℝ) ≤ 5000*x^4 := by
      have a : |(k:ℝ)| ≤ 2*P.w.K := by exact_mod_cast ((P.w.mem k).mp hk).2
      have b : (P.w.K:ℝ) ≤ 16*P.Q := by exact_mod_cast P.hQ
      have c : (r.val:ℝ) ≤ u := by exact_mod_cast r.isLt.le
      have y : |(r.val:ℝ)+k*u| ≤ 66*x^2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ r.val from Nat.cast_nonneg _),
          abs_of_nonneg (show (0:ℝ) ≤ u from Nat.cast_nonneg _)]
        nlinarith only [hx,c,ux,mul_le_mul (show |(k:ℝ)| ≤ 32*x by linarith) ux
          (Nat.cast_nonneg _) (by positivity)]
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      unfold n
      push_cast
      rw [abs_of_nonneg (by positivity),← sq_abs]
      linarith only [pow_le_pow_left₀ (abs_nonneg _) y 2,one_le_pow₀ (n:=4) hx]
    let S := P.mods.filter fun a => a.val ∈ n.natAbs.divisors
    have hs : (S.card:ℝ) ≤ t :=
      (Nat.cast_le.mpr (card_le_card_of_injOn Subtype.val
        (fun _ h => (mem_filter.mp h).2) Subtype.val_injective.injOn :
        S.card ≤ n.natAbs.divisors.card)).trans (hc _ hn)
    rw [← sum_subset (show S ⊆ P.mods from filter_subset _ _) (f := fun a =>
      ∑ j ∈ J a, if ((-k:ℤ):ZMod a.val) = -(j.val:ZMod a.val) then P.H*P.w.M else 0) ?_]
    · refine sums hs (by positivity) fun a ha =>
        sums (hJ a (mem_filter.mp ha).1) (by positivity) fun j _ => ?_
      split <;> first | exact le_rfl | positivity
    · intro a ha e
      refine sum_eq_zero fun j hj => if_neg fun h => e (mem_filter.mpr ⟨ha,?_⟩)
      have v := (typeII_hit_iff (by omega : 0 < u) a.property (coords hu hr)
        (j.val:ℤ)).mpr (mem_filter.mp hj).2
      rw [Nat.cast_mul] at v
      have w := (dvd_mul_left (a.val:ℤ) (u:ℤ)).trans v
      refine Nat.mem_divisors.mpr ⟨?_,Int.natAbs_ne_zero.mpr (by unfold n; positivity)⟩
      rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at w
      simp only [Int.cast_neg,neg_inj] at h
      unfold n
      push_cast at w ⊢
      rwa [h]
  have av : (∑ a ∈ P.mods, ∑ _j ∈ J a, 80*P.w.M) ≤ 2*(P.Q:ℝ)*(t*(80*P.w.M)) :=
    sums (by exact_mod_cast P.mod_card) (by positivity)
      fun a ha => sums (hJ a ha) (by positivity) (fun _ _ => le_rfl)
  unfold linear
  refine (norm_sum_le _ _).trans (le_trans (b := t*∑ a ∈ P.mods, ∑ j ∈ J a,
    (P.peak a (-(j.val:ZMod a.val)) + 80*P.w.M)) ?_ ?_)
  · rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [norm_mul,← Complex.ofReal_sum,alignment,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ((P.beta_le _ (mem_subtype.mp ha)).trans hb)
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => P.abs_peak ha _))
      (abs_nonneg _) tp.le
  simp only [sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add pk av) tp.le).trans ?_
  calc
    _ = 80*t^3*P.Q*P.w.M + 160*t^2*P.Q*P.w.M := by
      linear_combination 5*t^3*P.w.M*P.HK
    _ ≤ 80*t^3*P.Q*t + 160*t^3*P.Q*t := by
      have := pow_le_pow_right₀ ht (by decide : 2 ≤ 3)
      gcongr
    _ = _ := by ring

private def lev (x : ℝ) := ⌈2*Real.log x/Real.log 2⌉₊+10

private structure Room (x d t : ℝ) : Prop where
  hd : 0 < d
  hx : 64 ≤ x
  ht : 50000 ≤ t
  tx : t ≤ x
  cap : Cap x t
  log : 1+4*Real.log x ≤ t
  levs : (lev x:ℝ) ≤ t^2
  cut : t^100 ≤ (x/16)^(d/800)
  exp : (x^2)^(d/10000) ≤ t^20
  sh : 320*(shearFactor (windowJ 6):ℝ) ≤ t
  ref : refConst (windowJ 6) ≤ t
  ca : (concrete_lemma2_autocorrelation_bound (η := d/10000) (by positivity)).choose ≤ t
  cn : ((windows 6).card:ℝ) ≤ t
  win : ∀ k ∈ windows 6, multiplier k ≤ t ∧ multiplier k^(3/2:ℝ) ≤ t

private theorem roomy (hd : 0 < d) (hu : d ≤ 1/20) :
    ∀ᶠ x : ℝ in atTop, Room x d (x^(d/100000)) := by
  let e := d/100000
  have ep : 0 < e := by unfold e; positivity
  have h := (tendsto_rpow_atTop ep).eventually_ge_atTop
  have w : ∀ᶠ x : ℝ in atTop, ∀ k ∈ windows 6,
      multiplier k ≤ x^e ∧ multiplier k^(3/2:ℝ) ≤ x^e :=
    (eventually_all_finset _).mpr fun k _ => (h _).and (h _)
  filter_upwards [eventually_ge_atTop (64:ℝ),h 50000,capAt ep,
    (isLittleO_log_rpow_atTop ep).def (show (0:ℝ) < 1/10 by norm_num),
    h (2/Real.log 2),shift (show e*100 < d/800 by unfold e; linarith) 1,
    h (320*(shearFactor (windowJ 6):ℝ)),h (refConst (windowJ 6)),
    h (concrete_lemma2_autocorrelation_bound (η := d/10000) (by positivity)).choose,
    h ((windows 6).card:ℝ),w] with x hx ht hc hl hz hk hs hr ha hn hw
  have xp : 0 < x := by linarith
  have lx := Real.log_nonneg (show 1 ≤ x by linarith)
  change ‖Real.log x‖ ≤ 1/10*‖x^e‖ at hl
  rw [Real.norm_of_nonneg lx,Real.norm_of_nonneg (by positivity)] at hl
  refine ⟨hd,hx,ht,?_,hc,by linarith only [ht,hl],?_,?_,?_,hs,hr,ha,hn,hw⟩
  · exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
      (show e ≤ 1 by unfold e; linarith)).trans_eq (Real.rpow_one x)
  · have s := Nat.ceil_lt_add_one (show 0 ≤ 2*Real.log x/Real.log 2 from
      div_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
    unfold lev
    push_cast
    have vl := mul_le_mul_of_nonneg_left hz lx
    rw [← mul_div_assoc,mul_comm (Real.log x) 2] at vl
    nlinarith only [s,ht,vl,
      mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ x^e)]
  · rw [← Real.rpow_mul_natCast xp.le]
    push_cast
    rwa [one_mul] at hk
  · rw [← Real.rpow_natCast_mul xp.le,← Real.rpow_mul_natCast xp.le]
    push_cast
    apply le_of_eq
    congr 1
    ring

private theorem dyBound (hx : 64 ≤ x) :
    x^2 < (2:ℝ)^lev x := by
  have hp : 0 < x := by linarith
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine (Real.log_lt_log_iff (by positivity : 0 < x^2) (by positivity : 0 < (2:ℝ)^lev x)).mp ?_
  rw [Real.log_pow,Real.log_pow,lev]
  push_cast
  linarith [(div_le_iff₀ h).mp (Nat.le_ceil (2*Real.log x/Real.log 2))]

private theorem capSup (hc : Cap x t) {n : ℕ} (h : (n:ℝ) ≤ 5000*x^4) :
    (divCap n:ℝ) ≤ t := by
  obtain ⟨m,hm,he⟩ := sup_mem_of_nonempty (f := fun k : ℕ => k.divisors.card)
    (show (range (n+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
  unfold divCap
  rw [← he]
  exact hc m ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hm))).trans h)

private theorem atDepth (r : Room x d t) (hq : (P.Q:ℝ) ≤ x) (hh : P.H^2 ≤ x)
    (hb : P.B ≤ t) (hm : P.w.M ≤ t) (rr : P.rare ≤ t^5)
    (J : ℕ) (hj : 320*(shearFactor J:ℝ) ≤ t) :
      let m := refDepth J (P.H^2)
      P.boxFactor (2^m)*P.generic (2^m)^2*t + 1012*P.rare^2*m ≤ t^16 := by
    intro m
    have ht := r.ht; have hp : 0 < t := by linarith
    have h1 : 1 ≤ x := by linarith [r.hx]
    have t1 : 1 ≤ t := by linarith
    have bp := P.hB; have mp := P.w.hM
    have h2 : ((2^m:ℕ):ℝ) ≤ x^2 :=
      (depth_le J (one_le_pow₀ P.Hge)).trans (by
        rw [sq x]; exact mul_le_mul (hj.trans r.tx) hh (sq_nonneg _) (by linarith))
    push_cast at h2
    have ml : (m:ℝ) ≤ t^2 := by
      have v := Real.log_le_log (by positivity) h2
      rw [Real.log_pow,Real.log_pow] at v
      push_cast at v
      refine le_trans (b := 2*Real.log x/Real.log 2)
        ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr v) (le_trans ?_ r.levs)
      unfold lev
      push_cast
      linarith [Nat.le_ceil (2*Real.log x/Real.log 2)]
    have c : (divCap (P.limit (2^m)):ℝ) ≤ t := by
      apply capSup r.cap
      have b : (P.w.K:ℝ) ≤ 16*P.Q := by exact_mod_cast P.hQ
      unfold CorrelationFamily.limit
      push_cast
      calc
        _ ≤ (x^2)^2+1+(33*x)^2*x^2 := by gcongr <;> linarith only [b,hq,h1]
        _ ≤ _ := by linarith only [one_le_pow₀ (n:=4) h1]
    have f : P.boxFactor (2^m) ≤ t^2 := by
      unfold CorrelationFamily.boxFactor
      nlinarith only [ht,c]
    have g : P.generic (2^m) ≤ t^6 := by
      unfold CorrelationFamily.generic
      calc
        _ ≤ t^2*t^2*t^2 := by
          have q : 38400+6400*(divCap (P.limit (2^m)):ℝ) ≤ t^2 := by nlinarith only [ht,c]
          gcongr
        _ = _ := by ring
    have z : 0 ≤ P.generic (2^m) := by unfold CorrelationFamily.generic; positivity
    have y : 0 ≤ P.rare := by unfold CorrelationFamily.rare; positivity
    calc
      _ ≤ t^2*(t^6)^2*t + 1012*(t^5)^2*t^2 := by gcongr
      _ ≤ t^16 := by
        linarith only [pow_nonneg hp.le 15,pow_le_pow_right₀ t1 (by decide : 12 ≤ 15),
          mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ t^15)]

private theorem charges (r : Room x d t) (hq : (P.Q:ℝ) ≤ x) (hh : P.H^2 ≤ x)
    (hb : P.B ≤ t) (hm : P.w.M ≤ t) (hv : P.w.variation ≤ t) :
    minorCost P ≤ t^100 ∧ (∀ G : ℝ, P.H^2 ≤ G → G ≤ x → mainCost P d r.hd G ≤ t^100) ∧
    meanCost P ≤ t^100 ∧ P.rare ≤ t^100 := by
  have hx := r.hx; have ht := r.ht
  have h1 : 1 ≤ x := by linarith
  have t1 : 1 ≤ t := by linarith
  have hp : 0 < t := by linarith
  have bp := P.hB; have mp := P.w.hM
  have vp : 0 ≤ P.w.variation := sum_nonneg fun _ _ => abs_nonneg _
  have p := P.Qpos
  have q1 : 1 ≤ (P.Q:ℝ) := by exact_mod_cast (show 1 ≤ P.Q from Nat.cast_pos.mp p)
  have rr : P.rare ≤ t^5 := by
    unfold CorrelationFamily.rare
    calc
      _ ≤ t*t^2*t^2 := by gcongr <;> linarith only [ht]
      _ = _ := by ring
  have aux := atDepth r hq hh hb hm rr
  have log (z : ℝ) (hz : 0 < z) (h : z ≤ x^4) : 1+Real.log z ≤ t := by
    have a := Real.log_le_log hz h
    rw [Real.log_pow] at a
    push_cast at a
    linarith [r.log]
  refine ⟨?_,?_,?_,rr.trans (pow_le_pow_right₀ t1 (by decide))⟩
  · have b := aux 0 (by norm_num [shearFactor]; linarith)
    have f : 0 ≤ P.boxFactor (2^depth P) := by unfold CorrelationFamily.boxFactor; positivity
    unfold minorCost
    refine le_trans ?_ (b.trans (pow_le_pow_right₀ t1 (by decide : 16 ≤ 100)))
    dsimp only [depth] at f ⊢
    linarith only [mul_le_mul_of_nonneg_right (show 1280 ≤ t by linarith)
      (mul_nonneg f (sq_nonneg (P.generic (2^refDepth 0 (P.H^2)))))]
  · intro G hg hG
    have gp := zero_lt_one.trans_le ((one_le_pow₀ P.Hge).trans hg)
    have e : P.energyBound (windowJ 6) ≤ t*t^16 := by
      unfold CorrelationFamily.energyBound
      have b := aux _ r.sh
      refine mul_le_mul r.ref ?_ ?_ hp.le
      · refine le_trans ?_ b
        have f (n) : 0 ≤ P.boxFactor n := by unfold CorrelationFamily.boxFactor; positivity
        exact add_le_add (mul_le_mul_of_nonneg_left r.sh (mul_nonneg (f _) (sq_nonneg _))) le_rfl
      · unfold CorrelationFamily.boxFactor; positivity
    have a : (P.H^2*P.H^2)^(d/10000) ≤ t^20 :=
      (Real.rpow_le_rpow (by positivity) (show P.H^2*P.H^2 ≤ x^2 by rw [sq x]; gcongr)
        (by have := r.hd; positivity : 0 ≤ d/10000)).trans r.exp
    unfold mainCost
    refine le_trans (b := t*t^40) (sums r.cn (by positivity) ?_)
      (by rw [← pow_succ']; exact pow_le_pow_right₀ t1 (by decide))
    intro k hk
    have m : 0 ≤ multiplier k := by unfold multiplier; positivity
    have cf := (concrete_lemma2_autocorrelation_bound (η := d/10000) (by linarith [r.hd])).choose_spec.1
    have h := windowR_ge gp.le k
    have l := log _ (pow_pos (gp.trans_le h) 2) (by
      calc
        _ ≤ (x*x)^2 := pow_le_pow_left₀ (gp.trans_le h).le
          (mul_le_mul (((r.win k hk).1).trans r.tx) hG gp.le (by linarith)) 2
        _ = _ := by ring)
    have y := P.energyBound_nn (windowJ 6)
    have z := Real.log_nonneg (one_le_pow₀ (n:=2) (((one_le_pow₀ P.Hge).trans hg).trans h))
    calc
      _ ≤ t*t*t^20*(t*t^16)*t := by
        have := r.ca
        have v := (r.win k hk).2
        gcongr
      _ = _ := by ring
  · have q : P.tau ≤ t := capSup (n := 2*P.Q) r.cap (by
      push_cast
      linarith [show x ≤ x^4 by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 4)])
    have l := log _ (by positivity : 0 < 2*(P.Q:ℝ)) (by
      nlinarith only [hx,hq,pow_le_pow_right₀ h1 (by decide : 2 ≤ 4)])
    have v : P.w.M+P.w.variation ≤ t^2 := by nlinarith only [ht,hm,hv]
    have w : P.haarBound P.w.variation ≤ t^20 := by
      have y := P.tau_nn
      have u := Real.log_nonneg (by linarith only [q1] : 1 ≤ 2*(P.Q:ℝ))
      unfold CorrelationFamily.haarBound CorrelationFamily.haarCoeff PhysicalBand.cost
      calc
        _ ≤ t*t*(t*t^4*t^2*(t*(t^2)^2)^2)*t := by gcongr <;> linarith
        _ = _ := by ring
    have hhb : 0 ≤ P.haarBound P.w.variation := by
      have y := P.tau_nn
      have u := Real.log_nonneg (by linarith only [q1] : 1 ≤ 2*(P.Q:ℝ))
      unfold CorrelationFamily.haarBound CorrelationFamily.haarCoeff PhysicalBand.cost
      positivity
    unfold meanCost
    refine le_trans (b := t*t^23) (sums r.cn (by positivity) ?_)
      (by rw [← pow_succ']; exact pow_le_pow_right₀ t1 (by decide))
    intro k hk
    have m : 0 ≤ multiplier k := by unfold multiplier; positivity
    have i := (r.win k hk).1
    calc
      40 * P.haarBound P.w.variation * multiplier k ^ 2
          ≤ t * t ^ 20 * t ^ 2 := by
        have h40 : (40 : ℝ) ≤ t := by linarith only [ht]
        have h1' : 40 * P.haarBound P.w.variation ≤ t * t ^ 20 :=
          mul_le_mul h40 w hhb (by positivity)
        exact mul_le_mul h1' (pow_le_pow_left₀ m i 2) (sq_nonneg _) (by positivity)
      _ = _ := by ring

private theorem rowCost (r : Room x d t) {M : ℝ}
    (s : Scale P (x/16) d U M W ((x/16)^(d/800)) (lev x))
    (hw : 4*W < U) (ux : U ≤ x) (qx : (P.Q:ℝ) ≤ x) (hb : P.B ≤ t) (hm : P.w.M ≤ t)
    (he : 6600*t*(x/16)^(-(d/200)) ≤ (x^(-(d/600)))^2)
    {α : ℕ → ℂ} (ha : ∀ n, ‖α n‖ ≤ 1) : cost U α P ≤ x^(1-d/600) := by
  have hx := r.hx
  have xp : 0 < x := by linarith
  have ht := r.ht
  have ht1 : 1 ≤ t := by linarith
  have t0 : 0 < t := by linarith
  have up := s.hu
  have h := zero_lt_one.trans_le P.Hge
  have hu : 1 < U := by linarith [s.hw]
  let S := (typeIIBox U).sigma quadraticRoots
  let F (p : Σ n, Fin n) := typeIILiftNat p.1 p.2
  have u {m} (e : m ∈ typeIIBox U) : 1 < m := by exact_mod_cast hu.trans_le (box e).1
  have hi : Set.InjOn F S := by
    rintro ⟨a,b⟩ i ⟨c,e⟩ j k
    obtain ⟨l,m⟩ := mem_sigma.mp i
    obtain ⟨v,w⟩ := mem_sigma.mp j
    obtain ⟨ac,z⟩ := inject (u l) (u v) m w k
    dsimp only at ac z
    subst c
    exact congrArg (fun r : Fin a => (⟨a,r⟩ : Σ n, Fin n)) (Fin.ext z)
  have b : (S.card:ℝ) ≤ 3*U*t := by
    unfold S
    rw [card_sigma,Nat.cast_sum]
    have hx24 : x^2 ≤ x^4 := pow_le_pow_right₀ (show 1 ≤ x by linarith) (by decide : 2 ≤ 4)
    refine sums ?_ t0.le fun n i => (Nat.cast_le.mpr (rho_le_divisor_count n)).trans
      (r.cap n (by nlinarith only [hx,ux,(box i).2,hx24]))
    rw [typeIIBox,Nat.card_Ico]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*U)])
  have y : 4*Real.sqrt U < (2:ℝ)^lev x := by
    refine lt_trans ?_ (dyBound hx)
    nlinarith only [hx,ux,Real.sq_sqrt up.le,sq_nonneg (Real.sqrt U-1)]
  have z := typeII_linear_form_l2_saving P s y
    (r.levs.trans ((pow_le_pow_right₀ ht1 (by decide : 2 ≤ 100)).trans r.cut)) le_rfl (S.image F)
    (by rintro _ i; obtain ⟨p,j,rfl⟩ := mem_image.mp i
        exact row s.hw hw (mem_sigma.mp j).1 (mem_sigma.mp j).2)
    (by rintro _ i; obtain ⟨p,j,rfl⟩ := mem_image.mp i
        obtain ⟨l,m⟩ := mem_sigma.mp j
        refine (point (by linarith) ht1 r.cap qx hb hm (u l) m (by linarith [(box l).2])).trans
          (mul_le_mul_of_nonneg_right (le_trans ?_ r.cut) (Nat.cast_nonneg _))
        linarith only [pow_nonneg t0.le 4,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ t^4),
          pow_le_pow_right₀ ht1 (by decide : 5 ≤ 100)])
  rw [sum_image hi] at z
  have a := norm_weighted_sum_le_of_l2_bound S (fun p => α p.1) (fun p => linear P (F p))
    zero_le_one (fun p _ => ha _) z
  rw [one_mul,← Real.sqrt_mul (Nat.cast_nonneg _)] at a
  unfold cost
  rw [one_div,inv_mul_le_iff₀ h,show 1-d/600 = 1+ -(d/600) by ring,Real.rpow_add xp,Real.rpow_one]
  simp only [S,sum_sigma,F,← mul_sum] at a
  refine a.trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  calc
    _ ≤ 3*U*t*(2200*U*(P.Q:ℝ)^2*(x/16)^(-(d/200))) := by gcongr
    _ = (U*P.Q)^2*(6600*t*(x/16)^(-(d/200))) := by ring
    _ ≤ (P.H*x)^2*(x^(-(d/600)))^2 := by
      have v : U*P.Q ≤ P.H*x := by linarith only [s.hhi,mul_pos h xp]
      gcongr
    _ = _ := by ring

private theorem fitCost {Q R A D B : ℝ} {α β : ℕ → ℂ} {Φ : ℕ → ℝ}
    (r : Room x d t) (hu : 1 < U) (hq : 1 ≤ Q) (ux : U ≤ x)
    (lo : x ≤ 4*U*Q) (hi : U*Q ≤ 4*R) (hl : 64 ≤ x/U)
    (hs : 64*(x/16)^d ≤ x/U) (hz : 4 < (x/16)^(d/2))
    (hq2 : 1048576*(Q^2*(R/x)^2) ≤ (x/16)^(1-d))
    (he : 6600*t*(x/16)^(-(d/200)) ≤ (x^(-(d/600)))^2)
    (ha : ∀ n, ‖α n‖ ≤ 1) (a : A ≤ t) (b : B ≤ t) (v : 30*(A+D) ≤ t)
    (f : Fits Q (x/U) A D B β Φ P) : cost U α P ≤ x^(1-d/600) := by
  obtain ⟨eq,_,be,k,l,me,ve⟩ := f
  have hx := r.hx; have ht := r.ht; have hd := r.hd
  have up : 0 < U := by linarith
  have xp : 0 < x := by linarith
  have yh : 1 ≤ x/16 := by linarith only [hx]
  have yp := zero_lt_one.trans_le yh
  have q : 1 ≤ (P.Q:ℝ) := by rw [eq]; exact hq.trans (Nat.le_ceil _)
  have ql : Q ≤ (P.Q:ℝ) := by rw [eq]; apply Nat.le_ceil
  have qt : (P.Q:ℝ) ≤ 2*Q := by rw [eq]; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Q)]
  have h := P.Hge
  have hp := zero_lt_one.trans_le h
  have q0 := P.Qpos
  have uk : x/U ≤ 4*P.w.K := by
    linarith only [hl,Nat.lt_floor_add_one (x/U/2),(show (⌊x/U/2⌋₊:ℝ) ≤ P.w.K by exact_mod_cast k)]
  have ku : (P.w.K:ℝ) ≤ 2*(x/U) :=
    (Nat.cast_le.mpr l).trans (by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x/U)])
  have low : P.H*(x/16)/4 ≤ U*P.Q := by
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ up).mp uk) hp.le,
      congrArg (fun z => z*U) P.HK]
  have high : U*P.Q ≤ 4*P.H*(x/16) := by
    rw [← mul_div_assoc] at ku
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ up).mp ku) hp.le,
      congrArg (fun z => z*U) P.HK,mul_pos hp xp]
  have short : P.H*(x/16)^d ≤ P.Q := by
    linarith only [mul_le_mul_of_nonneg_left (hs.trans uk) hp.le,P.HK]
  have big : P.H ≤ 512*(R/x) := by
    rw [← mul_div_assoc,le_div_iff₀ xp]
    linarith only [low,hi,mul_le_mul_of_nonneg_left qt up.le]
  have sqb : (P.Q:ℝ)^2*P.H^2 ≤ (x/16)^(1-d) := by
    refine le_trans ?_ hq2
    calc
      _ ≤ (2*Q)^2*(512*(R/x))^2 := by gcongr
      _ = _ := by ring
  let M := P.H^2*(x/16)^(d/2)
  have m : 4 < M := hz.trans_le (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h))
  have mp : 0 < M := by linarith
  have z : (P.Q:ℝ)^2*(M*(x/16)^(d/50)) ≤ x/16 := by
    unfold M
    rw [mul_assoc (P.H^2),← Real.rpow_add yp,← mul_assoc]
    refine (mul_le_mul sqb (Real.rpow_le_rpow_of_exponent_le yh
      (show d/2+d/50 ≤ d by linarith)) (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add yp,sub_add_cancel,Real.rpow_one]
  have mz := Real.one_le_rpow (x := x/16) yh (show 0 ≤ d/50 by positivity)
  have mq : M*P.Q ≤ x/16 := le_trans (by
    linarith only [mul_le_mul_of_nonneg_left (show (P.Q:ℝ) ≤ (P.Q:ℝ)^2 by nlinarith only [q]) mp.le,
      mul_le_mul_of_nonneg_left mz (by positivity : 0 ≤ (P.Q:ℝ)^2*M)]) z
  have mu : M ≤ U := le_of_mul_le_mul_right (by
    linarith only [mq,lo,mul_le_mul_of_nonneg_left ql up.le,xp]) q0
  have mg : M*(x/16)^(d/50) ≤ x :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ q)).trans (z.trans (by linarith))
  have hh : P.H^2 ≤ x := (le_mul_of_one_le_right (sq_nonneg _) (by linarith : 1 ≤ (x/16)^(d/2))).trans (mu.trans ux)
  have qx : (P.Q:ℝ) ≤ x := by linarith only [xp,mq,le_mul_of_one_le_left q0.le (show 1 ≤ M by linarith)]
  have ww : 4*(U/M) < U := by rw [← mul_div_assoc,div_lt_iff₀ mp]; nlinarith only [up,m]
  have pb := be.le.trans b
  have pm := me.le.trans a
  obtain ⟨sm,la,mean,ra⟩ := charges r qx hh pb pm (ve.trans v)
  have tk : t ≤ (x/16)^(d/800) := le_trans (by
    simpa using pow_le_pow_right₀ (show 1 ≤ t by linarith) (by decide : 1 ≤ 100)) r.cut
  refine rowCost r (M := M) (W := U/M) ⟨yh,hd,up,(one_le_div mp).mpr mu,
    by linarith only [ht,tk],mul_div_cancel₀ _ mp.ne',rfl,low,high,sqb,short,
    mg.trans_lt (lt_trans (by nlinarith only [hx] : x < x^2) (dyBound hx)),sm.trans r.cut,
    fun G i j => (la G i (j.trans mg)).trans r.cut,mean.trans r.cut,ra.trans r.cut,?_,?_⟩ ww ux qx pb pm he ha
  · intro c hc
    refine (Nat.cast_le.mpr (rootCount c)).trans ((r.cap _ ?_).trans tk)
    have i : (c.val:ℝ) ≤ 2*P.Q := by exact_mod_cast (P.mod_mem hc).2
    nlinarith only [i,hx,qx,pow_le_pow_right₀ (show 1 ≤ x by linarith) (by decide : 2 ≤ 4)]
  · intro i j hi hj
    exact (r.cap _ (discBound (by linarith) (by linarith only [ww,ux,(one_le_div mp).mpr mu]) hi hj)).trans tk

set_option maxHeartbeats 800000 in
theorem extended_squarefree_typeII_holds : ExtendedSquarefreeTypeIIHypothesis := by
  intro δ hδ w hw
  let d := min (δ/2) (1/20)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have dd : d ≤ δ/2 := min_le_left _ _
  let e := d/100000
  have h := (tendsto_rpow_atTop (show 0 < e by unfold e; positivity)).eventually_ge_atTop
  obtain ⟨A,D,hA⟩ := weights w hw
  obtain ⟨B,hB⟩ := moduli
  obtain ⟨C,hC,hc⟩ := nat_divisors_card_le_rpow (show 0 < δ/16 by positivity)
  obtain ⟨F,_,hf⟩ := typeII_affine_shift_reduction hδ w hw
  refine ⟨d/1000,1,by positivity,zero_le_one,?_⟩
  have tn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hf,tn.eventually (roomy hd (min_le_right _ _)),tn.eventually (h A),
    tn.eventually (h B),tn.eventually (h (30*(A+D))),
    tn.eventually (grow (show d < δ by linarith) 64),
    tn.eventually (shift (show 0 < d/2 by positivity) 5),
    tn.eventually (shift (show 1-δ < 1-d by linarith) 1048576),
    tn.eventually (grow (show (6:ℝ)/5 < 2 by norm_num) 32),
    tn.eventually (grow (show e+ -(d/200) < -(d/600)*2 by unfold e; linarith) (6600/16^(-(d/200)))),
    tn.eventually (grow (show 1-δ+δ/8 < 1-d/600 by linarith) (16*B*D*C)),
    tn.eventually (grow (show 1-δ/4 < 1-d/1000 by linarith) (2*F)),
    tn.eventually (grow (show e+(1-d/600) < 1-d/1000 by unfold e; linarith) 32)]
    with n af r a b v gs gz gq g2 ge gr gf gl
  let X := (n:ℝ)
  have hx : 64 ≤ X := r.hx
  have xp : 0 < X := by linarith
  have x1 : 1 ≤ X := by linarith
  intro R U Q xr rx hu hq lo hi lower sh ut α β ha hb
  have up : 0 < U := by linarith
  have ux := ut.trans ((Real.rpow_le_rpow_of_exponent_le x1 (by linarith : 1-δ ≤ 1)).trans_eq (Real.rpow_one _))
  have q2 : Q^2 ≤ X := (le_mul_of_one_le_right (sq_nonneg _)
    (one_le_pow₀ ((one_le_div xp).mpr xr))).trans (sh.trans
      ((Real.rpow_le_rpow_of_exponent_le x1 (by linarith : 1-δ ≤ 1)).trans_eq (Real.rpow_one _)))
  have qx : Q ≤ X := by nlinarith only [hq,q2]
  have u : 1 < U := by
    by_contra! i
    have y : X ≤ 4*Q := by nlinarith only [i,hq,xr,lo]
    nlinarith only [hx,q2,pow_le_pow_left₀ xp.le y 2]
  have s : 64*(X/16)^d ≤ X/U := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by linarith : X/16 ≤ X) hd.le) (by norm_num : (0:ℝ) ≤ 64)).trans (gs.trans ?_)
    rw [le_div_iff₀ up]
    exact (mul_le_mul_of_nonneg_left ut (by positivity : 0 ≤ X^δ)).trans_eq
      (by rw [← Real.rpow_add xp,show δ+(1-δ) = 1 by ring,Real.rpow_one])
  have l : 64 ≤ X/U := by linarith [Real.one_le_rpow (by linarith : 1 ≤ X/16) hd.le]
  have k : ⌈X/U⌉₊ ≤ 16*⌈Q⌉₊ := Nat.ceil_le.mpr (by
    push_cast
    rw [div_le_iff₀ up]
    linarith only [lo,xr,xp,mul_le_mul_of_nonneg_right (Nat.le_ceil Q) up.le])
  have j : 8*U*Q ≤ X^2 := by
    rw [Real.rpow_two] at g2
    linarith only [hi,rx,g2]
  have z : 4 < (X/16)^(d/2) := by rw [Real.rpow_zero] at gz; linarith
  have m : 6600*X^e*(X/16)^(-(d/200)) ≤ (X^(-(d/600)))^2 := by
    rw [Real.div_rpow xp.le (by norm_num : (0:ℝ) ≤ 16),← Real.rpow_mul_natCast xp.le]
    push_cast
    rw [Real.rpow_add xp] at ge
    convert ge using 1 <;> ring
  have al := typeII_separated_reduction w hw (x := X) (P := R) xp hu hq
    (by positivity : 0 ≤ 4*X^(1-d/600)) (by
      intro H i Φ o f g p q
      have hφ := hB U R Φ o
      obtain ⟨I,J,K,c₁,c₂,c₃,le⟩ := bridge (α := f) hδ hC hc u hq xp j l k (hA H i) Φ g p q hφ
      have c (P) := fitCost (P := P) (β := g) (Φ := Φ) r u hq ux
        (by linarith) hi l s z ((mul_le_mul_of_nonneg_left sh (by norm_num : (0:ℝ) ≤ 1048576)).trans gq)
        m p a b v
      have bn := (abs_nonneg _).trans (hφ 0)
      have dn := (abs_nonneg _).trans ((hA H i).der 0)
      have ri : 16*B*D*C*U*X^(δ/8) ≤ X^(1-d/600) := by
        have gr' : 16*B*D*C*(X^(1-δ)*X^(δ/8)) ≤ X^(1-d/600) := by
          rwa [Real.rpow_add xp] at gr
        have hbn : 0 ≤ 16*B*D*C := by positivity
        calc
          16*B*D*C*U*X^(δ/8) = 16*B*D*C*(U*X^(δ/8)) := by ring
          _ ≤ 16*B*D*C*(X^(1-δ)*X^(δ/8)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ut (by positivity)) hbn
          _ ≤ X^(1-d/600) := gr'
      linarith only [le,c I c₁,c J c₂,c K c₃,ri]) α β ha hb
  have logs : Real.log (2*U)+Real.log (2*Q) ≤ X^e := by
    have i := Real.log_le_log (by positivity : 0 < 2*U) (by nlinarith only [hx,ux] : 2*U ≤ X^2)
    have j := Real.log_le_log (by positivity : 0 < 2*Q) (by nlinarith only [hx,qx] : 2*Q ≤ X^2)
    rw [Real.log_pow] at i j
    push_cast at i j
    linarith only [i,j,r.log]
  have aff := af R U Q xr rx hu hq lo hi lower sh ut α β ha hb
  have horig : ‖typeIIOriginalSum w X R U Q α β‖ ≤ 1*X^(1-d/1000) := by
    refine (norm_le_insert' _ (typeIIAlignedSum (fun t => (w t).re) X R U Q α β)).trans ?_
    rw [Real.rpow_add xp] at gl
    linarith only [aff,al,gl,gf,mul_le_mul_of_nonneg_right logs (by positivity : 0 ≤ X^(1-d/600))]
  simpa only [typeIIOriginalSum,typeIIBox,typeIISqBox,X,Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast] using horig

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes
end
