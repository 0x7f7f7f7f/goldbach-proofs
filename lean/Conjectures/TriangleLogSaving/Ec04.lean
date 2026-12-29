import Mathlib
import Conjectures.TriangleLogSaving.Bg01

open Finset Filter TLS01
open scoped Classical

noncomputable section
namespace EC04

/- Adapted from the Goldbach Proofs community's BG01 module
   (lean/Conjectures/TriangleLogSaving/Bg01.lean, Apache-2.0).
   The two lemmas below strengthen TLS01.assemble and TLS01.many_dense
   by keeping the lower bound on x + 3*y from the source interval for y. -/

set_option maxHeartbeats 1600000 in
lemma assemble_local {D J T P : ℕ} {c C : ℝ} (hD : D = 2^(J+2)) (hd : 0 < D) (hj : 0 < J)
    (hp : 0 < P) (ht : 1000 ≤ T) (hD' : D ≤ T) (hP : P ≤ T) (hj' : J ≤ T)
    (hlarge : Large T) (htc : (4:ℝ)*(900*(D:ℝ))^16 < Real.log T)
    (hb : bound D T ≤ T^321)
    (hc : 0 < c) (hcT : 1 ≤ c*T) (hCT : 1 ≤ C*T)
    (hPC : 2000000000000*(D:ℝ)^3*P.totient ≤ c*P)
    (hcj : 1000000000000000 ≤ c*J)
    {R S : Finset ℕ} (hr : R ⊆ band T 229 1 0) (hR : Band T R) (hr' : 1/4096 ≤ density R)
    (hs : S ⊆ band T 216 1 0) (hS : Band T S) (hs' : 1/4096 ≤ density S)
    (hs1 : density S ≤ 1)
    {a : ℕ} {X U : Finset ℕ}
    (hcard : c*(T:ℝ)^320 ≤ (D:ℝ)*X.card*Real.log T)
    (hx : ∀ x ∈ X, Row T x ∧ x ≡ a [MOD D])
    (hu : Sources T D P C a X U) :
    ∃ (k : ℕ) (S : Finset (ℕ × ℕ)),
      c*C/(65536*J*D) * ((T:ℝ)^320)^2 ≤ S.card * Real.log T ^ 2 ∧
      ∀ z ∈ S, 3 * gridY D T ≤ z.1 ∧ Outcome D T z.1 ∧ Pattern z.1 k z.2 := by
  let N := T^320
  let Y := gridY D T
  let K := shifts J
  have hcardK : K.card = J := shifts_size J
  have hkc : 0 < K.card := by rwa [hcardK]
  have hlog : 4 ≤ Real.log T := (by norm_num : (4:ℝ) ≤ 400).trans hlarge.1
  have hlog' : 0 ≤ Real.log T := by linarith
  have hd' : (0:ℝ) < D := by positivity
  have ht' : (D:ℝ) ≤ T := by exact_mod_cast hD'
  have ht1 : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hgrid : 100*(D*N) ≤ Y := by rw [← Nat.mul_assoc]; exact grid_big hd T
  have hN : N ≤ D*N := Nat.le_mul_of_pos_left _ hd
  have hy : Y+N ≤ T^321 := le_trans (by change Y+N ≤ 4*Y;omega) hb
  have hk (l : ℕ) (h : l ∈ K) : 0 < l ∧ l ≤ T ∧ l*(40*N) ≤ Y := by
    obtain ⟨hl,_,_,hle⟩ := shift_props h
    rw [← hD] at hle
    have h1 := Nat.mul_le_mul_right N (by omega : l ≤ D)
    exact ⟨hl,by omega,by nlinarith only [h1,hgrid,Nat.zero_le (D*N)]⟩
  have hap : X ⊆ ap N D a := by
    intro x h
    obtain ⟨⟨h1,_⟩,h2⟩ := hx x h
    have h3 : x ≤ 32*N := (mem_Icc.mp h1).2
    have hn : 0 < N := by unfold N; positivity
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h2⟩
  have hod : ∀ d : ℕ, ¬ 2 ∣ d → D.Coprime d := by
    intro d h
    rw [hD]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left _
  have hU : U ⊆ Icc Y (Y+N) := fun y h => (hu.2.1 y h).1
  have hX' := size_rate ht (Nat.cast_nonneg _) hcT ht' hcard
  have hU' := size_rate ht (Nat.cast_nonneg _) hCT ht1
    (by rw [one_mul];exact hu.1 : C*(T:ℝ)^320 ≤ 1*(U.card:ℝ)*Real.log T)
  have hF := fluctuation_bound (by omega : 100 ≤ T) hS hs1 (show N = T^320 from rfl) hk hy hU hd hD' hod hap
    (fun x h => (hx _ h).1.2.1)
  have hJ' : (K.card:ℝ) ≤ T := by exact_mod_cast (hcardK.trans_le hj')
  have hJc : 1000000000000000 ≤ c*K.card := by rw [hcardK]; exact hcj
  have hN' : (N:ℝ) = (T:ℝ)^320 := Nat.cast_pow T 320
  rw [hN'] at hF
  have hC := rates ht hc (Nat.cast_nonneg X.card) hcard hU' hd' ht' (by positivity) hJ' hJc
    hlog (harmonicOdd_ge (by omega)) (by positivity) hF
  obtain ⟨l,hl,hl'⟩ := combine_pairs ht hR hr' hs' hkc
    (fun l h => ⟨(hk l h).1,(hk l h).2.2⟩) hy (fun x h => (hx _ h).1.1) hU
    (sizes ht hX' hU') (rate_debit ht hd hp hlog hc hPC hcard hu) hC
  let f (z : ℕ × ℕ) := (z.1 + 3*z.2, z.1)
  let W := result T D P R S X U l
  have hinj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨i,j⟩ h
    simp only [f,Prod.mk.injEq] at h ⊢
    omega
  refine ⟨l+1,W.image f,?_,?_⟩
  · rw [card_image_of_injective _ hinj,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    rw [hcardK] at hl'
    have hC0 : 0 ≤ C := by
      have ht0 : (0:ℝ) < T := by positivity
      exact nonneg_of_mul_nonneg_left (le_trans zero_le_one hCT) ht0
    have h1 := mul_le_mul hcard hu.1 (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hl'
      (show 0 ≤ (D:ℝ)*Real.log T ^ 2 by positivity)
    unfold W
    linarith only [h1,h2]
  · intro z hz
    obtain ⟨⟨x,y⟩,ht',rfl⟩ := mem_image.mp hz
    obtain ⟨hxy,hw⟩ := mem_filter.mp ht'
    obtain ⟨hx',hy'⟩ := mem_product.mp hxy
    obtain ⟨hI,hdiv,hpy,hsite⟩ := hu.2.1 y hy'
    refine ⟨(Nat.mul_le_mul_left 3 (mem_Icc.mp hI).1).trans (Nat.le_add_left _ _), ?_⟩
    exact turn hD ht hlarge hD' hp hP htc hb hr hs hl (hx x hx').1 (hx x hx').2
      hI hdiv hpy hsite hw



set_option maxHeartbeats 900000 in
lemma many_dense_local : ∃ (D : ℕ) (b : ℝ), 0 < D ∧ 0 < b ∧ ∀ᶠ T : ℕ in atTop,
    ∃ (k : ℕ) (S : Finset (ℕ × ℕ)),
      b * ((T:ℝ)^320)^2 ≤ S.card * Real.log T ^ 2 ∧
      ∀ z ∈ S, 3 * gridY D T ≤ z.1 ∧ Outcome D T z.1 ∧ Pattern z.1 k z.2 := by
  obtain ⟨c,hc,hrows⟩ := rows
  obtain ⟨J,hJ⟩ := exists_nat_gt (1000000000000000 / c)
  have hj : 0 < J := by
    exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 1000000000000000 / c) hJ)
  have hcj : 1000000000000000 ≤ c*J := by
    rw [mul_comm]; exact ((div_lt_iff₀ hc).mp hJ).le
  let D := 2^(J+2)
  have hd : 0 < D := by unfold D; positivity
  have hd2 : 2 ∣ D := dvd_pow_self 2 (by omega : J+2 ≠ 0)
  obtain ⟨P,hp,hP,hsq,hpc⟩ := small_density (2000000000000*(D:ℝ)^3/c)
  have hPC : 2000000000000*(D:ℝ)^3*P.totient ≤ c*P := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hpc
    rwa [mul_comm c]
  have h2p := (hP.of_dvd_right (by decide : 2 ∣ 6)).symm
  have hco : D.Coprime (3*P) :=
    ((show Nat.Coprime 2 3 by decide).mul_right h2p).pow_left _
  obtain ⟨C,hC,hsrc⟩ := sources hd hd2 hp hco hP hsq
  refine ⟨D,c*C/(65536*J*D),hd,by positivity,?_⟩
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1000, eventually_ge_atTop D, eventually_ge_atTop J,
    eventually_ge_atTop P, eventually_large, hrows D hd, hsrc,
    hlog.eventually (eventually_gt_atTop ((4:ℝ)*(900*(D:ℝ))^16)),
    eventually_ge_atTop (4*(900*D)^16),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/c)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/C)),
    band_select (a := 229) (by decide) (by decide),
    band_select (a := 216) (by decide) (by decide)]
    with T ht hd' hj' hp' hl hX hu htc hbound hct hCt hr hs
  have hb : bound D T ≤ T^321 := by
    unfold bound gridY
    rw [← Nat.mul_assoc,pow_succ' T 320]
    exact Nat.mul_le_mul_right _ hbound
  obtain ⟨a,X,_,hx,hx0,hrow⟩ := hX
  have ha : a.Coprime D := by
    obtain ⟨x,hx⟩ := hx0
    obtain ⟨⟨_,hh,_⟩,hxa⟩ := hrow x hx
    rw [Nat.Coprime,← hxa.gcd_eq]
    exact hh _ (Nat.gcd_pos_of_pos_right _ hd)
      ((Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)).trans hd') (Nat.gcd_dvd_left _ _)
  obtain ⟨U,hU⟩ := hu ((by norm_num : (4:ℝ) ≤ 400).trans hl.1) a ha X (fun x h => (hrow x h).1)
  obtain ⟨R,hR,hrb,hr',_⟩ := hr
  obtain ⟨S,hS,hsb,hs',hs1⟩ := hs
  have hct' : 1 ≤ c * T := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hct
  have hCt' : 1 ≤ C * T := by rw [mul_comm]; exact (div_le_iff₀ hC).mp hCt
  exact assemble_local rfl hd hj hp ht hd' hp' hj' hl htc hb hc hct' hCt' hPC hcj hR hrb hr'
    hS hsb hs' hs1 hx hrow hU

/- A roughness bound on a finite segment of an arithmetic progression.
   For the two factors we shall apply it first with step one, then with
   the rough cofactor as step. -/
lemma rough_card {T M B : ℕ} (S : Finset ℕ)
    (hl : 4 ≤ Real.log T) (ht : 1 ≤ T) (hB : T^4 ≤ B) (hm : M ≤ B)
    (hd : ∀ d : ℕ, 0 < d → d ≤ T^2 →
      |((S.filter fun x => d ∣ x).card : ℝ) - (M:ℝ)/d| ≤ 1) :
    ((S.filter (Rough T)).card : ℝ) * Real.log T ≤ 8 * (B:ℝ) := by
  have hH := harmonicOdd_ge ht
  have h1 : 1 ≤ harmonicOdd T := by linarith
  have hp : 0 < harmonicOdd T := by linarith
  have huv := sieve_sum (T := T) S (fun _ => 1) (Nat.cast_nonneg M) zero_le_one
    (fun d h h' _ => by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact hd d h h')
  simp only [mul_one] at huv
  let R := S.filter (Rough T)
  have h : (R.card : ℝ) * (harmonicOdd T)^2 ≤
      (M:ℝ) * harmonicOdd T + (T:ℝ)^4 := by
    apply le_trans _ huv
    have hh : (R.card : ℝ) * (harmonicOdd T)^2 = ∑ x ∈ R, majorant T x ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx => by rw [majorant_rough (mem_filter.mp hx).2]
    rw [hh]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right (show (M:ℝ) ≤ B by exact_mod_cast hm) hp.le
  have h3 := mul_le_mul (show (T:ℝ)^4 ≤ B by exact_mod_cast hB) h1 zero_le_one (Nat.cast_nonneg B)
  have h4 := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg R.card)
  change (R.card : ℝ) * Real.log T ≤ _
  apply le_of_mul_le_mul_right _ hp
  linarith only [h, h2, h3, mul_le_mul_of_nonneg_right h4 hp.le]

def lineSet (n z B : ℕ) : Finset ℕ :=
  (range (min B (n/z+1))).image fun u => n-u*z

lemma rough_line {T n z B : ℕ} (hl : 4 ≤ Real.log T) (ht : 1 ≤ T) (hB : T^4 ≤ B)
    (hz : 0 < z) (hco : Rough (T^2) z) :
    (((lineSet n z B).filter (Rough T)).card : ℝ) * Real.log T ≤ 8 * (B:ℝ) := by
  let M := min B (n/z+1)
  apply rough_card (lineSet n z B) hl ht hB (min_le_left B (n/z+1))
  intro d hd hd'
  have hcop : d.Coprime z :=
    hco _ (Nat.gcd_pos_of_pos_left z hd)
      ((Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)).trans hd') (Nat.gcd_dvd_right _ _)
  let r := Nat.chineseRemainder hcop n 0
  obtain ⟨a,ha⟩ := Nat.modEq_zero_iff_dvd.mp r.property.2
  have ha' : a*z ≡ n [MOD d] := by rw [Nat.mul_comm, ←ha]; exact r.property.1
  have hu (i : ℕ) (hi : i ∈ range M) : i*z ≤ n :=
    (Nat.le_div_iff_mul_le hz).mp (Nat.le_of_lt_succ
      ((mem_range.mp hi).trans_le (min_le_right B (n/z+1))))
  have eq : ((lineSet n z B).filter fun x => d ∣ x) =
      ((range M).filter fun i => i ≡ a [MOD d]).image (fun i => n-i*z) := by
    unfold lineSet
    rw [filter_image]
    apply congrArg (image (fun i => n-i*z))
    refine filter_congr ?_
    intro i hi
    rw [← Nat.modEq_iff_dvd' (hu _ hi)]
    exact ⟨fun hi => Nat.ModEq.cancel_right_of_coprime hcop (hi.trans ha'.symm),
      fun hi => (hi.mul_right z).trans ha'⟩
  rw [eq, card_image_of_injOn]
  · exact class_card M a hd
  · intro i hi j hj he
    have h1 := hu i (mem_filter.mp hi).1
    have h2 := hu j (mem_filter.mp hj).1
    apply Nat.eq_of_mul_eq_mul_right hz
    dsimp at he
    omega

lemma rough_range {T B : ℕ} (hl : 4 ≤ Real.log T) (ht : 1 ≤ T) (hB : T^4 ≤ B) :
    (((range B).filter (Rough T)).card : ℝ) * Real.log T ≤ 8 * (B:ℝ) := by
  apply rough_card (range B) hl ht hB (le_refl B)
  intro d hd _
  simpa only [Nat.modEq_zero_iff_dvd] using class_card B 0 hd

/- In n=x+uz the variable u need not be rough. The long interval for u
   lets us apply the sieve with a remainder independent of z. -/
lemma two_factors {T U Z n : ℕ} (hl : 4 ≤ Real.log T) (ht : 1 ≤ T)
    (hU : T^4 ≤ U) (hZ : T^4 ≤ Z) (S : Finset ℕ)
    (hs : ∀ x ∈ S, Rough T x ∧ ∃ z u : ℕ, 0 < z ∧ Rough (T^2) z ∧
      z < Z ∧ u < U ∧ n = x+u*z) :
    (S.card : ℝ) * Real.log T ^ 2 ≤ 64 * (U:ℝ) * Z := by
  let A := ((range Z).filter (Rough T)).filter (fun z => 0 < z ∧ Rough (T^2) z)
  let W := fun z => (lineSet n z U).filter (Rough T)
  have hinc : S ⊆ A.biUnion W := by
    intro x hx
    obtain ⟨hr,z,u,hzp,hzr,hz,hu,h⟩ := hs x hx
    have hz' : Rough T z := fun d h1 h2 => hzr d h1
      (h2.trans (Nat.le_self_pow (by decide : 2 ≠ 0) T))
    have hu' : u ≤ n/z := (Nat.le_div_iff_mul_le hzp).mpr (by omega)
    exact mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hz,hz'⟩,hzp,hzr⟩,
      mem_filter.mpr ⟨mem_image.mpr ⟨u,mem_range.mpr (lt_min hu (by omega)),by omega⟩,hr⟩⟩
  have hp : 0 ≤ Real.log T := by linarith
  have ha : (A.card : ℝ) * Real.log T ≤ 8 * Z :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hp).trans
      (rough_range hl ht hZ)
  have hc : (S.card : ℝ) ≤ ∑ z ∈ A, ((W z).card : ℝ) := by
    exact_mod_cast (card_le_card hinc).trans card_biUnion_le
  have hb : (S.card : ℝ) * Real.log T ≤ A.card * (8 * (U:ℝ)) := by
    apply le_trans (mul_le_mul_of_nonneg_right hc hp)
    rw [sum_mul, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum ?_
    intro z hz
    exact rough_line hl ht hU (mem_filter.mp hz).2.1 (mem_filter.mp hz).2.2
  linarith only [mul_le_mul_of_nonneg_right hb hp,
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg U)]

lemma rough_product {T p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp' : T < p)
    (hq' : T < q) : Rough T (p*q) := by
  intro a ha ha' had
  have h1 : p.Coprime a := hp.coprime_iff_not_dvd.mpr
    (fun h => hp'.not_ge ((Nat.le_of_dvd ha h).trans ha'))
  have h2 : q.Coprime a := hq.coprime_iff_not_dvd.mpr
    (fun h => hq'.not_ge ((Nat.le_of_dvd ha h).trans ha'))
  exact Nat.eq_one_of_dvd_coprimes (h1.mul_left h2) had dvd_rfl

set_option maxRecDepth 8192 in
lemma pattern_shape {D T n k x : ℕ} (ht : 1 ≤ T) (hn : Outcome D T n)
    (hx : Pattern n k x) :
    let K := 4 * (900*D)^16 + 1
    Rough T x ∧ ∃ z u : ℕ, 0 < z ∧ Rough (T^2) z ∧
      z < K*T^300 ∧ u < K*T^20 ∧ n = x+u*z := by
  intro K
  obtain ⟨a,v,w,p,q,r,s,ha,hw,_,_,_,_,_,ha',hw',hv,hu,hap,hnx,_,_,_,_,_,_,_,_,hsep,_⟩ := hx
  obtain ⟨hp,hq,_,hp',hq',_⟩ := hsep
  let A := 900*D
  let B := 4*A^16
  have hn1 : T^320 ≤ n := hn.1
  have hn2 : n ≤ B*T^320 := by
    rw [show B*T^320 = bound D T by unfold B A bound gridY; exact Nat.mul_assoc _ _ _]
    exact hn.2.1
  have hi : (T^2)^16 ≤ n :=
    (power_iterate T 2 16 32 rfl).symm.le.trans ((power_le ht (by decide : 32 ≤ 320)).trans hn1)
  have hi' : (T^2)^2 ≤ n :=
    (power_iterate T 2 2 4 rfl).symm.le.trans ((power_le ht (by decide : 4 ≤ 320)).trans hn1)
  have h1 : T^2 < a := (Nat.pow_lt_pow_iff_left (by decide : 16 ≠ 0)).mp (hi.trans_lt ha')
  have h2 : T^2 < w := (Nat.pow_lt_pow_iff_left (by decide : 16 ≠ 0)).mp (hi.trans_lt hw')
  have h3 : T^2 < p := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hi'.trans_lt hp')
  have h4 : T^2 < q := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hi'.trans_lt hq')
  have h5 := Nat.le_self_pow (by decide : 2 ≠ 0) T
  have he : n = x + (3*v)*(w*q) := by
    rw [hnx]; simp only [mul_assoc]
  refine ⟨hap.symm ▸ rough_product ha hp (h5.trans_lt h1) (h5.trans_lt h3),
    w*q, 3*v, Nat.mul_pos hw.pos hq.pos, rough_product hw hq h2 h4, ?_, ?_, he⟩
  · have ht0 : 0 < T := ht
    have hu' : T^20 ≤ 3*v :=
      ((Nat.pow_lt_pow_iff_left (by decide : 16 ≠ 0)).mp
        (((power_iterate T 20 16 320 rfl).symm.le.trans hn1).trans_lt hu)).le
    have hz : T^20 * (w*q) ≤ T^20 * (B*T^300) := by
      apply le_trans (Nat.mul_le_mul_right _ hu')
      apply le_trans (show 3*v*(w*q) ≤ n from (Nat.le_add_left _ _).trans_eq he.symm)
      apply le_trans hn2
      rw [power_product T 20 300 320 rfl, Nat.mul_left_comm B]
    have hz' := Nat.le_of_mul_le_mul_left hz (show 0 < T^20 by positivity)
    exact hz'.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self B) (by positivity))
  · have hv' : 2*v ≤ 2*(A*T^20) := by
      apply (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
      apply le_trans (hv.trans hn2)
      unfold B
      rw [power_iterate T 20 16 320 rfl, mul_pow 2 (A*T^20), mul_pow A (T^20), Nat.mul_assoc 4]
      exact Nat.mul_le_mul_right _ (by decide : 4 ≤ 2^16)
    have h1 := Nat.mul_le_mul_right (T^20) (Nat.le_self_pow (by decide : 16 ≠ 0) A)
    have h2 : 0 < T^20 := pow_pos ht _
    have h3 : K = 4*A^16+1 := rfl
    rw [h3, Nat.add_mul, Nat.mul_assoc 4]
    omega

lemma fiber_bound {D T n k : ℕ} (_hd : 0 < D) (ht : 1000 ≤ T)
    (hl : 4 ≤ Real.log T) (hn : Outcome D T n) (S : Finset ℕ)
    (hs : ∀ x ∈ S, Pattern n k x) :
    (S.card : ℝ) * Real.log T ^ 2 ≤
      (64 * ((4 : ℝ) * (900 * (D:ℝ))^16 + 1)^2) * (T:ℝ)^320 := by
  let K := 4 * (900*D)^16 + 1
  have hp : 0 < K := Nat.succ_pos _
  have ht0 : 1 ≤ T := by omega
  have hU : T^4 ≤ K*T^20 := (power_le ht0 (by decide : 4 ≤ 20)).trans
    (Nat.le_mul_of_pos_left _ hp)
  have hZ : T^4 ≤ K*T^300 := (power_le ht0 (by decide : 4 ≤ 300)).trans
    (Nat.le_mul_of_pos_left _ hp)
  apply le_trans (two_factors (n := n) hl ht0 hU hZ S
    (fun x hx => pattern_shape ht0 hn (hs x hx)))
  unfold K
  push_cast
  rw [show (T:ℝ)^320 = (T:ℝ)^20 * (T:ℝ)^300 by rw [← pow_add]]
  exact le_of_eq (by ring)

def Robust (n : ℕ) (δ : ℝ) : Prop :=
  ∀ F : Finset Edge, F ⊆ edges n → (F.card:ℝ) ≤ δ*n/(1+Real.log n)^2 →
  ∀ u v : ℕ → ℝ, δ*n ≤ ∑ e ∈ edges n \ F,
    mass e * |c n e.1.1 * c n e.1.2 - u e.2.1 - v e.2.2|

lemma degree_cancel {n : ℕ} {A B : Finset Edge} (hA : A ⊆ edges n) (hB : B ⊆ edges n)
    (π : Edge → ℕ) (hp : ∀ e ∈ edges n, π e ∈ Icc 1 n)
    (hd : ∀ i ∈ Icc 1 n, (A.filter fun e => π e = i).card =
      (B.filter fun e => π e = i).card) (u : ℕ → ℝ) :
    ∑ e ∈ A, u (π e) = ∑ e ∈ B, u (π e) := by
  have ha : ∀ e ∈ A, π e ∈ Icc 1 n := fun e h => hp e (hA h)
  have hb : ∀ e ∈ B, π e ∈ Icc 1 n := fun e h => hp e (hB h)
  rw [← sum_fiberwise_of_maps_to' ha u, ← sum_fiberwise_of_maps_to' hb u]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_const, sum_const, hd i hi]

lemma gain_le_residual {n : ℕ} {z : Move} (hz : z ∈ moves n) (u v : ℕ → ℝ) :
    gain n z ≤ ∑ e ∈ z.1 ∪ z.2, |c n e.1.1 * c n e.1.2 - u e.2.1 - v e.2.2| := by
  obtain ⟨hab, hd, _, _, hdeg⟩ := mem_filter.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have hA : z.1 ⊆ edges n := mem_powerset.mp ha
  have hB : z.2 ⊆ edges n := mem_powerset.mp hb
  have hu := degree_cancel hA hB (fun e => e.2.1)
    (fun e he => (mem_product.mp (mem_product.mp (mem_filter.mp he).1).2).1)
    (fun i hi => congrArg Prod.fst (hdeg i hi).1) u
  have hv := degree_cancel hA hB (fun e => e.2.2)
    (fun e he => (mem_product.mp (mem_product.mp (mem_filter.mp he).1).2).2)
    (fun i hi => congrArg Prod.snd (hdeg i hi).1) v
  let r (e : Edge) := c n e.1.1 * c n e.1.2 - u e.2.1 - v e.2.2
  have heq : cost n z.1 - cost n z.2 = (∑ e ∈ z.1, r e) - ∑ e ∈ z.2, r e := by
    unfold cost r
    simp only [sum_sub_distrib, hu, hv]
    ring
  rw [gain, heq, sum_union hd]
  exact (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))

/-- A nonnegative weight giving every chosen rectangle at least one unit of
weight must have total weight at least a quarter of the number of origins. -/
lemma charge_rectangles {n k : ℕ} (S : Finset ℕ) (w : Edge → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hs : ∀ x ∈ S, Pattern n k x)
    (hc : ∀ x ∈ S, ∀ z, Good n k x z → 1 ≤ ∑ e ∈ z.1 ∪ z.2, w e) :
    (S.card : ℝ) ≤ 4 * ∑ e ∈ edges n, w e := by
  have hrow (x : ℕ) (hx : x ∈ S) :
      1 ≤ ∑ e ∈ edges n, if x ∈ origins n k (coord e) then w e else 0 := by
    obtain ⟨z,hz⟩ := witness_good (pattern_witness (hs x hx))
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hz.1).1
    have hsub : z.1 ∪ z.2 ⊆ edges n :=
      union_subset (mem_powerset.mp ha) (mem_powerset.mp hb)
    rw [← sum_filter]
    refine (hc x hx z hz).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hw e))
    exact fun e he => mem_filter.mpr ⟨hsub he,hz.2.2 e he⟩
  calc
    _ = ∑ _x ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ S, ∑ e ∈ edges n, if x ∈ origins n k (coord e) then w e else 0 :=
      sum_le_sum hrow
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun e _ => ?_
      have hsub : S.filter (fun x => x ∈ origins n k (coord e)) ⊆ origins n k (coord e) :=
        fun x hx => (mem_filter.mp hx).2
      have hbound : (origins n k (coord e)).card ≤ 4 := by
        unfold origins
        exact (card_insert_le _ _).trans (Nat.succ_le_succ <|
          (card_insert_le _ _).trans (Nat.succ_le_succ <|
            (card_insert_le _ _).trans (by simp)))
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hsub).trans hbound) (hw e)

/-- Charge a deleted edge one unit. All other edges receive their absolute
residual, which pays for any rectangle avoiding the deleted set. -/
lemma deleted_bound {n k : ℕ} (S : Finset ℕ) (hs : ∀ x ∈ S, Pattern n k x)
    (F : Finset Edge) (hF : F ⊆ edges n) (u v : ℕ → ℝ) :
    (S.card:ℝ) ≤ 4 * ((∑ e ∈ edges n \ F,
      |c n e.1.1 * c n e.1.2 - u e.2.1 - v e.2.2|) + (F.card:ℝ)) := by
  let r (e : Edge) := |c n e.1.1 * c n e.1.2 - u e.2.1 - v e.2.2|
  let w (e : Edge) := if e ∈ F then (1 : ℝ) else r e
  have hw (e : Edge) : 0 ≤ w e := by unfold w r; split <;> positivity
  have hc (x : ℕ) (_hx : x ∈ S) (z : Move) (hz : Good n k x z) :
      1 ≤ ∑ e ∈ z.1 ∪ z.2, w e := by
    by_cases h : ∃ e ∈ z.1 ∪ z.2, e ∈ F
    · obtain ⟨e,he,he'⟩ := h
      exact (show 1 ≤ w e by simp [w,he']).trans (single_le_sum (fun i _ => hw i) he)
    · push Not at h
      have hh := gain_le_residual hz.1 u v
      rw [hz.2.1] at hh
      exact hh.trans_eq (sum_congr rfl fun e he => by simp [w,r,h e he])
  refine (charge_rectangles S w hw hs hc).trans_eq ?_
  rw [← sum_sdiff hF]
  have hdel : ∑ e ∈ F, w e = (F.card:ℝ) := by
    calc
      _ = ∑ _e ∈ F, (1:ℝ) := sum_congr rfl fun e he => by simp [w,he]
      _ = _ := by simp
  rw [hdel]
  have hout : ∑ e ∈ edges n \ F, w e = ∑ e ∈ edges n \ F, r e :=
    sum_congr rfl fun e he => by simp [w,(mem_sdiff.mp he).2]
  rw [hout]


lemma robust {n k : ℕ} {δ : ℝ} (hn : 4 ≤ n) (hδ : 0 < δ)
    (S : Finset ℕ) (hs : ∀ x ∈ S, Pattern n k x)
    (hcard : 64 * δ * n ≤ S.card * Real.log n ^ 2) : Robust n δ := by
  intro F hF hdel u v
  have hn1 : 1 ≤ n := by omega
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1)
  have hbudget : (F.card:ℝ) * Real.log n ^ 2 ≤ δ*n := by
    have hll : Real.log n ^ 2 ≤ (1 + Real.log n) ^ 2 :=
      pow_le_pow_left₀ hl (by linarith) 2
    exact (mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg _)).trans
      ((le_div_iff₀ (by positivity)).mp hdel)
  refine le_trans (b := ∑ e ∈ edges n \ F,
    (Real.log n ^ 2 / 4) * |c n e.1.1 * c n e.1.2 - u e.2.1 - v e.2.2|) ?_
    (sum_le_sum fun e he => mul_le_mul_of_nonneg_right
      (edge_mass hn1 (mem_sdiff.mp he).1) (abs_nonneg _))
  rw [← mul_sum]
  have hres := mul_le_mul_of_nonneg_right (deleted_bound S hs F hF u v)
    (sq_nonneg (Real.log n))
  linarith only [hcard, hbudget, hres, mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) n)]

lemma base_le_power (a d : ℕ) (h : d ≠ 0) : a ≤ a^d :=
  Nat.le_self_pow h a

/-- A discrete bound on the change of a power at consecutive integers. -/
lemma step_power (t d : ℕ) :
    (t+1) * (t+1)^d ≤ (t+1) * t^d + d * (t+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ]
    have h := Nat.mul_le_mul_right t ih
    have h' := Nat.mul_le_mul_left (d * (t+1)^d) (Nat.le_succ t)
    nlinarith only [h, h']

private lemma compare_powers {q u v : ℕ} (hq : 1000 ≤ q)
    (h : q * u ≤ q * v + 320 * u) : 2 * u ≤ 3 * v := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < q)
  nlinarith only [h, Nat.mul_le_mul_right u hq]

lemma step_grid (D t : ℕ) (ht : 1000 ≤ t+1) :
    2 * gridY D (t+1) ≤ 3 * gridY D t := by
  have hp := compare_powers ht (step_power t 320)
  unfold gridY
  rw [mul_left_comm 2, mul_left_comm 3]
  exact Nat.mul_le_mul_left _ hp

/-- Choose a grid whose entire output window fits inside the requested interval. -/
lemma select_grid {D : ℕ} (hd : 0 < D) (M : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ T : ℕ, M ≤ T ∧ X ≤ 3 * gridY D T ∧ bound D T < 2*X := by
  let B := max M 1000
  filter_upwards [eventually_gt_atTop (3 * gridY D B)] with X hX
  have hex : ∃ T : ℕ, X ≤ 3 * gridY D T := by
    refine ⟨X, ?_⟩
    have hg := grid_big hd X
    have hx : X ≤ X^320 := base_le_power X 320 (by decide)
    have hxx := hx.trans (Nat.le_mul_of_pos_left (X^320) (by positivity : 0 < 100*D))
    omega
  let T := Nat.find hex
  have ht : X ≤ 3 * gridY D T := Nat.find_spec hex
  have hB : B < T := by
    by_contra! hn
    have hpow := Nat.pow_le_pow_left hn 320
    have hmono := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left ((900*D)^16) hpow)
    exact (not_le_of_gt hX) (ht.trans hmono)
  have hM : M ≤ T := (le_max_left M 1000).trans hB.le
  have ht' : 1000 ≤ T := (le_max_right M 1000).trans hB.le
  refine ⟨T,hM,ht,?_⟩
  have hprev : 3 * gridY D (T-1) < X :=
    lt_of_not_ge (Nat.find_min hex (show T-1 < T by omega))
  have heq : T-1+1 = T := by omega
  have hg := step_grid D (T-1) (by omega)
  rw [heq] at hg
  unfold bound
  omega

/-- A bounded nonnegative count of positive mean is large on a positive
fraction of the interval.  The predicate can depend on the whole graph. -/
lemma spread {X : ℕ} {b C : ℝ} (hX : 0 < X) (hb : 0 < b) (hc : 0 < C)
    (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ)
    (htot : b * (X:ℝ)^2 ≤ ∑ n ∈ Ico X (2*X), f n)
    (hmax : ∀ n ∈ Ico X (2*X), f n ≤ C * X)
    (hgood : ∀ n ∈ Ico X (2*X), b / 2 * X ≤ f n → P n) :
    b / (2*C) * X ≤ ((Ico X (2*X)).filter P).card := by
  let I := Ico X (2*X)
  have hxr : (0:ℝ) < X := by exact_mod_cast hX
  have hi : I.card = X := by unfold I; rw [Nat.card_Ico]; omega
  have hsum : b * (X:ℝ)^2 ≤ X * (b/2 * X) + ((I.filter P).card : ℝ) * (C * X) := by
    calc
      _ ≤ ∑ n ∈ I, f n := htot
      _ ≤ ∑ n ∈ I, (b/2 * X + if P n then C * X else 0) := by
        apply sum_le_sum
        intro n hn
        split_ifs with h
        · exact (hmax n hn).trans (le_add_of_nonneg_left (by positivity))
        · rw [add_zero]
          exact le_of_not_ge (mt (hgood n hn) h)
      _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, hi,
                       nsmul_eq_mul, nsmul_eq_mul]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ hxr).mp
  change b * X * X ≤ ((I.filter P).card : ℝ) * (2*C) * X
  linarith only [hsum]

lemma count_slices {S : Finset (ℕ × ℕ)} {I : Finset ℕ}
    (hs : ∀ z ∈ S, z.1 ∈ I) (L : ℝ) :
    (S.card : ℝ) * L =
      ∑ n ∈ I, (((S.filter (fun z => z.1 = n)).image Prod.snd).card : ℝ) * L := by
  have h := sum_fiberwise_of_maps_to (g := Prod.fst) hs (fun _ => L)
  rw [sum_const, nsmul_eq_mul] at h
  rw [← h]
  apply sum_congr rfl
  intro n _
  have hj : Set.InjOn (Prod.snd : ℕ × ℕ → ℕ) ↑(S.filter (fun z => z.1 = n)) := by
    intro a ha b hb he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
  rw [card_image_of_injOn hj, sum_const, nsmul_eq_mul]

lemma normalize_count {b A x y : ℝ} (hb : 0 < b) (ha : 0 < A)
    (hx : 0 ≤ x) (hxy : x ≤ A * y) :
    b / A^2 * x^2 ≤ b * y^2 := by
  calc
    _ ≤ b / A^2 * (A*y)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx hxy 2) (by positivity)
    _ = _ := by rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

lemma log_count {n T : ℕ} (ht : 1000 ≤ T) (h : T^320 ≤ n)
    (S : Finset ℕ) :
    S.card * Real.log T ^ 2 ≤ S.card * Real.log n ^ 2 := by
  have hT : 1 ≤ T := by omega
  have htn : T ≤ n := (base_le_power T 320 (by decide)).trans h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.log_nonneg (by exact_mod_cast hT : (1:ℝ) ≤ T))
    (Real.log_le_log (by positivity : (0:ℝ) < T) (by exact_mod_cast htn)) 2) (by positivity)

set_option maxHeartbeats 1000000 in
lemma density :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      η * X ≤ (((Ico X (2*X)).filter fun n => Even n ∧ Robust n δ).card:ℝ) := by
  obtain ⟨D,b,hd,hb,hdense⟩ := many_dense_local
  let A : ℕ := 3 * (900*D)^16
  let β := b / (A:ℝ)^2
  let C := 64 * ((4:ℝ) * (900 * (D:ℝ))^16 + 1)^2
  have ha : 0 < A := by unfold A; positivity
  have hβ : 0 < β := by unfold β; positivity
  have hc : 0 < C := by unfold C; positivity
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1000).and
      ((hlog.eventually (eventually_ge_atTop (4:ℝ))).and hdense))
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp (select_grid hd M)
  refine ⟨β/256,β/(2*(2*C)),by positivity,by positivity,max 4 X₀,le_max_left _ _,?_⟩
  intro X hX
  obtain ⟨hx,hx'⟩ := max_le_iff.mp hX
  have hxpos : 0 < X := by omega
  obtain ⟨T,hMT,hlo,hhi⟩ := hX₀ X hx'
  obtain ⟨ht,hl,k,S,hcount,hs⟩ := hM T hMT
  have hmap : ∀ z ∈ S, z.1 ∈ Ico X (2*X) := by
    intro z hz
    obtain ⟨h1,h2,_⟩ := hs z hz
    exact mem_Ico.mpr ⟨hlo.trans h1, h2.2.1.trans_lt hhi⟩
  let W := fun n : ℕ => (S.filter fun z => z.1 = n).image Prod.snd
  have hw : ∀ n : ℕ, ∀ x ∈ W n, Outcome D T n ∧ Pattern n k x := by
    intro n x hxw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hxw
    obtain ⟨hmem,hzn⟩ := mem_filter.mp hz
    subst n
    exact (hs z hmem).2
  let f := fun n : ℕ => ((W n).card : ℝ) * Real.log T ^ 2
  refine spread (b := β) (C := 2*C) hxpos hβ (by positivity)
    (fun n => Even n ∧ Robust n (β/256)) f ?_ ?_ ?_
  · have hA : X ≤ A * T^320 := by
      unfold A
      rw [Nat.mul_assoc]
      exact hlo
    have hAr : (X:ℝ) ≤ A * (T:ℝ)^320 := by
      rw [← Nat.cast_pow T 320, ← Nat.cast_mul]
      exact Nat.cast_le.mpr hA
    exact ((normalize_count hb (by positivity : (0:ℝ) < A) (Nat.cast_nonneg X) hAr).trans
      hcount).trans_eq (count_slices hmap (Real.log T ^ 2))
  · intro n hn
    by_cases he : (W n).Nonempty
    · obtain ⟨x,hxw⟩ := he
      have hout := (hw n x hxw).1
      have htx : T^320 ≤ 2 * X := hout.1.trans (mem_Ico.mp hn).2.le
      have htx' : (T:ℝ)^320 ≤ 2 * X := by
        rw [← Nat.cast_pow T 320]
        exact_mod_cast htx
      calc
        f n ≤ C * (T:ℝ)^320 := fiber_bound hd ht hl hout (W n) (fun y hy => (hw n y hy).2)
        _ ≤ C * (2*X) := mul_le_mul_of_nonneg_left htx' hc.le
        _ = (2*C) * X := by ring
    · rw [show f n = 0 by simp [f,not_nonempty_iff_eq_empty.mp he]]
      positivity
  · intro n hn hfn
    have hne : (W n).Nonempty := by
      by_contra he
      rw [show f n = 0 by simp [f,not_nonempty_iff_eq_empty.mp he]] at hfn
      exact (not_le_of_gt (by positivity : 0 < β/2 * X)) hfn
    obtain ⟨x,hxw⟩ := hne
    have hout := (hw n x hxw).1
    refine ⟨hout.2.2.2, robust (hx.trans (mem_Ico.mp hn).1) (by positivity) (W n)
      (fun y hy => (hw n y hy).2) ?_⟩
    have hnx : (n:ℝ) ≤ 2*X := by exact_mod_cast (mem_Ico.mp hn).2.le
    calc
      _ ≤ 64 * (β/256) * (2*X) := mul_le_mul_of_nonneg_left hnx (by positivity)
      _ = β/2 * X := by ring
      _ ≤ f n := hfn
      _ ≤ _ := log_count ht hout.1 (W n)

end EC04
end

set_option maxHeartbeats 2000000 in
theorem Conjectures.TriangleLogSaving.Ec04 : (open scoped Classical in
∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
let good := fun n : ℕ =>
 let L := 1 + Real.log n
 let m := ⌊(n:ℝ)/L^12⌋₊
 let J := Finset.Icc 1 n
 let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
   let a := e.1.1
   let b := e.1.2
   let p := e.2.1
   let q := e.2.2
   a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
   m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
   (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
 let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
   (ArithmeticFunction.moebius d : ℝ))
 let mass := fun e : (ℕ × ℕ) × (ℕ × ℕ) => Real.log e.2.1 * Real.log e.2.2
 ∀ F : Finset ((ℕ × ℕ) × (ℕ × ℕ)), F ⊆ E → (F.card:ℝ) ≤ δ*n/L^2 →
 ∀ u v : ℕ → ℝ,
  δ*n ≤ ∑ e ∈ E \ F, mass e * |c e.1.1 * c e.1.2 - u e.2.1 - v e.2.2|
∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
 η*X ≤ (((Finset.Ico X (2*X)).filter fun n => Even n ∧ good n).card:ℝ)) := by
  obtain ⟨δ,η,hδ,hη,X₀,hX₀,h⟩ := EC04.density
  refine ⟨δ,η,hδ,hη,X₀,hX₀,fun X hX => ?_⟩
  refine (h X hX).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro n hn
  obtain ⟨hn',he,hr⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hn',he,hr⟩
