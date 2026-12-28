import Conjectures.Goldbach.Ogp01PrimeMass.SieveIntegrals
import Conjectures.Goldbach.Ogp01PrimeMass.Book003Local
import Conjectures.Goldbach.Ogp01PrimeMass.Book005AngleLaw
-- SPDX-License-Identifier: Apache-2.0
open Ogp01PrimeMassProof.SieveIntegrals

namespace Ogp01PrimeMassProof

-- PrimeMass.Semi.Reduction
section
open Finset Filter
namespace IwaniecShift.Mixed
noncomputable def level (ε : ℝ) (N : ℕ) : ℕ := ⌊(N : ℝ)^(1/2-ε/4)⌋₊
noncomputable def cutoff (ε : ℝ) (N : ℕ) : ℕ := ⌈(N : ℝ)^(1/2-ε)⌉₊
theorem cutoff_geometry {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/6) :
    ∀ᶠ N : ℕ in atTop, 1 < level ε N ∧ cutoff ε N ≤ level ε N ∧
      (level ε N : ℝ) ≤ (N:ℝ)^(1/2-ε/4) ∧ N / 2 < (cutoff ε N)^4 := by
  let a := 1/2-ε
  let b := 1/2-ε/4
  have ha : 0 < a := by dsimp [a]; linarith
  have hd : 0 < b-a := by dsimp [a,b]; linarith
  have grow (r : ℝ) (hr : 0 < r) := (tendsto_rpow_atTop hr).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(grow a ha).eventually_ge_atTop 2,
    (grow (b-a) hd).eventually_ge_atTop 2, eventually_ge_atTop (4:ℕ)] with N hA hB hN
  change 2 ≤ (N:ℝ)^a at hA
  change 2 ≤ (N:ℝ)^(b-a) at hB
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0:ℝ) < N := lt_of_lt_of_le zero_lt_one hn1
  have hgap : (N:ℝ)^a + 1 ≤ (N:ℝ)^b := by
    have H := mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hn.le a)
    rw [← Real.rpow_add hn, add_sub_cancel] at H
    linarith
  have hzD : cutoff ε N ≤ level ε N := by
    unfold cutoff level
    exact (Nat.le_floor_iff (Real.rpow_nonneg hn.le b)).mpr
      ((Nat.ceil_lt_add_one (Real.rpow_nonneg hn.le a)).le.trans hgap)
  have hz2 : 2 ≤ cutoff ε N := by
    exact_mod_cast (hA.trans (Nat.le_ceil ((N:ℝ)^a)))
  refine ⟨by omega,hzD,Nat.floor_le (Real.rpow_nonneg hn.le b),?_⟩
  have h4a : 1 ≤ a * (4 : ℝ) := by dsimp [a]; linarith
  have hpow : (N:ℝ) ≤ ((cutoff ε N : ℝ))^4 := calc
    _ = (N:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (N:ℝ)^(a*4) := Real.rpow_le_rpow_of_exponent_le hn1 h4a
    _ = ((N:ℝ)^a)^4 := by rw [← Real.rpow_mul_natCast hn.le]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 4
  have h' : N ≤ (cutoff ε N)^4 := by exact_mod_cast hpow
  omega
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.Endpoint
section
open Finset Filter Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
private def inertWindow (z D : ℕ) := (Ico z D).filter (fun p => p.Prime ∧ min p (Halves.label p) = 3)
private theorem main_gain_finite {T z D : ℕ} {c : ℝ} (hzD : z ≤ D)
    (hT : (D:ℝ) ≤ z*T) (hc : 0 ≤ c)
    (hupper : ∀ p : ℕ, ∀ y : ℝ, 1 < y → y ≤ T → c ≤ upperMain y p) :
    lowerMain D D + c*(∑ p ∈ inertWindow z D, 1/(p:ℝ)) ≤ lowerMain D z := by
  have aux (t : ℕ) (ht : z ≤ t) (htD : t ≤ D) :
      lowerMain D t + c*(∑ p ∈ inertWindow z t, 1/(p:ℝ)) ≤ lowerMain D z := by
    induction t,ht using Nat.le_induction with
    | base => simp [inertWindow,Finset.Ico_self]
    | succ p hzp ih =>
      have hpD : p < D := by omega
      have H := ih hpD.le
      by_cases hp : p.Prime ∧ min p (Halves.label p) = 3
      · have hW : inertWindow z (p+1) = insert p (inertWindow z p) := by
          simp [inertWindow,← insert_Ico_right_eq_Ico_add_one hzp,filter_insert,hp]
        have hnot : p ∉ inertWindow z p := by simp [inertWindow]
        rw [hW,sum_insert hnot,lower_buchstab_step hp.1 hp.2 hpD]
        have hpr : (1:ℝ)<p := by exact_mod_cast hp.1.one_lt
        have hpos : 0 < (p:ℝ) := by linarith
        have hy : 1 < (D:ℝ)/p := (one_lt_div hpos).mpr (by exact_mod_cast hpD)
        have hyT : (D:ℝ)/p ≤ T := (div_le_iff₀ hpos).mpr (hT.trans (by
          rw [mul_comm (T:ℝ)]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hzp) (by positivity)))
        have h := hupper p _ hy hyT
        have hwm : c*(1/(p:ℝ)) ≤ upperMain ((D:ℝ)/p) p / ((p:ℝ)-1) := by
          rw [mul_one_div]
          exact (div_le_div_of_nonneg_left hc (by linarith) (by linarith)).trans
            (div_le_div_of_nonneg_right h (by linarith))
        linarith only [H,hwm]
      · have hW : inertWindow z (p+1) = inertWindow z p := by
          simp [inertWindow,← insert_Ico_right_eq_Ico_add_one hzp,filter_insert,hp]
        rwa [hW,lower_buchstab_skip hp]
  exact aux D hzD le_rfl
private theorem endpoint_window {ε : ℝ} (he : 0 < ε) (he' : ε < 1/6) :
    ∀ᶠ N : ℕ in atTop, ε/4 ≤ ∑ p ∈ inertWindow (cutoff ε N) (level ε N), (1:ℝ)/p := by
  obtain ⟨K,_,hK⟩ := Halves.mertens (a := 3) (Or.inr rfl)
  let a := 1/2-ε
  let b := 1/2-ε/4
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  let grow (x : ℝ) (hx : 0 < x) := (tendsto_rpow_atTop hx).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(grow a ha).eventually_ge_atTop 4,(grow b hb).eventually_ge_atTop 4,
      ht.eventually_ge_atTop ((4*Real.log 2+16*K)/ε),cutoff_geometry he he',eventually_ge_atTop (2:ℕ)]
    with N hA hB hlarge hg hN
  let D := level ε N
  let z := cutoff ε N
  let W := inertWindow z D
  let P (q : ℕ) := q.Prime ∧ min q (Halves.label q) = 3
  let S (t : ℕ) := (Icc 2 t).filter P
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hn0 : (0:ℝ)<N := by linarith
  have hlog := Real.log_pos hn
  change 4 ≤ (N:ℝ)^a at hA
  change 4 ≤ (N:ℝ)^b at hB
  have hzca : (N:ℝ)^a ≤ z := Nat.le_ceil _
  have hz : 4 ≤ z := by exact_mod_cast hA.trans hzca
  have hzD : z ≤ D := hg.2.1
  have hlow := Nat.lt_floor_add_one ((N:ℝ)^b)
  have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hn0.le a)
  change (N:ℝ)^b < (D:ℝ)+1 at hlow
  change (z:ℝ) < (N:ℝ)^a+1 at hceil
  have hdl : (N:ℝ)^b/2 ≤ (D-1:ℕ) := by
    rw [Nat.cast_sub (by omega : 1≤D),Nat.cast_one]; linarith
  have hzl : ((z-1:ℕ):ℝ) ≤ (N:ℝ)^a := by
    rw [Nat.cast_sub (by omega : 1≤z),Nat.cast_one]; linarith
  have hLd := Real.log_le_log (by positivity : 0 < (N:ℝ)^b/2) hdl
  have hLz := Real.log_le_log (by exact_mod_cast (show 0 < z-1 by omega) : 0 < ((z-1:ℕ):ℝ)) hzl
  rw [Real.log_div (by positivity) (by norm_num),Real.log_rpow hn0] at hLd
  rw [Real.log_rpow hn0] at hLz
  have hu : S (z-1) ∪ W = S (D-1) := by
    ext p
    by_cases hp : P p <;> simp [S,W,inertWindow,P] at hp ⊢ <;> grind
  have hdis : Disjoint (S (z-1)) W := by
    apply disjoint_left.mpr; intro p h1 h2
    have := (mem_Icc.mp (mem_filter.mp h1).1).2
    have := (mem_Ico.mp (mem_filter.mp h2).1).1
    omega
  have hsum := sum_union (f := fun p : ℕ => Real.log p/p) hdis
  rw [hu] at hsum
  have hdM := (abs_le.mp (hK (D-1) (by omega))).1
  have hzM := (abs_le.mp (hK (z-1) (by omega))).2
  have hmass : (Real.log (D-1:ℕ)-Real.log (z-1:ℕ))/2 - 2*K ≤ ∑ p ∈ W, Real.log p/p := by
    dsimp only [S,P] at hsum; linarith only [hsum,hdM,hzM]
  have hDN : (D:ℝ) ≤ N := hg.2.2.1.trans ((Real.rpow_le_rpow_of_exponent_le hn.le
    (by linarith : 1/2-ε/4 ≤ 1)).trans_eq (Real.rpow_one _))
  have hwt : (∑ p ∈ W, Real.log p/p) ≤ Real.log N * ∑ p ∈ W, (1:ℝ)/p := by
    rw [mul_sum]; apply sum_le_sum
    intro p hp
    have hpD := (mem_Ico.mp (mem_filter.mp hp).1).2
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (mem_filter.mp hp).2.1.pos)
      ((by exact_mod_cast hpD.le : (p:ℝ) ≤ D).trans hDN)) (by positivity)
  change (4*Real.log 2+16*K)/ε ≤ Real.log N at hlarge
  have hh := (div_le_iff₀ he).mp hlarge
  apply le_of_mul_le_mul_left (a := Real.log N) _ hlog
  change Real.log N * (ε/4) ≤ Real.log N * ∑ p ∈ W, (1:ℝ)/p
  dsimp only [a,b] at hLd hLz
  linarith only [hh,hLd,hLz,hmass,hwt]
set_option maxHeartbeats 1200000 in
theorem lower_gain_over_endpoint :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1/6 → ∀ᶠ N : ℕ in atTop,
      lowerMain (level ε N) (level ε N) + C * Real.sqrt ε / Real.sqrt (Real.log N) ≤
        lowerMain (level ε N) (cutoff ε N) := by
  obtain ⟨c,hc,hu⟩ := upper_residual_bound
  refine ⟨c/4,by positivity,?_⟩
  intro ε he he'
  have grow (x : ℝ) (hx : 0 < x) := (tendsto_rpow_atTop hx).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [endpoint_window he he',cutoff_geometry he he',(grow (ε/4) (by positivity)).eventually_ge_atTop 2,
      (grow ε he).eventually_ge_atTop 4,
      eventually_ge_atTop (2:ℕ)] with N hmass hg hsmall hpow hN
  let T := ⌊(N:ℝ)^ε⌋₊
  let z := cutoff ε N
  let D := level ε N
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hn0 : (0:ℝ)<N := by linarith
  have hl := Real.log_pos hn
  change 2 ≤ (N:ℝ)^(ε/4) at hsmall
  change 4 ≤ (N:ℝ)^ε at hpow
  have hT : 2 ≤ T := (Nat.le_floor_iff (Real.rpow_nonneg hn0.le _)).mpr (by push_cast; linarith)
  have hTlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1<T by omega))
  have hT' : (N:ℝ)^ε / 2 ≤ T := by
    have h := Nat.lt_floor_add_one ((N:ℝ)^ε); change (N:ℝ)^ε < (T:ℝ)+1 at h; linarith
  have hzR : (N:ℝ)^(1/2-ε) ≤ z := Nat.le_ceil _
  have hsplit : (N:ℝ)^(1/2-ε/4) = (N:ℝ)^(1/2-ε)*(N:ℝ)^(3*ε/4) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  have hsmall' : (N:ℝ)^(3*ε/4) ≤ (N:ℝ)^ε/2 := by
    have h := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hn0.le (3*ε/4))
    rw [← Real.rpow_add hn0,show 3*ε/4+ε/4=ε by ring] at h; linarith
  have hDT : (D:ℝ) ≤ z*T := hg.2.2.1.trans (hsplit.le.trans (mul_le_mul hzR (hsmall'.trans hT')
    (Real.rpow_nonneg hn0.le _) (Nat.cast_nonneg _)))
  have hfinite := main_gain_finite hg.2.1 hDT (div_nonneg hc.le (Real.sqrt_nonneg _)) (hu T · · hT)
  have hL := Real.log_le_log (by exact_mod_cast (show 0<T by omega) : (0:ℝ)<T) (Nat.floor_le (Real.rpow_nonneg hn0.le ε))
  rw [Real.log_rpow hn0] at hL
  have hs := Real.sqrt_le_sqrt hL
  rw [Real.sqrt_mul he.le] at hs
  have hs1 := Real.sqrt_pos.mpr he
  have hs2 := Real.sqrt_pos.mpr hl
  have hcoef : c / (Real.sqrt ε * Real.sqrt (Real.log N)) ≤ c / Real.sqrt (Real.log T) :=
    div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr hTlog) hs
  refine le_trans (add_le_add le_rfl ?_) hfinite
  calc (c/4)*Real.sqrt ε / Real.sqrt (Real.log N)
      = (c / (Real.sqrt ε * Real.sqrt (Real.log N))) * (ε/4) := by
        field_simp; nlinarith only [Real.sq_sqrt he.le]
    _ ≤ _ := mul_le_mul hcoef hmass (by positivity) (by positivity)
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.Quadrature
section
open Finset Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
noncomputable def primeDensity (p : ℕ) : ℝ :=
  if p.Prime ∧ min p (Halves.label p) = 3 then 1/((p:ℝ)-1) else 0
private noncomputable def H (n : ℕ) : ℝ := Real.log (Real.log n)/2
private theorem interval_error : ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
    |(∑ p ∈ Ioc m n, primeDensity p) - (H n - H m)| ≤ C/Real.log m := by
  obtain ⟨A,hA,hL⟩ := mertens_reciprocal (a:=3) (Or.inr rfl)
  obtain ⟨B,hB,hU⟩ := mertens_inert_product
  refine ⟨A+B,by positivity,?_⟩
  intro m n hm hmn
  have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  let S := (Ioc m n).filter (fun p => p.Prime ∧ min p (Halves.label p) = 3)
  have h3 (p : ℕ) (hp : p ∈ S) : (3:ℝ) ≤ p := by
    have := (mem_Ioc.mp (mem_filter.mp hp).1).1
    exact_mod_cast (show 3 ≤ p by omega)
  have hsum : (∑ p ∈ Ioc m n, primeDensity p) = ∑ p ∈ S, 1/((p:ℝ)-1) := by
    rw [Finset.sum_filter]; rfl
  have hlow : (∑ p ∈ S, (1:ℝ)/p) ≤ ∑ p ∈ S, 1/((p:ℝ)-1) :=
    sum_le_sum fun p hp => one_div_le_one_div_of_le (by linarith [h3 p hp]) (by linarith)
  have hupp : (∑ p ∈ S, 1/((p:ℝ)-1)) ≤ Real.log (inverseSieveProduct m n) := by
    unfold inverseSieveProduct
    rw [Real.log_prod (fun p hp => by
      have hpp : 0 < (p:ℝ)-2 := by linarith [h3 p hp];
      exact (by positivity : 0 < 1+(1:ℝ)/((p:ℝ)-2)).ne')]
    apply sum_le_sum
    intro p hp
    have hh := h3 p hp
    have hd : 0 < (p:ℝ)-2 := by linarith
    have hh' : 0 < 1+(1:ℝ)/((p:ℝ)-2) := by positivity
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos hh')
    apply le_of_eq
    rw [show 1+(1:ℝ)/((p:ℝ)-2) = ((p:ℝ)-1)/((p:ℝ)-2) by field_simp; ring,inv_div]
    field_simp [show (p:ℝ)-1 ≠ 0 by linarith]
    ring
  have h1 := (abs_le.mp (hL m n hm hmn)).1
  have h2 := (abs_le.mp (hU m n hm hmn)).2
  change -_ ≤ (∑ p ∈ S, (1:ℝ)/p) - _ at h1
  rw [hsum,abs_le,add_div]
  dsimp only [H]
  constructor <;> linarith [div_pos hA hlog,div_pos hB hlog]
theorem mertens_weighted : ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
    ∀ f : ℕ → ℝ, (∀ k ∈ Icc m n, 0 ≤ f k) → MonotoneOn f (Set.Icc m n) →
    |∑ k ∈ Ioc m n, f k * (primeDensity k -
      (Real.log (Real.log k) - Real.log (Real.log (k-1:ℕ)))/2)| ≤
      C / Real.log m * f n := by
  obtain ⟨B,hB,hE⟩ := interval_error
  refine ⟨2*B,by positivity,?_⟩
  intro m n hm hmn f hpos hmono
  let g (p : ℕ) := primeDensity p - (H p - H (p-1))
  let E (k : ℕ) := (∑ p ∈ Ioc m k, primeDensity p) - (H k - H m)
  let L := B/Real.log m
  have herr (k : ℕ) (hk : m ≤ k) : |E k| ≤ L := hE m k hm hk
  have he (k : ℕ) (hk : m ≤ k) : E (k+1) = E k + g (k+1) := by
    simp only [E,g,show k+1-1=k by omega,sum_Ioc_succ_top hk]; ring
  have haux (k : ℕ) (hk : m ≤ k) (hkn : k ≤ n) :
      |(∑ p ∈ Ioc m k, f p*g p) - f k*E k| ≤ (f k-f m)*L := by
    induction k,hk using Nat.le_induction with
    | base => simp [E,Finset.Ioc_self]
    | succ k hk ih =>
      have hfk : f k ≤ f (k+1) := hmono ⟨hk,by omega⟩ ⟨by omega,hkn⟩ (by omega)
      rw [sum_Ioc_succ_top hk,he k hk]
      have eq : (∑ p ∈ Ioc m k, f p*g p) + f (k+1)*g (k+1) - f (k+1)*(E k+g (k+1)) =
          ((∑ p ∈ Ioc m k, f p*g p) - f k*E k) + (f k-f (k+1))*E k := by ring
      rw [eq]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr hfk)]
      nlinarith only [ih (by omega),mul_le_mul_of_nonneg_left (herr k hk) (sub_nonneg.mpr hfk)]
  have hm0 := hpos m (mem_Icc.mpr ⟨le_rfl,hmn⟩)
  have hn0 := hpos n (mem_Icc.mpr ⟨hmn,le_rfl⟩)
  have hL0 : 0 ≤ L := div_nonneg hB.le (Real.log_natCast_nonneg m)
  have hsum : (∑ k ∈ Ioc m n, f k * (primeDensity k -
      (Real.log (Real.log k)-Real.log (Real.log (k-1:ℕ)))/2)) = ∑ k ∈ Ioc m n, f k*g k := by
    apply sum_congr rfl; intro k _; dsimp [g,H]; ring
  rw [hsum]
  have habs := abs_add_le ((∑ k ∈ Ioc m n, f k*g k)-f n*E n) (f n*E n)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg hn0] at habs
  have hh := mul_le_mul_of_nonneg_left (herr n hmn) hn0
  dsimp only [L] at *
  rw [mul_div_assoc]
  nlinarith only [habs,haux n hmn le_rfl,hh,mul_nonneg hm0 hL0]
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.PrimeIntegral
section
open MeasureTheory Set Real Finset
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
private noncomputable def density (t : ℝ) := 1/(2*t*Real.log t)
private theorem density_cont {a b : ℝ} (ha : 1 < a) :
    ContinuousOn density (Icc a b) := by
  intro t ht
  have h := ha.trans_le ht.1
  have h0 : 0 < t := zero_lt_one.trans h
  have hl := Real.log_pos h
  unfold density
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)
private theorem density_integral {a b : ℝ} (ha : 1<a) (hab : a ≤ b) :
    (∫ t in a..b, density t) = (Real.log (Real.log b) - Real.log (Real.log a))/2 := by
  have hd (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt (fun u => Real.log (Real.log u)/2) (density t) t := by
    have h := ha.trans_le ((uIcc_of_le hab ▸ ht).1)
    have ht0 := zero_lt_one.trans h
    have h' := ((Real.hasDerivAt_log ht0.ne').log (Real.log_pos h).ne').div_const 2
    convert h' using 1
    dsimp [density]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((density_cont ha).intervalIntegrable_of_Icc hab)
  linarith only [h]
theorem prime_integral_upper : ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
    ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (m:ℝ) n) → MonotoneOn f (Set.Icc (m:ℝ) n) →
    0 ≤ f m →
    (∑ p ∈ Finset.Ioc m n, primeDensity p * f p) ≤
      (∫ t in (m:ℝ)..n, f t/(2*t*Real.log t)) + C/Real.log m * f n := by
  obtain ⟨C,hC,hQ⟩ := mertens_weighted
  refine ⟨C+1,by positivity,?_⟩
  intro m n hm hmn f hc hmon h0
  have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hmem (k : ℕ) (hk : k ∈ Finset.Icc m n) : (k:ℝ) ∈ Set.Icc (m:ℝ) n :=
    ⟨by exact_mod_cast (Finset.mem_Icc.mp hk).1,by exact_mod_cast (Finset.mem_Icc.mp hk).2⟩
  have mon : MonotoneOn (fun k : ℕ => f k) (Set.Icc m n) := fun _ ha _ hb hab =>
    hmon (hmem _ (Finset.mem_Icc.mpr ha)) (hmem _ (Finset.mem_Icc.mpr hb)) (by exact_mod_cast hab)
  have hQ' := (abs_le.mp (hQ m n hm hmn (fun k => f k) (fun k hk =>
    h0.trans (hmon ⟨le_rfl,hmn'⟩ (hmem k hk) (hmem k hk).1)) mon)).2
  let d (k : ℕ) := (Real.log (Real.log k) - Real.log (Real.log (k-1:ℕ)))/2
  let F (t : ℝ) := f t*density t
  have hcF : ContinuousOn F (Set.Icc (m:ℝ) n) := hc.mul (density_cont hm')
  have aux (k : ℕ) (hk : m ≤ k) (hkn : k ≤ n) :
      (∑ p ∈ Finset.Ioc m k, f p * d p) ≤ (∫ t in (m:ℝ)..k, F t) + (f k-f m)/Real.log m := by
    induction k,hk using Nat.le_induction with
    | base => simp [Finset.Ioc_self]
    | succ k hk ih =>
      have hk' : (m:ℝ) ≤ k := by exact_mod_cast hk
      have hn' : (k+1:ℕ) ≤ (n:ℝ) := by exact_mod_cast hkn
      have hkk : (k:ℝ) ≤ (k+1:ℕ) := by exact_mod_cast Nat.le_succ k
      have hmk := hm'.trans_le hk'
      have hl := Real.log_pos hm'
      have hdc := density_cont (b:=((k+1:ℕ):ℝ)) hmk
      have hi := hdc.intervalIntegrable_of_Icc (μ:=volume) hkk
      have hf1 := (hcF.mono (Set.Icc_subset_Icc le_rfl (hkk.trans hn'))).intervalIntegrable_of_Icc (μ:=volume) hk'
      have hf2 := (hcF.mono (Set.Icc_subset_Icc hk' hn')).intervalIntegrable_of_Icc (μ:=volume) hkk
      have hd : d (k+1) = ∫ t in (k:ℝ)..(k+1:ℕ), density t := by
        rw [density_integral hmk hkk]; simp [d]
      have hB : d (k+1) ≤ 1/Real.log m := by
        rw [hd]
        have h := intervalIntegral.integral_mono_on hkk hi
          (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ : ℝ => 1/Real.log m) volume k (k+1:ℕ))
          (fun t ht => by
            have ht0 := hk'.trans ht.1
            have h1 := hm'.trans_le ht0
            have h' := Real.log_le_log (zero_lt_one.trans hm') ht0
            unfold density
            apply one_div_le_one_div_of_le hl
            nlinarith only [h',mul_nonneg (by linarith : 0≤2*t-1) (Real.log_pos h1).le])
        simpa [intervalIntegral.integral_const,smul_eq_mul] using h
      have hleft : f k*d (k+1) ≤ ∫ t in (k:ℝ)..(k+1:ℕ), F t := by
        rw [hd,←intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on hkk (hi.const_mul _) hf2
        intro t ht
        apply mul_le_mul_of_nonneg_right (hmon ⟨hk',hkk.trans hn'⟩ ⟨hk'.trans ht.1,ht.2.trans hn'⟩ ht.1)
        unfold density
        have ht1 := hmk.trans_le ht.1
        have := Real.log_pos ht1
        positivity
      have hfk : f k ≤ f (k+1:ℕ) := hmon ⟨hk',hkk.trans hn'⟩ ⟨hk'.trans hkk,hn'⟩ hkk
      rw [Finset.sum_Ioc_succ_top hk,←intervalIntegral.integral_add_adjacent_intervals hf1 hf2]
      have hh := ih (by omega)
      have hw := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hfk)
      simp only [div_eq_mul_inv] at hh hw ⊢
      nlinarith only [hh,hleft,hw]
  change (∑ k ∈ Finset.Ioc m n, f k * (primeDensity k - d k)) ≤ _ at hQ'
  simp only [mul_sub,Finset.sum_sub_distrib] at hQ'
  have hf : F = fun t => f t/(2*t*Real.log t) := by funext t; dsimp [F,density]; ring
  have h := aux n hmn le_rfl
  rw [hf,sub_div] at h
  dsimp only at h
  simp_rw [mul_comm (primeDensity _) _]
  rw [add_div]
  have hnorm : f n/Real.log m = (1/Real.log m)*f n := by ring
  rw [hnorm] at h
  nlinarith only [hQ',h,div_nonneg h0 (Real.log_pos hm').le]
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.PrimeKernel
section
open Finset Set Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
theorem prime_kernel_upper : ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (L : ℝ) (g : ℝ → ℝ),
    2 ≤ m → m ≤ n → Real.log n < L → ContinuousOn g (Set.Ioi 0) →
    AntitoneOn g (Set.Ioi 0) → (∀ x : ℝ, 0 < x → 0 ≤ g x) →
    let W (t : ℝ) := g (SieveIntegrals.sieveCoordinate L t) / Real.sqrt (L-Real.log t)
    (∑ p ∈ Finset.Ioc m n, primeDensity p * W p) ≤
      (∫ v in SieveIntegrals.sieveCoordinate L n..SieveIntegrals.sieveCoordinate L m, g v / Real.sqrt (1+v^2)) / Real.sqrt L +
        C / Real.log m * W n := by
  obtain ⟨C,hC,hQ⟩ := prime_integral_upper
  refine ⟨C,hC,?_⟩
  intro m n L g hm hmn hn hc hmon hg
  let W (t : ℝ) := g (SieveIntegrals.sieveCoordinate L t) / Real.sqrt (L-Real.log t)
  have hm1 : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  let I := Set.Icc (m:ℝ) n
  have geo {x : ℝ} (hx : x ∈ I) : 0 < x ∧ 0 < Real.log x ∧ Real.log x < L := by
    have hx1 := hm1.trans_le hx.1
    exact ⟨zero_lt_one.trans hx1,Real.log_pos hx1,
      (Real.log_le_log (zero_lt_one.trans hx1) hx.2).trans_lt hn⟩
  have hgm := geo (show (m:ℝ) ∈ I from ⟨le_rfl,hmn'⟩)
  have hL := hgm.2.1.trans hgm.2.2
  have hv {x : ℝ} (hx : x ∈ I) : 0 < SieveIntegrals.sieveCoordinate L x :=
    Real.sqrt_pos.mpr (sub_pos.mpr ((one_lt_div (geo hx).2.1).mpr (geo hx).2.2))
  have hvc : ContinuousOn (SieveIntegrals.sieveCoordinate L) I := by
    intro x hx
    obtain ⟨h1,h2,_⟩ := geo hx
    apply ContinuousAt.continuousWithinAt
    unfold SieveIntegrals.sieveCoordinate
    fun_prop (disch := positivity)
  have hw : ContinuousOn W I := by
    apply (hc.comp hvc (fun _ hx => hv hx)).div
    · exact Real.continuous_sqrt.continuousOn.comp (continuousOn_const.sub
        (Real.continuousOn_log.mono fun x hx => (geo hx).1.ne')) (fun _ _ => Set.mem_univ _)
    · exact fun x hx => (Real.sqrt_pos.mpr (sub_pos.mpr (geo hx).2.2)).ne'
  have hwm : MonotoneOn W I := by
    intro x hx y hy hxy
    have ht := Real.log_le_log (geo hx).1 hxy
    have hV : SieveIntegrals.sieveCoordinate L y ≤ SieveIntegrals.sieveCoordinate L x := Real.sqrt_le_sqrt
      (sub_le_sub_right (div_le_div_of_nonneg_left hL.le (geo hx).2.1 ht) _)
    exact div_le_div₀ (hg _ (hv hy)) (hmon (hv hy) (hv hx) hV)
      (Real.sqrt_pos.mpr (sub_pos.mpr (geo hy).2.2)) (Real.sqrt_le_sqrt (by linarith))
  have h := hQ m n hm hmn W hw hwm (div_nonneg (hg _ (hv ⟨le_rfl,hmn'⟩)) (Real.sqrt_nonneg _))
  have hs := log_kernel_substitution (L:=L) hm1 hmn' hn g (hc.mono (by
    rintro _ ⟨x,hx,rfl⟩; exact hv hx))
  have he : (∫ t in (m:ℝ)..n, W t/(2*t*Real.log t)) =
      (∫ v in SieveIntegrals.sieveCoordinate L n..SieveIntegrals.sieveCoordinate L m, g v / Real.sqrt (1+v^2)) / Real.sqrt L := by
    apply (eq_div_iff (Real.sqrt_pos.mpr hL).ne').mpr
    rw [mul_comm,←hs]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [W]; ring
  rwa [he] at h
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.KernelEstimate
section
open Finset Set Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
noncomputable def profile (upper : Bool) (v : ℝ) : ℝ :=
  if upper then 1/max 2 (v^2) else 1/v^2
theorem discrete_kernel_estimate : ∃ C : ℝ, 0 < C ∧ ∀ (upper : Bool) (m n : ℕ) (L : ℝ),
    2 ≤ m → m ≤ n → Real.log n < L →
    (upper = false → 1 ≤ SieveIntegrals.sieveCoordinate L n) →
    let W (t : ℝ) := profile upper (SieveIntegrals.sieveCoordinate L t) / Real.sqrt (L-Real.log t)
    (∑ p ∈ Finset.Ioc m n, primeDensity p*W p) ≤
      (19/20:ℝ) / ((1+(SieveIntegrals.sieveCoordinate L n)^2)*Real.sqrt L) +
        C / Real.log m * W n := by
  obtain ⟨C,hC,hQ⟩ := prime_kernel_upper
  refine ⟨C,hC,?_⟩
  intro upper m n L hm hmn hn ha
  have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hml := Real.log_pos hm'
  have hln := Real.log_le_log (zero_lt_one.trans hm') (by exact_mod_cast hmn : (m:ℝ)≤n)
  have hL := (hml.trans_le hln).trans hn
  have hc : ContinuousOn (profile upper) (Set.Ioi 0) := by
    intro v hv
    have hv' : 0 < v := hv
    apply ContinuousAt.continuousWithinAt
    cases upper
    · change ContinuousAt (fun v : ℝ => 1/v^2) v
      fun_prop (disch := positivity)
    · change ContinuousAt (fun v : ℝ => 1/max 2 (v^2)) v
      fun_prop (disch := exact (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..)).ne')
  have hmon : AntitoneOn (profile upper) (Set.Ioi 0) := by
    intro x hx y hy hxy
    have h : x^2 ≤ y^2 := by gcongr; exact hx.le
    cases upper <;> simp only [profile,Bool.false_eq_true,ite_false,ite_true]
    · exact one_div_le_one_div_of_le (sq_pos_of_pos hx) h
    · exact one_div_le_one_div_of_le (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..)) (max_le_max_left _ h)
  have hp (v : ℝ) (hv : 0<v) : 0 ≤ profile upper v := by
    cases upper <;> simp only [profile,Bool.false_eq_true,ite_false,ite_true]
    · positivity
    · exact one_div_nonneg.mpr ((by norm_num : (0:ℝ) ≤ 2).trans (le_max_left ..))
  have h := hQ m n L (profile upper) hm hmn hn hc hmon hp
  dsimp only at h ⊢
  apply h.trans (add_le_add _ le_rfl)
  let u := SieveIntegrals.sieveCoordinate L n
  let b := SieveIntegrals.sieveCoordinate L m
  have hub : u ≤ b := Real.sqrt_le_sqrt
    (sub_le_sub_right (div_le_div_of_nonneg_left hL.le hml hln) _)
  have H := kernel_contraction (u:=u) (b:=b) (Real.sqrt_nonneg _) hub
  have HK : (∫ v in u..b, profile upper v / Real.sqrt (1+v^2)) ≤ (19/20:ℝ)/(1+u^2) := by
    cases upper with
    | false =>
      apply le_trans _ (H.1 (ha rfl))
      apply le_of_eq
      apply intervalIntegral.integral_congr; intro x _; change (1/x^2)/_ = 1/(x^2*Real.sqrt (1+x^2))
      ring
    | true =>
      apply le_trans _ H.2
      apply le_of_eq
      apply intervalIntegral.integral_congr; intro x _; change (1/max 2 (x^2))/_ = 1/(max 2 (x^2)*Real.sqrt (1+x^2))
      ring
  exact (div_le_div_of_nonneg_right HK (Real.sqrt_nonneg L)).trans_eq (div_div ..)
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.Interior
section
open Finset Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
theorem interior_contraction : ∃ M : ℝ, ∀ (upper : Bool) (m n : ℕ) (L : ℝ),
    2 ≤ m → m ≤ n → M ≤ Real.log m → 2*Real.log n ≤ L →
    let W (t : ℝ) := profile upper (SieveIntegrals.sieveCoordinate L t) / Real.sqrt (L-Real.log t)
    (∑ p ∈ Finset.Ioc m n, primeDensity p*W p) ≤
      (39/40:ℝ)/((1+(SieveIntegrals.sieveCoordinate L n)^2)*Real.sqrt L) := by
  obtain ⟨C,hC,H⟩ := discrete_kernel_estimate
  refine ⟨160*C,?_⟩
  intro upper m n L hm hmn hM hn
  have hml := Real.log_pos (by exact_mod_cast (show 1 < m by omega) : (1:ℝ) < m)
  have hnl : 0 < Real.log n := hml.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast hmn))
  have hL : 0 < L := by linarith
  have hd : 0 < L-log n := by linarith
  let u := SieveIntegrals.sieveCoordinate L n
  have hu2 : u^2 = L/log n - 1 := Real.sq_sqrt (by
    apply sub_nonneg.mpr ((one_le_div hnl).mpr (by linarith)))
  have hu1 : 1 ≤ u^2 := by rw [hu2]; exact (le_sub_iff_add_le).mpr ((le_div_iff₀ hnl).mpr (by linarith))
  have hu : 1 ≤ u := by nlinarith [show 0 ≤ u from Real.sqrt_nonneg _]
  have H' := H upper m n L hm hmn (by linarith) (fun _ => hu)
  have hprof : profile upper u ≤ 1/u^2 := by
    cases upper with
    | false => rfl
    | true => exact one_div_le_one_div_of_le (by linarith) (le_max_right ..)
  have hnorm : profile upper u*(1+u^2) ≤ 2 := by
    apply (mul_le_mul_of_nonneg_right hprof (by positivity)).trans
    rw [one_div,mul_comm,←div_eq_mul_inv,div_le_iff₀ (by positivity : 0<u^2)]
    linarith
  have hroot : Real.sqrt L ≤ 2*Real.sqrt (L-log n) := by
    have hs := Real.sqrt_le_sqrt (show L ≤ 4*(L-log n) by linarith)
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt (4:ℝ)=2 by norm_num] at hs
  have hweight : profile upper u/Real.sqrt (L-log n) ≤ 4/((1+u^2)*Real.sqrt L) := by
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hd) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg L),hroot]
  have hC' : C/log m ≤ 1/160 := (div_le_iff₀ hml).mpr (by linarith)
  dsimp only at H' ⊢
  apply H'.trans
  change (19/20:ℝ)/((1+u^2)*Real.sqrt L) + C/log m*(profile upper u/_) ≤ _
  have he := mul_le_mul hC' hweight (by
    have hp : 0 ≤ profile upper u := by
      cases upper <;> simp [profile]
      positivity
    exact div_nonneg hp (Real.sqrt_nonneg _)) (by norm_num)
  change _ ≤ (39/40:ℝ)/((1+u^2)*Real.sqrt L)
  exact (add_le_add le_rfl he).trans_eq (by ring)
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.SplitPrimeIntegral
section
open Finset Set Real MeasureTheory
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
theorem prime_integral_split : ∃ C : ℝ, 0 < C ∧ ∀ m k n : ℕ, 2 ≤ m → m ≤ k → k ≤ n →
    ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (m:ℝ) n) → MonotoneOn f (Set.Icc (m:ℝ) n) →
    0 ≤ f m →
    (∑ p ∈ Finset.Ioc m n, primeDensity p * f p) ≤
      (∫ t in (m:ℝ)..n, f t/(2*t*Real.log t)) + C/Real.log m*f k + C/Real.log k*f n := by
  obtain ⟨C,hC,hQ⟩ := prime_integral_upper
  refine ⟨C,hC,?_⟩
  intro m k n hm hmk hkn f hc hf h0
  have hmk' : (m:ℝ) ≤ k := by exact_mod_cast hmk
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have s1 := Set.Icc_subset_Icc (le_refl (m:ℝ)) hkn'
  have s2 := Set.Icc_subset_Icc hmk' (le_refl (n:ℝ))
  have h1 := hQ m k hm hmk f (hc.mono s1) (hf.mono s1) h0
  have h2 := hQ k n (hm.trans hmk) hkn f (hc.mono s2) (hf.mono s2)
    (h0.trans (hf ⟨le_rfl,hmk'.trans hkn'⟩ ⟨hmk',hkn'⟩ hmk'))
  let F (t : ℝ) := f t/(2*t*Real.log t)
  have hcF : ContinuousOn F (Set.Icc (m:ℝ) n) := by
    intro t ht
    have hm1 : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
    have ht1 := hm1.trans_le ht.1
    have ht0 := zero_lt_one.trans ht1
    have hlog := Real.log_pos ht1
    apply (hc t ht).div
    · fun_prop (disch := positivity)
    · positivity
  have hi := intervalIntegral.integral_add_adjacent_intervals
    ((hcF.mono s1).intervalIntegrable_of_Icc (μ:=volume) hmk')
    ((hcF.mono s2).intervalIntegrable_of_Icc (μ:=volume) hkn')
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hmk hkn,Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
  dsimp only [F] at hi
  linarith only [h1,h2,hi]
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.SplitKernel
section
open Finset Set Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
theorem prime_kernel_split : ∃ C : ℝ, 0 < C ∧ ∀ (m k n : ℕ) (L : ℝ) (g : ℝ → ℝ),
    2 ≤ m → m ≤ k → k ≤ n → Real.log n < L → ContinuousOn g (Set.Ioi 0) →
    AntitoneOn g (Set.Ioi 0) → (∀ x : ℝ, 0 < x → 0 ≤ g x) →
    let W (t : ℝ) := g (SieveIntegrals.sieveCoordinate L t) / Real.sqrt (L-Real.log t)
    (∑ p ∈ Finset.Ioc m n, primeDensity p * W p) ≤
      (∫ v in SieveIntegrals.sieveCoordinate L n..SieveIntegrals.sieveCoordinate L m, g v / Real.sqrt (1+v^2)) / Real.sqrt L +
        C / Real.log m * W k + C / Real.log k * W n := by
  obtain ⟨C,hC,hQ⟩ := prime_integral_split
  refine ⟨C,hC,?_⟩
  intro m k n L g hm hmk hkn hn hc hmon hg
  have hmn := hmk.trans hkn
  let W (t : ℝ) := g (SieveIntegrals.sieveCoordinate L t) / Real.sqrt (L-Real.log t)
  have hm1 : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  let I := Set.Icc (m:ℝ) n
  have geo {x : ℝ} (hx : x ∈ I) : 0 < x ∧ 0 < Real.log x ∧ Real.log x < L := by
    have hx1 := hm1.trans_le hx.1
    exact ⟨zero_lt_one.trans hx1,Real.log_pos hx1,
      (Real.log_le_log (zero_lt_one.trans hx1) hx.2).trans_lt hn⟩
  have hgm := geo (show (m:ℝ) ∈ I from ⟨le_rfl,hmn'⟩)
  have hL := hgm.2.1.trans hgm.2.2
  have hv {x : ℝ} (hx : x ∈ I) : 0 < SieveIntegrals.sieveCoordinate L x :=
    Real.sqrt_pos.mpr (sub_pos.mpr ((one_lt_div (geo hx).2.1).mpr (geo hx).2.2))
  have hvc : ContinuousOn (SieveIntegrals.sieveCoordinate L) I := by
    intro x hx
    obtain ⟨h1,h2,_⟩ := geo hx
    apply ContinuousAt.continuousWithinAt
    unfold SieveIntegrals.sieveCoordinate
    fun_prop (disch := positivity)
  have hw : ContinuousOn W I := by
    apply (hc.comp hvc (fun _ hx => hv hx)).div
    · exact Real.continuous_sqrt.continuousOn.comp (continuousOn_const.sub
        (Real.continuousOn_log.mono fun x hx => (geo hx).1.ne')) (fun _ _ => Set.mem_univ _)
    · exact fun x hx => (Real.sqrt_pos.mpr (sub_pos.mpr (geo hx).2.2)).ne'
  have hwm : MonotoneOn W I := by
    intro x hx y hy hxy
    have ht := Real.log_le_log (geo hx).1 hxy
    have hV : SieveIntegrals.sieveCoordinate L y ≤ SieveIntegrals.sieveCoordinate L x := Real.sqrt_le_sqrt
      (sub_le_sub_right (div_le_div_of_nonneg_left hL.le (geo hx).2.1 ht) _)
    exact div_le_div₀ (hg _ (hv hy)) (hmon (hv hy) (hv hx) hV)
      (Real.sqrt_pos.mpr (sub_pos.mpr (geo hy).2.2)) (Real.sqrt_le_sqrt (by linarith))
  have h := hQ m k n hm hmk hkn W hw hwm (div_nonneg (hg _ (hv ⟨le_rfl,hmn'⟩)) (Real.sqrt_nonneg _))
  have hs := log_kernel_substitution (L:=L) hm1 hmn' hn g (hc.mono (by
    rintro _ ⟨x,hx,rfl⟩; exact hv hx))
  have he : (∫ t in (m:ℝ)..n, W t/(2*t*Real.log t)) =
      (∫ v in SieveIntegrals.sieveCoordinate L n..SieveIntegrals.sieveCoordinate L m, g v / Real.sqrt (1+v^2)) / Real.sqrt L := by
    apply (eq_div_iff (Real.sqrt_pos.mpr hL).ne').mpr
    rw [mul_comm,←hs]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [W]; ring
  rwa [he] at h
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.SplitEstimate
section
open Finset Set Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
theorem discrete_kernel_split : ∃ C : ℝ, 0 < C ∧ ∀ (upper : Bool) (m k n : ℕ) (L : ℝ),
    2 ≤ m → m ≤ k → k ≤ n → Real.log n < L →
    (upper = false → 1 ≤ SieveIntegrals.sieveCoordinate L n) →
    let W (t : ℝ) := profile upper (SieveIntegrals.sieveCoordinate L t) / Real.sqrt (L-Real.log t)
    (∑ p ∈ Finset.Ioc m n, primeDensity p*W p) ≤
      (19/20:ℝ) / ((1+(SieveIntegrals.sieveCoordinate L n)^2)*Real.sqrt L) +
        C / Real.log m * W k + C / Real.log k * W n := by
  obtain ⟨C,hC,hQ⟩ := prime_kernel_split
  refine ⟨C,hC,?_⟩
  intro upper m k n L hm hmk hkn hn ha
  have hmn := hmk.trans hkn
  have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hml := Real.log_pos hm'
  have hln := Real.log_le_log (zero_lt_one.trans hm') (by exact_mod_cast hmn : (m:ℝ)≤n)
  have hL := (hml.trans_le hln).trans hn
  have hc : ContinuousOn (profile upper) (Set.Ioi 0) := by
    intro v hv
    have hv' : 0 < v := hv
    apply ContinuousAt.continuousWithinAt
    cases upper
    · change ContinuousAt (fun v : ℝ => 1/v^2) v
      fun_prop (disch := positivity)
    · change ContinuousAt (fun v : ℝ => 1/max 2 (v^2)) v
      fun_prop (disch := exact (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..)).ne')
  have hmon : AntitoneOn (profile upper) (Set.Ioi 0) := by
    intro x hx y hy hxy
    have h : x^2 ≤ y^2 := by gcongr; exact hx.le
    cases upper <;> simp only [profile,Bool.false_eq_true,ite_false,ite_true]
    · exact one_div_le_one_div_of_le (sq_pos_of_pos hx) h
    · exact one_div_le_one_div_of_le (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..)) (max_le_max_left _ h)
  have hp (v : ℝ) (hv : 0<v) : 0 ≤ profile upper v := by
    cases upper <;> simp only [profile,Bool.false_eq_true,ite_false,ite_true]
    · positivity
    · exact one_div_nonneg.mpr ((by norm_num : (0:ℝ) ≤ 2).trans (le_max_left ..))
  have h := hQ m k n L (profile upper) hm hmk hkn hn hc hmon hp
  dsimp only at h ⊢
  apply h.trans (add_le_add (add_le_add _ le_rfl) le_rfl)
  let u := SieveIntegrals.sieveCoordinate L n
  let b := SieveIntegrals.sieveCoordinate L m
  have hub : u ≤ b := Real.sqrt_le_sqrt
    (sub_le_sub_right (div_le_div_of_nonneg_left hL.le hml hln) _)
  have H := kernel_contraction (u:=u) (b:=b) (Real.sqrt_nonneg _) hub
  have HK : (∫ v in u..b, profile upper v / Real.sqrt (1+v^2)) ≤ (19/20:ℝ)/(1+u^2) := by
    cases upper with
    | false =>
      apply le_trans _ (H.1 (ha rfl))
      apply le_of_eq
      apply intervalIntegral.integral_congr; intro x _; change (1/x^2)/_ = 1/(x^2*Real.sqrt (1+x^2))
      ring
    | true =>
      apply le_trans _ H.2
      apply le_of_eq
      apply intervalIntegral.integral_congr; intro x _; change (1/max 2 (x^2))/_ = 1/(max 2 (x^2)*Real.sqrt (1+x^2))
      ring
  exact (div_le_div_of_nonneg_right HK (Real.sqrt_nonneg L)).trans_eq (div_div ..)
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.GlobalContraction
section
open Finset Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
theorem global_contraction : ∃ M : ℝ, ∀ (upper : Bool) (m n : ℕ) (L : ℝ),
    2 ≤ m → m ≤ n → M ≤ Real.log m → Real.log n + 1 ≤ L →
    (upper = false → 2*Real.log n ≤ L) →
    let W (t : ℝ) := profile upper (SieveIntegrals.sieveCoordinate L t) / Real.sqrt (L-Real.log t)
    (∑ p ∈ Finset.Ioc m n, primeDensity p*W p) ≤
      (39/40:ℝ)/((1+(SieveIntegrals.sieveCoordinate L n)^2)*Real.sqrt L) := by
  obtain ⟨B,hB⟩ := interior_contraction
  obtain ⟨C,hC,hQ⟩ := discrete_kernel_split
  refine ⟨max B (max 4 (max (320*C) ((640*C)^2))),?_⟩
  intro upper m n L hm hmn hM hgap hfalse
  rcases max_le_iff.mp hM with ⟨hB',hM'⟩
  by_cases hi : 2*log n ≤ L
  · exact hB upper m n L hm hmn hB' hi
  cases upper with
  | false => exact False.elim (hi (hfalse rfl))
  | true =>
    rcases max_le_iff.mp hM' with ⟨hm4,hM''⟩
    rcases max_le_iff.mp hM'' with ⟨h320,h640⟩
    have hml : 0 < log m := by linarith
    have hmn' : log m ≤ log n := log_le_log (by positivity) (by exact_mod_cast hmn)
    have hnl := hml.trans_le hmn'
    have hL : 0 < L := by linarith
    have hs := Real.sqrt_pos.mpr hL
    have hsr := Real.sq_sqrt hL.le
    have h640' : 640*C ≤ sqrt L := by nlinarith
    let k := max m ⌊exp (L/2)⌋₊
    have hmk : m ≤ k := le_max_left .. 
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hkn : k ≤ n := max_le hmn (Nat.floor_le_of_le (by
      rw [← Real.log_le_log_iff (Real.exp_pos _) hn0,Real.log_exp]; linarith))
    have hx : 2 ≤ exp (L/4) := by linarith [Real.add_one_le_exp (L/4)]
    have hfloor := Nat.lt_floor_add_one (exp (L/2))
    have hex : exp (L/2) = (exp (L/4))^2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hlogk : L/4 ≤ log k := by
      rw [← Real.exp_le_exp,Real.exp_log (by exact_mod_cast (show 0 < k by omega))]
      have hf : exp (L/4) ≤ (⌊exp (L/2)⌋₊:ℝ) := by nth_rw 1 [hex] at hfloor; nlinarith [mul_nonneg (sub_nonneg.mpr hx) (Real.exp_pos (L/4)).le]
      exact hf.trans (by exact_mod_cast (le_max_right m ⌊exp (L/2)⌋₊))
    have hklog : 0 < log k := by linarith
    have hkerr : C/log k ≤ (1/160)/sqrt L := by
      apply (div_le_div_iff₀ hklog hs).mpr
      nlinarith only [mul_le_mul_of_nonneg_right h640' hs.le,hlogk,hsr]
    let W (t : ℝ) := profile true (SieveIntegrals.sieveCoordinate L t)/sqrt (L-log t)
    have hp (v : ℝ) : profile true v ≤ 1 := by
      change 1/max 2 (v^2) ≤ _
      exact (div_le_one (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..))).mpr
        ((by norm_num : (1:ℝ)≤2).trans (le_max_left ..))
    have hW {t : ℝ} (h : 1 ≤ L-log t) : W t ≤ 1 := by
      have hs' : 1 ≤ sqrt (L-log t) := Real.le_sqrt_of_sq_le (by linarith)
      exact (div_le_one (by linarith)).mpr ((hp _).trans hs')
    have hnW : W n ≤ 1 := hW (by linarith)
    have err₂ : C/log k*W n ≤ (1/160)/sqrt L :=
      (mul_le_mul_of_nonneg_left hnW (div_nonneg hC.le hklog.le)).trans (by simpa using hkerr)
    have err₁ : C/log m*W k ≤ (1/160)/sqrt L := by
      by_cases he : k = m
      · rw [← he]
        apply (mul_le_mul_of_nonneg_left (hW (t:=k) (by
          have h := log_le_log (by positivity : 0 < (k:ℝ)) (by exact_mod_cast hkn : (k:ℝ)≤n)
          linarith)) (div_nonneg hC.le hklog.le)).trans
        simpa using hkerr
      · have hk : k = ⌊exp (L/2)⌋₊ := max_eq_right (by dsimp [k] at he; omega)
        have hk' : (k:ℝ) ≤ exp (L/2) := by rw [hk]; exact Nat.floor_le (Real.exp_pos _).le
        have hk2 := log_le_log (by positivity : 0 < (k:ℝ)) hk'
        rw [Real.log_exp] at hk2
        have hroot := sqrt_pos.mpr (by linarith : 0 < L-log k)
        have hcomp : sqrt L ≤ 2*sqrt (L-log k) := by
          have h := Real.sqrt_le_sqrt (by linarith : L ≤ 4*(L-log k))
          rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show sqrt (4:ℝ)=2 by norm_num] at h
        have hweight : W k ≤ 2/sqrt L := by
          apply (div_le_div_iff₀ hroot hs).mpr
          exact (mul_le_mul_of_nonneg_right (hp _) hs.le).trans (by simpa using hcomp)
        have herr : C/log m ≤ 1/320 := (div_le_iff₀ hml).mpr (by linarith)
        calc
          _ ≤ C/log m * (2/sqrt L) := mul_le_mul_of_nonneg_left hweight (by positivity)
          _ ≤ (1/320)*(2/sqrt L) := mul_le_mul_of_nonneg_right herr (by positivity)
          _ = _ := by ring
    let u := SieveIntegrals.sieveCoordinate L n
    have hu : u^2 = L/log n - 1 := Real.sq_sqrt (sub_nonneg.mpr ((one_le_div hnl).mpr (by linarith)))
    have hu' : 1+u^2 ≤ 2 := by rw [hu]; have := (div_le_iff₀ hnl).mpr (le_of_not_ge hi); linarith
    have hest := hQ true m k n L hm hmk hkn (by linarith) (by simp)
    change _ ≤ (19/20:ℝ)/((1+u^2)*sqrt L) + C/log m * W k + C/log k * W n at hest
    change _ ≤ (39/40:ℝ)/((1+u^2)*sqrt L)
    have hr : (1/80:ℝ)/sqrt L ≤ (1/40:ℝ)/((1+u^2)*sqrt L) := by
      apply (div_le_div_iff₀ hs (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hu' hs.le]
    calc
      _ ≤ (19/20:ℝ)/((1+u^2)*sqrt L) + _ + _ := hest
      _ ≤ (19/20:ℝ)/((1+u^2)*sqrt L) + (1/80)/sqrt L := by
        rw [show (1/80:ℝ)/sqrt L = (1/160)/sqrt L + (1/160)/sqrt L by ring]
        linarith only [err₁,err₂]
      _ ≤ _ := (add_le_add (le_refl _) hr).trans_eq (by ring)
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.DualBuchstab
section
open Finset
open scoped ArithmeticFunction.Moebius
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
noncomputable def lowerReal (y : ℝ) (z : ℕ) : ℝ :=
  ∑ d ∈ (modulus z).divisors, IwaniecShift.Rosser.betaSieveLower 1 y d / (d.totient : ℝ)
private theorem upper_prime_mul {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) (y : ℝ)
    (hlt : ∀ q ∈ d.primeFactors, q < p) :
    IwaniecShift.Rosser.betaSieveUpper 1 y (p*d) =
      if (p:ℝ)^2 < y then -IwaniecShift.Rosser.betaSieveLower 1 (y/p) d else 0 := by
  have hc : p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun h =>
    (hlt p (Nat.mem_primeFactors.mpr ⟨hp,h,hd⟩)).false)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  by_cases hs : (p:ℝ)^2 < y
  case neg =>
    rw [ite_eq_right hs]
    unfold IwaniecShift.Rosser.betaSieveUpper IwaniecShift.Rosser.rosserWeightsPlus
    apply ite_eq_right
    rintro ⟨_,_,h⟩
    rw [IwaniecShift.Rosser.descPrimeList_mul_of_gt hp hd hlt,IwaniecShift.Rosser.rosserCondPlus] at h
    apply hs
    simpa [IwaniecShift.Rosser.rosserTruncationFactor,pow_two] using h.1
  rw [ite_eq_left hs]
  have hcond (L : List ℕ) :
      IwaniecShift.Rosser.rosserCondPlus (fun t => IwaniecShift.Rosser.rosserTruncationFactor 1 t < y) (p :: L) ↔
      IwaniecShift.Rosser.rosserCondMinus (fun t => IwaniecShift.Rosser.rosserTruncationFactor 1 t < y/p) L := by
    rw [IwaniecShift.Rosser.rosserCondPlus,(IwaniecShift.Rosser.rosserCond_iff_prefixes L _).2,(IwaniecShift.Rosser.rosserCond_iff_prefixes L _).2]
    have hfirst : IwaniecShift.Rosser.rosserTruncationFactor 1 [p] < y := by
      simpa [IwaniecShift.Rosser.rosserTruncationFactor,pow_two] using hs
    rw [and_iff_right hfirst]
    have hiff (j : ℕ) (hj : 2 ≤ j) (hjL : j ≤ L.length) :
        IwaniecShift.Rosser.rosserTruncationFactor 1 (p :: L.take j) < y ↔
        IwaniecShift.Rosser.rosserTruncationFactor 1 (L.take j) < y/p := by
      have hn : L.take j ≠ [] := List.ne_nil_of_length_pos (by
        rw [List.length_take]; omega)
      generalize L.take j = t at hn ⊢
      cases t with
      | nil => exact (hn rfl).elim
      | cons a t =>
        rw [lt_div_iff₀ hp0]
        simp only [IwaniecShift.Rosser.rosserTruncationFactor,List.prod_cons,Nat.cast_mul,Real.rpow_one]
        have hlast : (p :: a :: t).getLastD 1 = (a :: t).getLastD 1 := rfl
        rw [hlast]; ring_nf
    exact ⟨fun h j he hj hL => (hiff j hj hL).mp (h j he hj hL),
      fun h j he hj hL => (hiff j hj hL).mpr (h j he hj hL)⟩
  let c := IwaniecShift.Rosser.rosserCondMinus (fun L => IwaniecShift.Rosser.rosserTruncationFactor 1 L < y/p) (IwaniecShift.Rosser.descPrimeList d)
  have iff' : (Squarefree (p*d) ∧ p*d ≠ 0 ∧
      IwaniecShift.Rosser.rosserCondPlus (fun L => IwaniecShift.Rosser.rosserTruncationFactor 1 L < y) (IwaniecShift.Rosser.descPrimeList (p*d))) ↔
      Squarefree d ∧ d ≠ 0 ∧ c := by
    rw [IwaniecShift.Rosser.descPrimeList_mul_of_gt hp hd hlt,hcond,Nat.squarefree_mul_iff]
    exact ⟨fun h => ⟨h.1.2.2,hd,h.2.2⟩,
      fun h => ⟨⟨hc,hp.squarefree,h.1⟩,Nat.mul_ne_zero hp.ne_zero hd,h.2.2⟩⟩
  unfold IwaniecShift.Rosser.betaSieveLower IwaniecShift.Rosser.betaSieveUpper IwaniecShift.Rosser.rosserWeightsMinus IwaniecShift.Rosser.rosserWeightsPlus
  by_cases h : Squarefree d ∧ d ≠ 0 ∧ c
  · rw [ite_eq_left (iff'.mpr h),ite_eq_left h,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      ArithmeticFunction.moebius_apply_prime hp]; push_cast; ring
  · rw [ite_eq_right (fun hh => h (iff'.mp hh)),ite_eq_right h,neg_zero]
theorem upper_buchstab_step {p : ℕ} (hp : p.Prime) (hp3 : min p (Halves.label p) = 3) (y : ℝ) :
    upperMain y (p+1) = upperMain y p -
      (if (p:ℝ)^2 < y then lowerReal (y/p) p / ((p:ℝ)-1) else 0) := by
  have hc := coprime_cutoff_modulus hp
  unfold upperMain
  rw [modulus_step hp hp3, sum_divisors_prime_mul hp hc, sub_eq_add_neg]
  congr 1
  have hs (d : ℕ) (hd : d ∈ (modulus p).divisors) :=
    let hd' := (Nat.mem_divisors.mp hd).1
    upper_prime_mul hp (ne_zero_of_dvd_ne_zero (modulus_ne_zero p) hd') y
      (fun q hq => ((prime_dvd_modulus (Nat.prime_of_mem_primeFactors hq)).mp
        ((Nat.dvd_of_mem_primeFactors hq).trans hd')).1)
  split_ifs with h
  · unfold lowerReal
    rw [sum_div,← sum_neg_distrib]
    apply sum_congr rfl
    intro d hd
    rw [hs d hd, ite_eq_left h, Nat.totient_mul (hc.coprime_dvd_right (Nat.mem_divisors.mp hd).1),
      Nat.cast_mul,Nat.totient_prime hp,Nat.cast_sub hp.one_le]
    simp only [Nat.cast_one, div_eq_mul_inv, mul_inv_rev, neg_mul]
    ring
  · rw [neg_zero]
    exact sum_eq_zero (fun d hd => by rw [hs d hd,ite_eq_right h,zero_div])
private theorem lower_prime_mul {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) (y : ℝ)
    (hlt : ∀ q ∈ d.primeFactors, q < p) :
    IwaniecShift.Rosser.betaSieveLower 1 y (p*d) = -IwaniecShift.Rosser.betaSieveUpper 1 (y/p) d := by
  have hc : p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun h =>
    (hlt p (Nat.mem_primeFactors.mpr ⟨hp,h,hd⟩)).false)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hcond (L : List ℕ) :
      IwaniecShift.Rosser.rosserCondMinus (fun t => IwaniecShift.Rosser.rosserTruncationFactor 1 t < y) (p :: L) ↔
      IwaniecShift.Rosser.rosserCondPlus (fun t => IwaniecShift.Rosser.rosserTruncationFactor 1 t < y/p) L := by
    rw [IwaniecShift.Rosser.rosserCondMinus,(IwaniecShift.Rosser.rosserCond_iff_prefixes L _).1,(IwaniecShift.Rosser.rosserCond_iff_prefixes L _).1]
    have hiff (j : ℕ) (hj : Odd j) (hjL : j ≤ L.length) :
        IwaniecShift.Rosser.rosserTruncationFactor 1 (p :: L.take j) < y ↔
        IwaniecShift.Rosser.rosserTruncationFactor 1 (L.take j) < y/p := by
      have hn : L.take j ≠ [] := List.ne_nil_of_length_pos (by
        rw [List.length_take]; have := hj.pos; omega)
      generalize L.take j = t at hn ⊢
      cases t with
      | nil => exact (hn rfl).elim
      | cons a t =>
        rw [lt_div_iff₀ hp0]
        simp only [IwaniecShift.Rosser.rosserTruncationFactor,List.prod_cons,Nat.cast_mul,Real.rpow_one]
        have hlast : (p :: a :: t).getLastD 1 = (a :: t).getLastD 1 := rfl
        rw [hlast]; ring_nf
    exact ⟨fun h j hj hL => (hiff j hj hL).mp (h j hj hL),
      fun h j hj hL => (hiff j hj hL).mpr (h j hj hL)⟩
  let c := IwaniecShift.Rosser.rosserCondPlus (fun L => IwaniecShift.Rosser.rosserTruncationFactor 1 L < y/p) (IwaniecShift.Rosser.descPrimeList d)
  have iff' : (Squarefree (p*d) ∧ p*d ≠ 0 ∧
      IwaniecShift.Rosser.rosserCondMinus (fun L => IwaniecShift.Rosser.rosserTruncationFactor 1 L < y) (IwaniecShift.Rosser.descPrimeList (p*d))) ↔
      Squarefree d ∧ d ≠ 0 ∧ c := by
    rw [IwaniecShift.Rosser.descPrimeList_mul_of_gt hp hd hlt,hcond,Nat.squarefree_mul_iff]
    exact ⟨fun h => ⟨h.1.2.2,hd,h.2.2⟩,
      fun h => ⟨⟨hc,hp.squarefree,h.1⟩,Nat.mul_ne_zero hp.ne_zero hd,h.2.2⟩⟩
  unfold IwaniecShift.Rosser.betaSieveLower IwaniecShift.Rosser.betaSieveUpper IwaniecShift.Rosser.rosserWeightsMinus IwaniecShift.Rosser.rosserWeightsPlus
  by_cases h : Squarefree d ∧ d ≠ 0 ∧ c
  · rw [ite_eq_left (iff'.mpr h),ite_eq_left h,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      ArithmeticFunction.moebius_apply_prime hp]; push_cast; ring
  · rw [ite_eq_right (fun hh => h (iff'.mp hh)),ite_eq_right h,neg_zero]
theorem lower_real_step {p : ℕ} (D : ℝ) (hp : p.Prime) (hp3 : min p (Halves.label p) = 3) :
    lowerReal D (p+1) = lowerReal D p - upperMain ((D:ℝ)/p) p / ((p:ℝ)-1) := by
  have hc := coprime_cutoff_modulus hp
  unfold lowerReal
  rw [modulus_step hp hp3,
    sum_divisors_prime_mul hp hc]
  rw [sub_eq_add_neg]; congr 1
  unfold upperMain; rw [sum_div,← sum_neg_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := (Nat.mem_divisors.mp hd).1
  have hd0 := ne_zero_of_dvd_ne_zero (modulus_ne_zero p) hd'
  have hsmall (q : ℕ) (hq : q ∈ d.primeFactors) := ((prime_dvd_modulus
      (Nat.prime_of_mem_primeFactors hq)).mp ((Nat.dvd_of_mem_primeFactors hq).trans hd')).1
  change IwaniecShift.Rosser.betaSieveLower 1 D (p*d) / _ = _
  rw [lower_prime_mul hp hd0 _ hsmall,Nat.totient_mul (hc.coprime_dvd_right hd'),Nat.cast_mul,
    Nat.totient_prime hp,Nat.cast_sub hp.one_le]
  simp only [Nat.cast_one, div_eq_mul_inv, mul_inv_rev,neg_mul]; ring
theorem lower_eq_lowerReal {D z : ℕ} (hD : 1 < D) (hz : z ≤ D) :
    lowerMain D z = lowerReal D z := by
  apply sum_subset (filter_subset ..)
  intro d hd hnot
  have hgt : D < d := by simpa [hd] using hnot
  rw [IwaniecShift.Rosser.betaSieveLower_eq_zero_of_le (le_refl 1) (by exact_mod_cast hD) _ (by exact_mod_cast hgt.le),zero_div]
  intro q hq
  have hdq := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.mem_divisors.mp hd).1
  exact_mod_cast ((prime_dvd_modulus (Nat.prime_of_mem_primeFactors hq)).mp hdq).1.trans_le hz
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.Terminal
section
open Finset Filter
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
private theorem euler_succ {p : ℕ} (h : p.Prime ∧ min p (Halves.label p) = 3) :
    sieveEuler (p+1) = (1-1/((p:ℝ)-1))*sieveEuler p := by
  simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]
private theorem euler_skip {p : ℕ} (h : ¬(p.Prime ∧ min p (Halves.label p) = 3)) :
    sieveEuler (p+1) = sieveEuler p := by
  simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]
theorem lower_defect (y : ℝ) (z : ℕ) :
    sieveEuler z - lowerReal y z =
      ∑ p ∈ inertPrimes z, (upperMain (y/p) p - sieveEuler p) / ((p:ℝ)-1) := by
  induction z with
  | zero => simp [sieveEuler,lowerReal,modulus,inertPrimes,IwaniecShift.Rosser.betaSieveLower]
  | succ p ih =>
    by_cases h : p.Prime ∧ min p (Halves.label p) = 3
    · rw [lower_real_step y h.1 h.2,euler_succ h]
      have H : inertPrimes (p+1) = insert p (inertPrimes p) := by
        simp [inertPrimes,range_add_one,filter_insert,h]
      rw [H,sum_insert (by simp [inertPrimes]),← ih]
      ring
    · simpa only [lowerReal,modulus_step_skip h,euler_skip h,
        show inertPrimes (p+1) = inertPrimes p by simp [inertPrimes,range_add_one,filter_insert,h]] using ih
theorem upper_defect (y : ℝ) (z : ℕ) :
    upperMain y z - sieveEuler z = ∑ p ∈ inertPrimes z,
      (if (p:ℝ)^2 < y then sieveEuler p - lowerReal (y/p) p else sieveEuler p) /
        ((p:ℝ)-1) := by
  induction z with
  | zero => simp [sieveEuler,upperMain,modulus,inertPrimes,IwaniecShift.Rosser.betaSieveUpper]
  | succ p ih =>
    by_cases h : p.Prime ∧ min p (Halves.label p) = 3
    · rw [upper_buchstab_step h.1 h.2,euler_succ h]
      have H : inertPrimes (p+1) = insert p (inertPrimes p) := by
        simp [inertPrimes,range_add_one,filter_insert,h]
      rw [H,sum_insert (by simp [inertPrimes]),← ih]
      split_ifs <;> ring
    · simpa only [upperMain,modulus_step_skip h,euler_skip h,
        show inertPrimes (p+1) = inertPrimes p by simp [inertPrimes,range_add_one,filter_insert,h]] using ih
noncomputable def terminalMass : ℕ → Bool → ℝ → ℕ → ℝ
  | 0, _, _, _ => 0
  | n+1, false, y, z => ∑ p ∈ inertPrimes z, terminalMass n true (y/p) p / ((p:ℝ)-1)
  | n+1, true, y, z => ∑ p ∈ inertPrimes z,
      (if (p:ℝ)^2 < y then terminalMass n false (y/p) p else sieveEuler p) / ((p:ℝ)-1)
theorem terminal_exact (n z : ℕ) (hz : z ≤ n) (y : ℝ) :
    terminalMass n false y z = sieveEuler z - lowerReal y z ∧
    terminalMass n true y z = upperMain y z - sieveEuler z := by
  induction n generalizing z y with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hz
    simp [terminalMass,sieveEuler,upperMain,lowerReal,modulus,inertPrimes,IwaniecShift.Rosser.betaSieveLower,IwaniecShift.Rosser.betaSieveUpper]
  | succ n ih =>
    rw [lower_defect,upper_defect,terminalMass,terminalMass]
    have H (p : ℕ) (hp : p ∈ inertPrimes z) := ih p
      (by have := mem_range.mp (mem_filter.mp hp).1; omega) (y/p)
    exact ⟨sum_congr rfl (fun p hp => by rw [(H p hp).2]),
      sum_congr rfl (fun p hp => by rw [(H p hp).1])⟩
theorem diagonal_iff_terminal (D : ℕ) (hD : 1 < D) (a : ℝ) :
    -a ≤ lowerMain D D ↔ terminalMass D false D D ≤ sieveEuler D + a := by
  rw [lower_eq_lowerReal hD le_rfl,(terminal_exact D D le_rfl D).1]
  constructor <;> intro h <;> linarith
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.EulerLimit
section
open Finset Filter Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
private theorem interval_cancel {m n : ℕ} (hmn : m ≤ n) :
    inverseSieveProduct m n * sieveEuler (n+1) = sieveEuler (m+1) := by
  induction n,hmn using Nat.le_induction with
  | base => simp [inverseSieveProduct,Finset.Ioc_self]
  | succ p hp ih =>
    let q := p+1
    have hm : m ≤ p := hp
    have he : inverseSieveProduct m (p+1) = (if q.Prime ∧ min q (Halves.label q) = 3 then
        1+1/((q:ℝ)-2) else 1) * inverseSieveProduct m p := by
      unfold inverseSieveProduct
      rw [← insert_Ioc_right_eq_Ioc_add_one hm]
      dsimp only [q]
      by_cases h : (p+1).Prime ∧ min (p+1) (Halves.label (p+1)) = 3 <;> simp [filter_insert,h]
    have he' : sieveEuler (q+1) = (if q.Prime ∧ min q (Halves.label q) = 3 then
        1-1/((q:ℝ)-1) else 1) * sieveEuler q := by
      by_cases h : q.Prime ∧ min q (Halves.label q) = 3 <;> simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]
    rw [he,he']
    by_cases h : q.Prime ∧ min q (Halves.label q) = 3
    · have h3 := h.2
      have hh : (3:ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
      have hc : (1+1/((q:ℝ)-2))*(1-1/((q:ℝ)-1))=1 := by
        field_simp [show (q:ℝ)-2 ≠ 0 by linarith,show (q:ℝ)-1 ≠ 0 by linarith]
        ring
      rw [ite_eq_left h,ite_eq_left h,mul_mul_mul_comm,hc,one_mul]
      exact ih
    · simpa only [ite_eq_right h,one_mul] using ih
theorem sieveEuler_pos (z : ℕ) : 0 < sieveEuler z := by
  apply prod_pos
  intro p hp
  have h3 := (mem_filter.mp hp).2.2
  have h : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
theorem sieveEuler_limit : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun z : ℕ => sieveEuler z * Real.sqrt (Real.log z)) atTop (nhds c) := by
  obtain ⟨C,hC,hI⟩ := mertens_inert_product
  let F (n : ℕ) := Real.log (sieveEuler (n+1)) + Real.log (Real.log n)/2
  have hest (m n : ℕ) (hm : 2 ≤ m) (h : m ≤ n) : |F m - F n| ≤ C/Real.log m := by
    have hh := hI m n hm h
    have hre := interval_cancel h
    have hr := (eq_div_iff (sieveEuler_pos (n+1)).ne').mpr hre
    rw [hr,Real.log_div (sieveEuler_pos _).ne' (sieveEuler_pos _).ne'] at hh
    convert hh using 2
    dsimp [F]
    ring
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hzero : Tendsto (fun n : ℕ => C/Real.log n) atTop (nhds 0) := tendsto_const_nhds.div_atTop ht
  have hf : CauchySeq F := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop (2:ℕ)).and (hzero.eventually_lt_const hε)).exists
    exact ⟨m,fun n hn => by rw [dist_comm,Real.dist_eq]; exact (hest m n hm hn).trans_lt he⟩
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hf
  have hlim : Tendsto (fun n : ℕ => sieveEuler (n+1)*Real.sqrt (Real.log n)) atTop (nhds (Real.exp b)) := by
    apply (Real.continuous_exp.continuousAt.tendsto.comp hb).congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    simp [F,Real.exp_add,Real.exp_half,Real.exp_log (sieveEuler_pos _),Real.exp_log hlog]
  let r (n : ℕ) : ℝ := if n.Prime ∧ min n (Halves.label n) = 3 then 1-1/((n:ℝ)-1) else 1
  have ht' : Tendsto (fun n : ℕ => (n:ℝ)-1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h22 : Tendsto (fun n : ℕ => 1/((n:ℝ)-1)) atTop (nhds 0) := tendsto_const_nhds.div_atTop ht'
  have h1 : Tendsto (fun n : ℕ => 1-1/((n:ℝ)-1)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x:= (1:ℝ))).sub h22
  have hr : Tendsto r atTop (nhds 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
      dsimp [r]; split_ifs <;> first | rfl | linarith [show 0 ≤ 1/((n:ℝ)-1) by exact div_nonneg zero_le_one (by linarith)]
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
      dsimp [r]; split_ifs <;> first | rfl | linarith [show 0 ≤ 1/((n:ℝ)-1) by exact div_nonneg zero_le_one (by linarith)]
  refine ⟨Real.exp b,Real.exp_pos _,?_⟩
  have hs := hlim.div hr (by norm_num)
  rw [div_one] at hs
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have eq : sieveEuler (n+1) = r n * sieveEuler n := by
    by_cases h : n.Prime ∧ min n (Halves.label n) = 3 <;> simp [r,sieveEuler,inertPrimes,range_add_one,filter_insert,h]
  have hnz : r n ≠ 0 := by
    dsimp [r]; split_ifs
    · exact (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))).ne'
    · norm_num
  change (sieveEuler (n+1)*Real.sqrt (Real.log n)) / r n = _
  rw [eq]; field_simp
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.FirstTerminal
section
open Finset Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
theorem terminal_nonneg (n : ℕ) (b : Bool) (y : ℝ) (z : ℕ) : 0 ≤ terminalMass n b y z := by
  induction n generalizing b y z with
  | zero => cases b <;> rfl
  | succ n ih =>
    have hd {p : ℕ} (hp : p ∈ inertPrimes z) : 0 ≤ (p:ℝ)-1 := by
      exact sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp hp).2.1.one_le)
    cases b with
    | false => exact sum_nonneg fun p hp => div_nonneg (ih true _ _) (hd hp)
    | true =>
      apply sum_nonneg
      intro p hp
      apply div_nonneg _ (hd hp)
      split_ifs
      · apply ih
      · exact (sieveEuler_pos _).le
theorem first_upper_terminal (y : ℝ) (z : ℕ) :
    terminalMass 1 true y z = sieveEuler (min z ⌈Real.sqrt y⌉₊) - sieveEuler z := by
  let w := ⌈Real.sqrt y⌉₊
  have test (p : ℕ) : (p:ℝ)^2 < y ↔ p < w := by
    rw [show p < w ↔ (p:ℝ) < Real.sqrt y from Nat.lt_ceil]
    exact (Real.lt_sqrt (by positivity)).symm
  induction z with
  | zero => simp [terminalMass,inertPrimes]
  | succ p ih =>
    by_cases h : p.Prime ∧ min p (Halves.label p) = 3
    · have hs : inertPrimes (p+1) = insert p (inertPrimes p) := by
        simp [inertPrimes,range_add_one,filter_insert,h]
      have hE : sieveEuler (p+1) = (1-1/((p:ℝ)-1))*sieveEuler p := by
        simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]
      rw [terminalMass,hs,sum_insert (by simp [inertPrimes])]
      change _ + terminalMass 1 true y p = _
      rw [ih,hE]
      by_cases hp : p < w
      · have h1 : p+1 ≤ w := hp
        rw [ite_eq_left ((test p).mpr hp),min_eq_left h1,min_eq_left hp.le]
        simp [terminalMass,hE]
      · have h1 := le_of_not_gt hp
        rw [ite_eq_right (fun H => hp ((test p).mp H)),min_eq_right h1,
          min_eq_right (h1.trans (Nat.le_succ p))]
        ring
    · have hs : inertPrimes (p+1) = inertPrimes p := by
        simp [inertPrimes,range_add_one,filter_insert,h]
      have hE : sieveEuler (p+1) = sieveEuler p := by simp [sieveEuler,hs]
      have H : sieveEuler (min (p+1) w) = sieveEuler (min p w) := by
        by_cases hp : p < w
        · rw [min_eq_left (show p+1 ≤ w from hp),min_eq_left hp.le,hE]
        · rw [min_eq_right (le_of_not_gt hp),min_eq_right ((le_of_not_gt hp).trans (Nat.le_succ p))]
      change terminalMass 1 true y (p+1) = sieveEuler (min (p+1) w) - _
      simpa only [terminalMass,hs,H,hE] using ih
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.SmallCutoff
section
open Finset Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
private theorem inert_card_drop {p z : ℕ} (hp : p ∈ inertPrimes z) :
    (inertPrimes p).card < (inertPrimes z).card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro q hq
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hq).1).trans
      (mem_range.mp (mem_filter.mp hp).1)), (mem_filter.mp hq).2⟩
  · intro eq
    have h : p ∈ inertPrimes p := eq ▸ hp
    exact (Nat.lt_irrefl p) (mem_range.mp (mem_filter.mp h).1)
theorem terminal_stable {n : ℕ} (z : ℕ) (hn : (inertPrimes z).card ≤ n)
    (y : ℝ) (b : Bool) : terminalMass (n+1) b y z = terminalMass n b y z := by
  induction n generalizing z y b with
  | zero =>
    have h : inertPrimes z = ∅ := card_eq_zero.mp (by omega)
    cases b <;> simp [terminalMass,h]
  | succ n ih =>
    have H {p : ℕ} (hp : p ∈ inertPrimes z) (c : Bool) :=
      ih p (by have := inert_card_drop hp; omega) (y/p) c
    cases b with
    | false => exact sum_congr rfl fun p hp => by simp only [H hp true]
    | true => exact sum_congr rfl fun p hp => by simp only [H hp false]
theorem terminal_support (n : ℕ) (z : ℕ) (b : Bool) {y : ℝ}
    (hy : (z:ℝ)^(n+1) < y) : terminalMass n b y z = 0 := by
  induction n generalizing z y b with
  | zero => cases b <;> rfl
  | succ n ih =>
    have H {p : ℕ} (hp : p ∈ inertPrimes z) :
        (p:ℝ)^2 < y ∧ (p:ℝ)^(n+1) < y/p := by
      have hprime := (mem_filter.mp hp).2.1
      have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hprime.one_le
      have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
      have hpz : (p:ℝ) ≤ z := by exact_mod_cast (mem_range.mp (mem_filter.mp hp).1).le
      have hpow := (pow_le_pow_left₀ hp0.le hpz (n+1+1)).trans_lt hy
      exact ⟨(pow_le_pow_right₀ hp1 (by omega : 2 ≤ n+1+1)).trans_lt hpow,
        (lt_div_iff₀ hp0).mpr (by simpa only [pow_succ _ (n+1)] using hpow)⟩
    cases b with
    | false =>
      apply sum_eq_zero
      intro p hp
      rw [ih p true (H hp).2,zero_div]
    | true =>
      apply sum_eq_zero
      intro p hp
      rw [ite_eq_left (H hp).1,ih p false (H hp).2,zero_div]
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.TreeContraction
section
open Filter Finset Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
noncomputable def treeWeight (b : Bool) (y : ℝ) (z : ℕ) :=
  let L := 1+log y
  let r := log z/L
  (if b then min (1/2) r else r)/sqrt L
noncomputable def nextPrimes (b : Bool) (y : ℝ) (z : ℕ) : Finset ℕ :=
  (inertPrimes z).filter fun p => b = false ∨ (p:ℝ)^2 < y
theorem child_valid {b : Bool} {y : ℝ} {z p : ℕ}
    (valid : b = false → (z:ℝ) ≤ y) (hp : p ∈ nextPrimes b y z) :
    2 ≤ p ∧ 1 ≤ y/p ∧ ((!b) = false → (p:ℝ) ≤ y/p) := by
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  have h2 := (mem_filter.mp hp).2.1.two_le
  have h2' : (2:ℝ) ≤ p := by exact_mod_cast h2
  have hpos : 0 < (p:ℝ) := by linarith
  have hpz : (p:ℝ) ≤ z := by exact_mod_cast (mem_range.mp (mem_filter.mp hp).1).le
  have hpy : (p:ℝ) ≤ y := by
    rcases hb with h | h
    · exact hpz.trans (valid h)
    · nlinarith
  refine ⟨h2,(one_le_div hpos).mpr hpy,?_⟩
  cases b with
  | false => simp
  | true =>
    simp only [Bool.not_true,reduceCtorEq,false_or,true_implies] at hb ⊢
    apply (le_div_iff₀ hpos).mpr
    nlinarith
theorem treeWeight_nonneg {b : Bool} {y : ℝ} {z : ℕ} (hy : 1 ≤ y) (hz : 1 ≤ z) :
    0 ≤ treeWeight b y z := by
  have hl := Real.log_nonneg hy
  have hz' := Real.log_nonneg (show (1:ℝ) ≤ z by exact_mod_cast hz)
  unfold treeWeight
  split_ifs <;> positivity
private theorem weight_kernel (b : Bool) {y : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hy : (p:ℝ) ≤ y) :
    treeWeight b (y/p) p =
      profile b (SieveIntegrals.sieveCoordinate (1+log y) p) / sqrt ((1+log y)-log p) := by
  have h1 : 1 < (p:ℝ) := by exact_mod_cast (show 1<p by omega)
  have h0 := zero_lt_one.trans h1
  have hl := log_pos h1
  have hy0 := h0.trans_le hy
  have hly := log_le_log h0 hy
  let L := 1+log y
  have hd : 0 < L-log p := by dsimp [L]; linarith
  have hcoord : (SieveIntegrals.sieveCoordinate L p)^2 = (L-log p)/log p := by
    unfold SieveIntegrals.sieveCoordinate
    rw [←div_sub_one hl.ne',Real.sq_sqrt (by rw [div_sub_one hl.ne']; positivity)]
  unfold treeWeight
  rw [Real.log_div hy0.ne' h0.ne',show 1+(log y-log p) = L-log p by dsimp [L]; ring]
  change (if b then min (1/2) (log p/(L-log p)) else _) / _ = profile b (SieveIntegrals.sieveCoordinate L p) / _
  congr 1
  cases b with
  | false => simp [profile,hcoord]
  | true =>
    simp only [ite_true,profile,hcoord]
    by_cases h : 2 ≤ (L-log p)/log p
    · rw [max_eq_right h,min_eq_right]
      · simp
      · apply (div_le_div_iff₀ hd (by norm_num : (0:ℝ)<2)).mpr
        linarith only [(le_div_iff₀ hl).mp h]
    · rw [max_eq_left (le_of_not_ge h),min_eq_left]
      apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<2) hd).mpr
      linarith only [(div_le_iff₀ hl).mp (le_of_not_ge h)]
theorem tree_contraction : ∃ m : ℕ, 2 ≤ m ∧ ∀ (b : Bool) (y : ℝ) (z : ℕ),
    1 ≤ y → 2 ≤ z → (b = false → (z:ℝ) ≤ y) →
    ∑ p ∈ (nextPrimes b y z).filter (m < ·), treeWeight (!b) (y/p) p / ((p:ℝ)-1) ≤
      (39/40:ℝ)*treeWeight b y z := by
  obtain ⟨M,H⟩ := global_contraction
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨m,hm,hM⟩ := ((eventually_ge_atTop (2:ℕ)).and (ht.eventually_ge_atTop M)).exists
  refine ⟨m,hm,?_⟩
  intro b y z hy hz valid
  let S := (nextPrimes b y z).filter (m < ·)
  change ∑ p ∈ S, _ ≤ _
  by_cases hem : S.Nonempty
  · let n := S.max' hem
    have hn : n ∈ S := S.max'_mem hem
    obtain ⟨hn',hmn⟩ := mem_filter.mp hn
    obtain ⟨hnp,hncase⟩ := mem_filter.mp hn'
    obtain ⟨hn2,hny,_⟩ := child_valid valid hn'
    have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
    have hn0 := zero_lt_one.trans hn1
    have hny' : (n:ℝ) ≤ y := (one_le_div hn0).mp hny
    have hnz : (n:ℝ) ≤ z := by exact_mod_cast (mem_range.mp (mem_filter.mp hnp).1).le
    let L := 1+log y
    have hlpos : 0 < L := by have := log_nonneg hy; dsimp [L]; linarith
    have hns := log_pos hn1
    have hnsz := log_le_log hn0 hnz
    have hgap : log n + 1 ≤ L := by have := log_le_log hn0 hny'; dsimp [L]; linarith
    have hupper (h : (!b) = false) : 2*log n ≤ L := by
      cases b with
      | false => simp at h
      | true =>
        have hh : (n:ℝ)^2 < y := hncase.resolve_left (by decide)
        have ha := log_le_log (by positivity : 0<(n:ℝ)^2) hh.le
        rw [Real.log_pow] at ha
        norm_num1 at ha
        dsimp [L]; linarith
    let W (p : ℕ) := profile (!b) (SieveIntegrals.sieveCoordinate L p)/sqrt (L-log p)
    have hpW (p : ℕ) : 0 ≤ primeDensity p*W p := by
      unfold primeDensity W profile
      split_ifs <;> simp_all only [zero_mul] <;>
        first | positivity | (have h := (show p.Prime ∧ min p (Halves.label p) = 3 by assumption).1.one_lt
                              have : (1:ℝ) < p := by exact_mod_cast h
                              positivity)
    have heq (p : ℕ) (h : p ∈ S) : treeWeight (!b) (y/p) p/((p:ℝ)-1) = primeDensity p*W p := by
      obtain ⟨h,_⟩ := mem_filter.mp h
      obtain ⟨h2,hy',_⟩ := child_valid valid h
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0<p by omega)
      have hpp := (mem_filter.mp (mem_filter.mp h).1).2
      rw [weight_kernel (!b) h2 ((one_le_div hp0).mp hy')]
      simp [primeDensity,hpp,W,L,div_eq_mul_inv,mul_comm]
    have hsum := H (!b) m n L hm hmn.le hM hgap hupper
    have hcoord : 1+(SieveIntegrals.sieveCoordinate L n)^2 = L/log n := by
      unfold SieveIntegrals.sieveCoordinate
      rw [Real.sq_sqrt (sub_nonneg.mpr ((one_le_div hns).mpr (by linarith)))]; ring
    have hfac : log n/L ≤ (if b then min (1/2) (log z/L) else log z/L) := by
      have hzratio := div_le_div_of_nonneg_right hnsz hlpos.le
      cases b with
      | false => exact hzratio
      | true => exact le_min ((div_le_iff₀ hlpos).mpr (by linarith only [hupper rfl])) hzratio
    calc
      _ = ∑ p ∈ S, primeDensity p*W p := sum_congr rfl heq
      _ ≤ ∑ p ∈ Ioc m n, primeDensity p*W p := sum_le_sum_of_subset_of_nonneg
        (fun p hp => mem_Ioc.mpr ⟨(mem_filter.mp hp).2,S.le_max' _ hp⟩) (fun p _ _ => hpW p)
      _ ≤ _ := hsum
      _ = (39/40)*(log n/L)/sqrt L := by rw [hcoord]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
      _ ≤ _ := by
        unfold treeWeight
        change _ ≤ (39/40)*((if b then min (1/2) (log z/L) else log z/L)/sqrt L)
        exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by norm_num : (0:ℝ)≤39/40)) (sqrt_nonneg L))).trans_eq (mul_div_assoc ..)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hem,sum_empty]
    exact mul_nonneg (by norm_num) (treeWeight_nonneg hy (by omega))
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.TerminalRows
section
open Finset Filter Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
noncomputable def terminalRow (d : ℕ) (b : Bool) (y : ℝ) (z : ℕ) :=
  terminalMass (d+1) b y z - terminalMass d b y z
theorem terminalRow_succ (d : ℕ) (b : Bool) (y : ℝ) (z : ℕ) :
    terminalRow (d+1) b y z =
      ∑ p ∈ nextPrimes b y z, terminalRow d (!b) (y/p) p / ((p:ℝ)-1) := by
  cases b with
  | false =>
    simp only [terminalRow,terminalMass,nextPrimes,true_or,filter_true,
      Bool.not_false,←sum_sub_distrib,sub_div]
  | true =>
    simp only [terminalRow,terminalMass,nextPrimes,Bool.not_true,reduceCtorEq,false_or,sum_filter,
      ←sum_sub_distrib,sub_div]
    apply sum_congr rfl
    intro p hp
    split_ifs <;> ring
theorem terminalRow_nonneg (d : ℕ) (b : Bool) (y : ℝ) (z : ℕ) :
    0 ≤ terminalRow d b y z := by
  induction d generalizing b y z with
  | zero => simpa [terminalRow,terminalMass] using terminal_nonneg 1 b y z
  | succ d ih =>
    rw [terminalRow_succ]
    apply sum_nonneg
    intro p hp
    have h := (mem_filter.mp (mem_filter.mp hp).1).2.1.one_le
    exact div_nonneg (ih ..) (sub_nonneg.mpr (by exact_mod_cast h))
theorem euler_le_one (z : ℕ) : sieveEuler z ≤ 1 := by
  apply prod_le_one₀
  · intro p hp
    have h3 := (mem_filter.mp hp).2.2
    have h : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  · intro p hp
    have h1 := (mem_filter.mp hp).2.1.one_lt
    have hh : (1:ℝ) < p := by exact_mod_cast h1
    exact sub_le_self _ (by positivity)
theorem firstRow_weight : ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : Bool) (y : ℝ) (z : ℕ),
    1 ≤ y → 2 ≤ z → terminalRow 0 b y z ≤ A * treeWeight b y z := by
  obtain ⟨c,hc,hlim⟩ := sieveEuler_limit
  obtain ⟨C,hC⟩ := hlim.bddAbove_range
  refine ⟨8*(|C|+1), by positivity,?_⟩
  intro b y z hy hz
  have hw0 := treeWeight_nonneg (b:=b) hy (show 1 ≤ z by omega)
  cases b with
  | false =>
    simpa [terminalRow,terminalMass] using
      (mul_nonneg (show (0:ℝ) ≤ 8*(|C|+1) by positivity) hw0)
  | true =>
    let w := ⌈sqrt y⌉₊
    have he : terminalRow 0 true y z = sieveEuler (min z w)-sieveEuler z := by
      change terminalMass 1 true y z - 0 = _
      simpa only [sub_zero] using first_upper_terminal y z
    by_cases h : z ≤ w
    · rw [he,min_eq_left h,sub_self]
      exact mul_nonneg (by positivity) hw0
    rw [he,min_eq_right (le_of_not_ge h)]
    let L := 1+log y
    have hy0 : 0 < y := by linarith
    have hL : 0 < L := by dsimp [L]; linarith [log_nonneg hy]
    have hs := sqrt_pos.mpr hL
    have hw : sqrt y ≤ (w:ℝ) := Nat.le_ceil _
    have hwpos := (sqrt_pos.mpr hy0).trans_le hw
    have hlogw := log_le_log (sqrt_pos.mpr hy0) hw
    rw [Real.log_sqrt hy0.le] at hlogw
    have hwz := log_le_log hwpos (show (w:ℝ) ≤ z by exact_mod_cast le_of_not_ge h)
    have hzlog : 1/2 ≤ log z := by
      have := log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤z by exact_mod_cast hz)
      linarith [Real.log_two_gt_d9]
    have hquarter : 1/4 ≤ min (1/2) (log z/L) := by
      refine le_min (by norm_num) ((le_div_iff₀ hL).mpr ?_)
      dsimp [L]; linarith
    have hE : sieveEuler w * sqrt L ≤ 2*(|C|+1) := by
      by_cases hLy : L ≤ 2
      · have hroot : sqrt L ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
        have := mul_le_mul (euler_le_one w) hroot hs.le zero_le_one
        linarith [abs_nonneg C]
      · have hr : sqrt L ≤ 2*sqrt (log w) := by
          have hh : L ≤ 4*log w := by dsimp [L] at *; linarith
          have hh' := sqrt_le_sqrt hh
          rwa [sqrt_mul (by norm_num : (0:ℝ)≤4),show sqrt (4:ℝ)=2 by norm_num] at hh'
        have hh := mul_le_mul_of_nonneg_left hr (sieveEuler_pos w).le
        have hh' := hC (Set.mem_range_self w)
        change sieveEuler w * sqrt (log w) ≤ C at hh'
        linarith [le_abs_self C]
    change _ ≤ 8*(|C|+1)*(min (1/2) (log z/L)/sqrt L)
    rw [←mul_div_assoc,le_div_iff₀ hs]
    nlinarith only [hE,mul_nonneg (sieveEuler_pos z).le hs.le,
      mul_le_mul_of_nonneg_left hquarter (show 0 ≤ 8*(|C|+1) by positivity)]
end IwaniecShift.Mixed
end

-- PrimeMass.Semi.RowBounds
section
open Finset Real
namespace IwaniecShift.Mixed
variable {conductor : ℕ} [halves : Halves conductor]
private theorem small_weight (m : ℕ) (hm : 2 ≤ m) (b : Bool) (y : ℝ) (z p : ℕ)
    (hy : 1 ≤ y) (hz : 2 ≤ z) (valid : b = false → (z:ℝ) ≤ y)
    (hp : p ∈ nextPrimes b y z) (hpm : p ≤ m) :
    treeWeight (!b) (y/p) p / ((p:ℝ)-1) ≤
      (2*log m*(1+log m)^2) * treeWeight b y z := by
  obtain ⟨hp2,hy',_⟩ := child_valid valid hp
  have hp2' : (2:ℝ) ≤ p := by exact_mod_cast hp2
  have hp0 : (0:ℝ)<p := by linarith
  have hy0 : 0<y := by linarith
  let L := 1+log y
  let l := 1+log (y/p)
  let K := 1+log m
  have hL : 1 ≤ L := by dsimp [L]; linarith [log_nonneg hy]
  have hl : 1 ≤ l := by dsimp [l]; linarith [log_nonneg hy']
  have hlog := log_le_log hp0 (show (p:ℝ)≤ m by exact_mod_cast hpm)
  have hm0 := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast (show 1≤ m by omega))
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hsL := sqrt_pos.mpr (by linarith : 0<L)
  have hsl := sqrt_pos.mpr (by linarith : 0<l)
  have hcomp : L ≤ K*l := by
    have he : L = l+log p := by dsimp [L,l]; rw [log_div hy0.ne' hp0.ne']; ring
    dsimp [K]; nlinarith only [he,hlog,mul_le_mul_of_nonneg_left hl hm0]
  have hcomp' : sqrt L ≤ K*sqrt l := by
    have hs := sqrt_le_sqrt (hcomp.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (show 0≤K*l by positivity)] : K*l ≤ K^2*l))
    rwa [sqrt_mul (sq_nonneg _),sqrt_sq (by linarith : 0 ≤ K)] at hs
  have hparent : (1/2/L)/sqrt L ≤ treeWeight b y z := by
    have hzlog : 1/2 ≤ log z := by
      have := log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤z by exact_mod_cast hz)
      linarith [Real.log_two_gt_d9]
    have hlog' := div_le_div_of_nonneg_right hzlog (by linarith : 0≤L)
    apply div_le_div_of_nonneg_right _ hsL.le
    cases b with
    | false => exact hlog'
    | true => exact le_min ((div_le_iff₀ (by linarith : 0<L)).mpr (by linarith)) hlog'
  have hc : treeWeight (!b) (y/p) p ≤ (log m/l)/sqrt l := by
    apply div_le_div_of_nonneg_right _ hsl.le
    have h := div_le_div_of_nonneg_right hlog (by linarith : 0≤l)
    cases b with
    | false => exact (min_le_right ..).trans h
    | true => exact h
  have hratio : (log m/l)/sqrt l ≤ (2*log m*K^2)*((1/2/L)/sqrt L) := by
    rw [div_div,div_div,←mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity : 0<l*sqrt l) (by positivity : 0<L*sqrt L)).mpr
    have h := mul_le_mul hcomp hcomp' hsL.le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left h hm0]
  have h0 := treeWeight_nonneg (b:=!b) hy' (show 1≤p by omega)
  calc
    _ ≤ treeWeight (!b) (y/p) p := div_le_self h0 (by linarith)
    _ ≤ _ := hc.trans (hratio.trans (mul_le_mul_of_nonneg_left hparent (by positivity)))
private theorem all_prime_weight (m : ℕ) (hm : 2 ≤ m)
    (high : ∀ (b : Bool) (y : ℝ) (z : ℕ), 1 ≤ y → 2 ≤ z → (b = false → (z:ℝ) ≤ y) →
      ∑ p ∈ (nextPrimes b y z).filter (m < ·), treeWeight (!b) (y/p) p / ((p:ℝ)-1) ≤
        (39/40:ℝ)*treeWeight b y z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (b : Bool) (y : ℝ) (z : ℕ), 1 ≤ y → 2 ≤ z →
      (b = false → (z:ℝ) ≤ y) →
      ∑ p ∈ nextPrimes b y z, treeWeight (!b) (y/p) p / ((p:ℝ)-1) ≤ B*treeWeight b y z := by
  let K := 2*log m*(1+log m)^2
  have hm0 := log_nonneg (show (1:ℝ)≤ m by exact_mod_cast (show 1≤ m by omega))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨39/40+(m+1)*K,by positivity,?_⟩
  intro b y z hy hz valid
  let S := nextPrimes b y z
  let f (p : ℕ) := treeWeight (!b) (y/p) p/((p:ℝ)-1)
  have H := high b y z hy hz valid
  have hp := treeWeight_nonneg (b:=b) hy (show 1≤z by omega)
  let T := S.filter fun p => ¬ m < p
  have hcard : T.card ≤ m+1 := (card_le_card (t:=range (m+1)) (fun p h =>
    mem_range.mpr (by have := (mem_filter.mp h).2; omega))).trans_eq (card_range _)
  have hlow : (∑ p ∈ T, f p) ≤ (m+1)*K*treeWeight b y z := by
    calc
      _ ≤ ∑ _p ∈ T, K*treeWeight b y z := sum_le_sum (fun p h => small_weight m hm b y z p
        hy hz valid (mem_filter.mp h).1 (le_of_not_gt (mem_filter.mp h).2))
      _ = (T.card:ℝ)*(K*treeWeight b y z) := by simp
      _ ≤ _ := by
        rw [mul_assoc ((m:ℝ)+1) K]
        exact mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ (m:ℝ)+1 by exact_mod_cast hcard) (mul_nonneg hK hp)
  change ∑ p ∈ S, f p ≤ _
  rw [←sum_filter_add_sum_filter_not S (fun p => m<p) f]
  rw [add_mul]
  exact add_le_add H hlow
private theorem row_bounds : (∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (y : ℝ) (z : ℕ),
    1 ≤ y → 2 ≤ z → (b = false → (z:ℝ) ≤ y) →
    terminalRow d b y z ≤ C*treeWeight b y z) ∧ (∃ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℕ,
    ∀ (b : Bool) (y : ℝ) (z : ℕ), 1 ≤ y → 2 ≤ z → (b = false → (z:ℝ) ≤ y) →
    terminalRow (m+d) b y z ≤ (A*(39/40:ℝ)^d)*treeWeight b y z) := by
  obtain ⟨m,hm,H⟩ := tree_contraction
  obtain ⟨B,hB,hfull⟩ := all_prime_weight m hm H
  obtain ⟨A,hA,hfirst⟩ := firstRow_weight
  let P (d : ℕ) (C : ℝ) := ∀ (b : Bool) (y : ℝ) (z : ℕ), 1 ≤ y → 2 ≤ z →
    (b = false → (z:ℝ) ≤ y) → terminalRow d b y z ≤ C*treeWeight b y z
  have point {d : ℕ} {C : ℝ} (ih : P d C) (b : Bool) (y : ℝ) (z : ℕ)
      (valid : b = false → (z:ℝ) ≤ y) {p : ℕ} (hp : p ∈ nextPrimes b y z) :
      terminalRow d (!b) (y/p) p / ((p:ℝ)-1) ≤ C*(treeWeight (!b) (y/p) p / ((p:ℝ)-1)) := by
    obtain ⟨h2,h1,hv⟩ := child_valid valid hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast h2
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (ih _ _ _ h1 h2 hv) (by linarith)
  have finite (d : ℕ) : P d (A*B^d) := by
    induction d with
    | zero => intro b y z hy hz _; simpa using hfirst b y z hy hz
    | succ d ih =>
      intro b y z hy hz valid
      rw [terminalRow_succ]
      apply (sum_le_sum (fun p hp => point ih b y z valid hp)).trans
      rw [←mul_sum,pow_succ]
      exact (mul_le_mul_of_nonneg_left (hfull b y z hy hz valid) (by positivity)).trans_eq (by ring)
  refine ⟨fun d => ⟨A*B^d,by positivity,finite d⟩,m,A*B^m,by positivity,?_⟩
  intro d
  induction d with
  | zero => simpa only [Nat.add_zero,pow_zero,mul_one] using finite m
  | succ d ih =>
    intro b y z hy hz valid
    rw [Nat.add_succ,terminalRow_succ]
    let S := nextPrimes b y z
    let f (p : ℕ) := terminalRow (m+d) (!b) (y/p) p / ((p:ℝ)-1)
    have hsmall (p : ℕ) (hp : p ∈ S) (hpm : ¬m<p) : f p = 0 := by
      have hcard : (inertPrimes p).card ≤ p := (card_filter_le ..).trans_eq (card_range p)
      have h := terminal_stable p (n:=m+d) (by omega) (y/p) (!b)
      simp [f,terminalRow,h]
    change ∑ p ∈ S, f p ≤ _
    rw [←sum_filter_of_ne (p:=fun p => m<p) (by intro p hp h; exact of_not_not (fun hn => h (hsmall p hp hn)))]
    apply (sum_le_sum (fun p hp => point (d:=m+d) (C:=A*B^m*(39/40)^d) ih b y z valid (mem_filter.mp hp).1)).trans
    rw [←mul_sum,pow_succ]
    exact (mul_le_mul_of_nonneg_left (H b y z hy hz valid) (by positivity)).trans_eq (by ring)
theorem finite_rows_bound : ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (y : ℝ) (z : ℕ),
    1 ≤ y → 2 ≤ z → (b = false → (z:ℝ) ≤ y) →
    terminalRow d b y z ≤ C*treeWeight b y z := row_bounds.1
theorem geometric_rows : ∃ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℕ,
    ∀ (b : Bool) (y : ℝ) (z : ℕ), 1 ≤ y → 2 ≤ z → (b = false → (z:ℝ) ≤ y) →
    terminalRow (m+d) b y z ≤ (A*(39/40:ℝ)^d)*treeWeight b y z := row_bounds.2
end IwaniecShift.Mixed
end

end Ogp01PrimeMassProof
