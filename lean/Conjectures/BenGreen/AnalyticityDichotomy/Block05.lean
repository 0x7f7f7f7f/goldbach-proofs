import Conjectures.BenGreen.AnalyticityDichotomy.Block04

-- SPDX-License-Identifier: Apache-2.0
/- Ported to v4.36, reorganized, adjusted proofs and connected to
the requested formulation. Based on Ali Uyar, Sidon-analyticity dichotomy.
https://github.com/aliuyar1234/sidon-analyticity-dichotomy-lean4
705242c2093cb2e0c62b53cd6669be971d4fde33
Includes the Sidon library by Mark Lewko, Apache-2.0, with adaptations by Ali Uyar.
https://github.com/mrklwk/sidon-decomposition
da9acc7e8752b9d75def28d6ed71bece592f771b
The adapted bundle is licensed under Apache-2.0. Uyar's notice follows.

MIT License

Copyright (c) 2026 Ali Uyar

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ’Software’), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ’AS IS’, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- Dichotomy.Rows
section
noncomputable section
open Finset MeasureTheory Real Filter Topology
open scoped Classical
namespace Green411

structure Rows (E : Set ℤ) (m : ℕ) where
  centers : Finset ℤ
  ne : centers.Nonempty
  diss : AddDissociated (centers : Set ℤ)
  row : ℤ → Finset ℤ
  size : ∀ i ∈ centers, (row i).card = m
  sub : ∀ i ∈ centers, ∀ b ∈ row i, i+b ∈ E
  ν : Law
  height : ℝ
  bounded : ∀ x, ν.f x ≤ exp height
  smooth : ∀ i ∈ centers, ∀ b ∈ row i, 1/2 ≤ (ν.cf b).re

variable {E : Set ℤ} {m : ℕ}

lemma Rows.card_pos (D : Rows E m) : (0:ℝ) < D.centers.card := by
  exact_mod_cast D.ne.card_pos

lemma Rows.height_low (D : Rows E m) (hm : 2 ≤ m) : 1/4 ≤ D.height := by
  obtain ⟨i,hi⟩ := D.ne
  obtain ⟨b,hb,hb0⟩ := exists_mem_ne (s := D.row i) (by rwa [D.size i hi]) 0
  have hh := D.smooth i hi b hb
  rw [Law.cf_re] at hh
  have he (x : T) : D.ν.f x + D.ν.f x * cosi b x ≤ exp D.height * (1 + cosi b x) := by
    rw [← mul_one_add]
    exact mul_le_mul_of_nonneg_right (D.bounded x) (by linarith [neg_le_cosi b x])
  have ht := integral_mono (μ := H)
    (int_cont (show Continuous (fun x => D.ν.f x + D.ν.f x * cosi b x) by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop))
    (int_cont (show Continuous (fun x => exp D.height * (1 + cosi b x)) by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop)) he
  rw [integral_add (int_cont D.ν.cont) (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop)),D.ν.mass,integral_const_mul,
    integral_add (integrable_const _) (int_cont (cont_cosi _)),int_cosi hb0] at ht
  simp only [add_zero,integral_const,probReal_univ,one_smul,mul_one] at ht
  by_contra! h
  have hu := (exp_le_exp.mpr h.le).trans (exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num))
  unfold moment at hh
  linarith only [ht,hh,hu]

def ratio (m : ℕ) := 10^48 * ((m:ℝ)+1)^5 * exp (-γ₀*m)

lemma ratio_tendsto : Tendsto ratio atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 5 (exp_pos (-γ₀)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos γ₀_pos))
  have ht := (h.comp (tendsto_add_atTop_nat 1)).const_mul ((10:ℝ)^48 * exp γ₀)
  have he (m : ℕ) : (10:ℝ)^48 * exp γ₀ * (((m+1:ℕ):ℝ)^5 * exp (-γ₀)^(m+1)) = ratio m := by
    rw [pow_succ (exp (-γ₀)),← exp_nat_mul,mul_comm (m:ℝ),Nat.cast_add,Nat.cast_one]
    unfold ratio
    rw [exp_neg]
    field_simp
  simpa only [Function.comp_apply,he,mul_zero] using ht

lemma row_cost {r j : ℕ} {d : ℝ}
    (ht : (r:ℝ) ≤ 640*d*cost m) (hj : d ≤ 4*(40*((m:ℝ)+1))*slope (2*radius m)*j) :
    16*r*window m ≤ ratio m * j := by
  have hw : 0 ≤ window m := by linarith only [window_big m]
  have hc := cost_pos m
  calc
    _ ≤ 16 * (640 * (4*(40*((m:ℝ)+1))*(30*window m)*j) * cost m) * window m := by
      have hh := hj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (slope_upper m) (by positivity)) (by positivity))
      gcongr
      exact ht.trans (by gcongr)
    _ = 49152000 * 10^40 * ((m:ℝ)+1)^5 * exp (-γ₀*m) * j := by
      unfold cost window
      ring
    _ ≤ _ := by unfold ratio; gcongr; norm_num

lemma make_rows {P V B : Finset ℤ} (hP : Dense E (radius m) P) (hV : V ⊆ P)
    (hsize : P.card ≤ 40 * (m+1) * V.card)
    (C : ℤ → Finset ℤ) (hC : ∀ b, C b ⊆ P)
    (hb : ∀ n ∈ V, ∃ b ∈ B, n ∈ C b ∧ m ≤ (C b).card)
    (ν : Law) {r : ℕ} (ht : (r:ℝ) ≤ 640 * dim P * cost m)
    (hv : ∀ x, ν.f x ≤ exp (16*r*window m))
    (hs : ∀ b, ∀ i ∈ C b, ∀ j ∈ C b, 1/2 ≤ (ν.cf (j-i)).re) :
    ∃ D : Rows E m, D.height ≤ ratio m * D.centers.card := by
  have hpc : (P.card:ℝ) ≤ 40*((m:ℝ)+1) * V.card := by exact_mod_cast hsize
  obtain ⟨J,hJ,hdis,hj⟩ := hP.extract (radius_large m) hV
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1:ℝ) ≤ 40*((m:ℝ)+1)) hpc
  have hne : J.Nonempty := by
    by_contra! h
    simp [h] at hj
    linarith only [hj,dim_lb hP.ne hP.nz]
  have he (i : ℤ) : ∃ S : Finset ℤ, i ∈ J → S.card = m ∧
      (∀ j ∈ S, i+j ∈ E) ∧ (∀ j ∈ S, 1/2 ≤ (ν.cf j).re) := by
    by_cases hi : i ∈ J
    · obtain ⟨b,_,hbi,hl⟩ := hb i (hJ hi)
      obtain ⟨Z,hZ,hz⟩ := exists_subset_card_eq hl
      refine ⟨Z.image (· - i),fun _ => ⟨?_,?_,?_⟩⟩
      · rw [card_image_of_injective _ (f := fun j => j-i) (by intro j k h; exact sub_left_inj.mp h),hz]
      · intro j hj
        obtain ⟨z,hz',rfl⟩ := mem_image.mp hj
        rw [add_sub_cancel]
        exact hP.sub (hC b (hZ hz'))
      · intro j hj
        obtain ⟨z,hz',rfl⟩ := mem_image.mp hj
        exact hs b i hbi z (hZ hz')
    · exact ⟨∅,fun h => (hi h).elim⟩
  choose row hrow using he
  exact ⟨⟨J,hne,hdis,row,fun i hi => (hrow i hi).1,fun i hi => (hrow i hi).2.1,
    ν,16*r*window m,hv,fun i hi => (hrow i hi).2.2⟩,row_cost ht hj⟩

theorem rows_of_rate (hE : ¬Sid E) (hr : Rate E m γ₀) :
    ∃ D : Rows E m, D.height ≤ ratio m * D.centers.card := by
  obtain ⟨P,hP⟩ := exists_dense hE (show 1 ≤ radius m by linarith [radius_large m])
  obtain ⟨F,q,μ,hμ⟩ := bias_from_rate hP.sub hP.ne hP.nz hr
  have hq := hμ.pos
  have hq' := hμ.tiny
  have hd := pow_le_one₀ hq.le (by linarith : q ≤ 1) (n := 4)
  obtain ⟨s,a,ha,hs⟩ := train μ hμ.positive (by positivity) hd hμ.bias
  have hsz : q * s.card ≤ 32 * dim P * cost m := by
    apply le_of_mul_le_mul_right _ (pow_pos hq 7)
    linarith only [hs,hμ.entropy]
  obtain ⟨t,_,ht,U,hU,hsize,hcov⟩ := sample_residual ha hμ.ne
    (fun e => hP.nz (hμ.sub e)) hq hq'
  have ht' : (t.card:ℝ) ≤ 640 * dim P * cost m := by linarith only [ht,hsz]
  obtain ⟨ν,hν,hν'⟩ := amplify a t (window_big m) hμ.lower hd
  let C (b : ℤ) := U.filter (fun n => hit a (q^4/2) (n-b) t)
  have hc : ∀ b, C b ⊆ U := fun _ => filter_subset _ _
  have hh (n : ℤ) (hn : n ∈ U) : ∃ b ∈ pivots a s, n ∈ C b := by
    obtain ⟨b,hb,hb'⟩ := hcov n hn
    exact ⟨b,hb,mem_filter.mpr ⟨hn,hb'⟩⟩
  have hsize' : P.card ≤ (m+1) * (20 * U.card) :=
    hμ.large.trans (Nat.mul_le_mul_left _ hsize)
  have hb : 2 * (pivots a s).card * m ≤ U.card := by
    have hex := expense (dim_lb hP.ne hP.nz) hq (by linarith) hμ.lower hsz a
    have hcc : 40 * ((m:ℝ)+1) * ((pivots a s).card:ℝ) * m ≤ (m+1:ℝ) * (20*U.card) :=
      hex.trans (hP.large.trans (by exact_mod_cast hsize'))
    have hnat : 40 * (m+1) * (pivots a s).card * m ≤ (m+1) * (20 * U.card) := by
      exact_mod_cast hcc
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (m+1)*20)
    linarith only [hnat]
  obtain ⟨V,hV,hv,hv'⟩ := prune C hc hh hb
  have hup := hU.trans hμ.sub
  have hvsize : P.card ≤ 40 * (m+1) * V.card := by
    refine hsize'.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)).trans_eq ?_)
    ring
  apply make_rows hP (hV.trans hup) hvsize C (fun b => (hc b).trans hup) hv' ν ht' hν
  intro b i hi j hj
  have hvv := hν' _ _ (mem_filter.mp hj).2 (mem_filter.mp hi).2
  rwa [show (j-b)-(i-b) = j-i by omega] at hvv

theorem rich_rows (hE : ¬Sid E) (hslow : Slow E) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ m ≥ N, ∃ D : Rows E m, D.height ≤ ε * D.centers.card := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ratio_tendsto.eventually (gt_mem_nhds hε))
  obtain ⟨m,hm,hr⟩ := hslow γ₀ γ₀_pos (max N K)
  obtain ⟨D,hD⟩ := rows_of_rate hE hr
  exact ⟨m,(le_max_left _ _).trans hm,D,hD.trans
    (mul_le_mul_of_nonneg_right (hK m ((le_max_right _ _).trans hm)).le (by positivity))⟩

end Green411
end
end

-- Dichotomy.Gaussian
section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

lemma product_int {J : Finset ℤ} (hd : AddDissociated (J:Set ℤ)) (c : ℤ → ℂ) (t : ℝ) :
    (∫ x, ∏ i ∈ J, (1+t*(c i * χ i x).re) ∂H) = 1 := by
  classical
  have hh : AddDissociated ((J.image embed : Finset DualT) : Set DualT) := by
    rw [coe_image]
    exact diss_image embed embed_inj hd
  let d := Function.extend embed (fun i => conj (c i)) (fun _ => 0)
  have he (y : GroupT) : Sidon.Riesz.product (J.image embed) d t y =
      ∏ i ∈ J, (1+t*(c i * χ i y.toAdd).re) := by
    simp only [Sidon.Riesz.product,prod_image embed_inj.injOn,d,embed_inj.extend_apply,
      embed_apply,← map_mul,Complex.conj_re]
  have h := Sidon.Riesz.integral_product hh d t
  simp_rw [he] at h
  exact h

lemma small_exp {x b : ℝ} (hb : |x| ≤ b) (hb' : b ≤ 1/2) :
    exp x ≤ exp (2*b^2) * (1+x) := by
  have hx : 1/2 ≤ 1+x := by linarith [(abs_le.mp hb).1]
  have hp : 0 < 1+x := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have h1 : x - 2*b^2 ≤ 1 - (1+x)⁻¹ := by
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ hp]
    linarith only [sq_le_sq.mpr (hb.trans (le_abs_self _)),
      mul_le_mul_of_nonneg_left hx (sq_nonneg b)]
  calc
    _ ≤ exp (2*b^2 + log (1+x)) := exp_le_exp.mpr (by linarith)
    _ = _ := by rw [exp_add,exp_log hp]

variable {J : Finset ℤ} {c : ℤ → ℂ} {t : ℝ}

lemma gauss_real (hd : AddDissociated (J:Set ℤ)) (hc : ∀ i ∈ J, ‖c i‖ ≤ 4)
    (ht : 0 ≤ t) (ht' : t ≤ 1/16) :
    (∫ x, exp (2*t*(poly J c x).re) ∂H) ≤ exp (128*t^2*J.card) := by
  have he (x : T) : exp (2*t*(poly J c x).re) ≤
      exp (128*t^2*J.card) * (∏ i ∈ J, (1+2*t*(c i * χ i x).re)) := by
    unfold poly
    rw [Complex.re_sum,Finset.mul_sum,exp_sum,
      show 128*t^2*J.card = (J.card:ℝ)*(2*(8*t)^2) by ring,exp_nat_mul,
      ← prod_const,← prod_mul_distrib]
    apply prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    intro i hi
    apply small_exp _ (by linarith)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*t)]
    have hb : |(c i * χ i x).re| ≤ 4 := (Complex.abs_re_le_norm _).trans
      (by rw [norm_mul,norm_χ,mul_one]; exact hc i hi)
    linarith only [mul_le_mul_of_nonneg_left hb ht]
  have hh := integral_mono (μ := H)
    (int_cont (show Continuous (fun x => exp (2*t*(poly J c x).re)) by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop))
    (int_cont (show Continuous (fun x => exp (128*t^2*J.card) *
      (∏ i ∈ J, (1+2*t*(c i * χ i x).re))) by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop)) he
  rwa [integral_const_mul,product_int hd,mul_one] at hh

def orient : Finset ℂ := {1,-1,Complex.I,-Complex.I}

lemma orient_norm {z : ℂ} (hz : z ∈ orient) : ‖z‖ = 1 := by
  simp only [orient,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl <;> simp

lemma orient_card : orient.card ≤ 4 := by
  unfold orient
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)

lemma orient_large (z : ℂ) : ∃ u ∈ orient, ‖z‖ ≤ 2 * (u*z).re := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  rcases le_total |z.im| |z.re| with hr|hi
  · rcases le_total 0 z.re with hp|hn
    · exact ⟨1,by simp [orient],by rw [one_mul]; rw [abs_of_nonneg hp] at hr h; linarith⟩
    · refine ⟨-1,by simp [orient],?_⟩
      simp only [neg_mul,one_mul,Complex.neg_re]
      rw [abs_of_nonpos hn] at hr h
      linarith
  · rcases le_total 0 z.im with hp|hn
    · refine ⟨-Complex.I,by simp [orient],?_⟩
      rw [neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg]
      rw [abs_of_nonneg hp] at hi h
      linarith
    · refine ⟨Complex.I,by simp [orient],?_⟩
      rw [Complex.I_mul_re]
      rw [abs_of_nonpos hn] at hi h
      linarith

theorem gauss_abs (hd : AddDissociated (J:Set ℤ)) (hc : ∀ i ∈ J, ‖c i‖ ≤ 4)
    (ht : 0 ≤ t) (ht' : t ≤ 1/16) :
    (∫ x, exp (t*‖poly J c x‖) ∂H) ≤ 4 * exp (128*t^2*J.card) := by
  let f (z : ℂ) (x : T) := exp (2*t*(poly J (fun i => z*c i) x).re)
  have hf (z : ℂ) : Continuous (f z) := by unfold f; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop
  have he (x : T) : exp (t*‖poly J c x‖) ≤ ∑ z ∈ orient, f z x := by
    obtain ⟨u,hu,hu'⟩ := orient_large (poly J c x)
    refine le_trans ?_ (single_le_sum (f := fun z => f z x) (fun _ _ => (exp_pos _).le) hu)
    have hh : poly J (fun i => u*c i) x = u * poly J c x := by
      simp only [poly,Finset.mul_sum,mul_assoc]
    unfold f
    rw [hh,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hu' ht]
  refine (integral_mono (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop))
    (int_cont (continuous_finsetSum orient (fun i _ => hf i))) he).trans ?_
  rw [integral_finsetSum _ (fun i _ => int_cont (hf i))]
  have hh (z : ℂ) (hz : z ∈ orient) : (∫ x, f z x ∂H) ≤ exp (128*t^2*J.card) :=
    gauss_real hd (fun i hi => by rw [norm_mul,orient_norm hz,one_mul]; exact hc i hi) ht ht'
  apply le_trans (sum_le_sum hh)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast orient_card) (exp_pos _).le

end Green411
end
end

-- Dichotomy.Smooth
section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

def unitRow (A : Finset ℤ) (x : T) := raw A x / (A.card : ℂ)
lemma cont_unitRow (A : Finset ℤ) : Continuous (unitRow A) := by
  unfold unitRow
  have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop

lemma norm_unitRow (A : Finset ℤ) (x : T) : ‖unitRow A x‖ ≤ 1 := by
  have hh : ‖raw A x‖ ≤ (A.card:ℝ) := by
    simpa [raw] using norm_sum_le A (fun i => χ i x)
  rw [unitRow,norm_div,Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos A.card with he|he
  · simp [he]
  · exact (div_le_one (by exact_mod_cast he)).mpr hh

lemma mean_unitRow {A : Finset ℤ} (ha : 0 < A.card) :
    (∫ x, ‖unitRow A x‖ ∂H) ≤ 1 / √(A.card:ℝ) := by
  let c := ∫ x, ‖raw A x‖ ∂H
  have he (x : T) : 2*c*‖raw A x‖ - c^2 ≤ ‖raw A x‖^2 := by
    nlinarith only [sq_nonneg (‖raw A x‖-c)]
  have hh := integral_mono (μ := H)
    (int_cont (show Continuous (fun x => 2*c*‖raw A x‖ - c^2) by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrunitRow := cont_unitRow; fun_prop))
    (int_cont (show Continuous (fun x => ‖raw A x‖^2) by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrunitRow := cont_unitRow; fun_prop)) he
  rw [integral_sub (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrunitRow := cont_unitRow; fun_prop)) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul,raw_square] at hh
  have hsq : c^2 ≤ (A.card:ℝ) := by unfold c at *; linarith
  have hp : (0:ℝ) < A.card := by exact_mod_cast ha
  simp only [unitRow,norm_div,Complex.norm_natCast,integral_div]
  rw [div_le_div_iff₀ hp (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le hsq) (sqrt_nonneg _)).trans_eq
    (by rw [← sq,sq_sqrt hp.le])

namespace Rows
variable {E : Set ℤ} {m : ℕ} (D : Rows E m)
def X (i : ℤ) := unitRow (D.row i)
def Y (i : ℤ) (x : T) := (∑ b ∈ D.row i, χ b x / D.ν.cf b) / m

lemma cont_X (i : ℤ) : Continuous (D.X i) := cont_unitRow _
lemma cont_Y (i : ℤ) : Continuous (D.Y i) := by unfold Y; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrunitRow := cont_unitRow; have fPrX := D.cont_X; fun_prop

lemma cf_low {i b : ℤ} (hi : i ∈ D.centers) (hb : b ∈ D.row i) :
    1/2 ≤ ‖D.ν.cf b‖ := (D.smooth i hi b hb).trans (Complex.re_le_norm _)

lemma Y_bound (hm : 0 < m) {i : ℤ} (hi : i ∈ D.centers) (x : T) :
    ‖D.Y i x‖ ≤ 2 := by
  rw [Y,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast hm)]
  apply (norm_sum_le _ _).trans
  have he (b : ℤ) (hb : b ∈ D.row i) : ‖χ b x / D.ν.cf b‖ ≤ 2 := by
    have hh := D.cf_low hi hb
    rw [norm_div,norm_χ]
    exact (one_div_le (by linarith : 0 < ‖D.ν.cf b‖) (by norm_num)).mpr hh
  simpa [D.size i hi,mul_comm] using sum_le_sum he

lemma smooth_X {i : ℤ} (hi : i ∈ D.centers) (y : T) :
    (∫ x, (D.ν.f x:ℂ) * D.Y i (y+x) ∂H) = D.X i y := by
  unfold X Y unitRow raw
  simp only [mul_div_assoc',Finset.mul_sum,integral_div]
  rw [D.size i hi,integral_finsetSum _ (fun b _ => int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrunitRow := cont_unitRow; have fPrX := D.cont_X; have fPrY := D.cont_Y; fun_prop))]
  congr 1
  apply sum_congr rfl
  intro b hb
  have hn : D.ν.cf b ≠ 0 := norm_ne_zero_iff.mp
    (by linarith [D.cf_low hi hb] : ‖D.ν.cf b‖ ≠ 0)
  have he (x : T) : (D.ν.f x:ℂ) * χ b (y+x) = χ b y * ((D.ν.f x:ℂ) * χ b x) := by
    rw [χ_plus]; ring
  simp_rw [integral_div,he,integral_const_mul]
  exact mul_div_cancel_right₀ _ hn

def cross (x : T) (z : Plane) := ∑ i ∈ D.centers, D.X i z.1 * conj (D.X i z.2) * χ i x
def major (x : T) (z : Plane) := ∑ i ∈ D.centers, D.Y i z.1 * conj (D.Y i z.2) * χ i x
def pairLaw (z : Plane) := D.ν.f z.1 * D.ν.f z.2

lemma cont_pairLaw : Continuous D.pairLaw := by unfold pairLaw; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrunitRow := cont_unitRow; have fPrX := D.cont_X; have fPrY := D.cont_Y; fun_prop
lemma cont_major (x : T) : Continuous (D.major x) := by unfold major; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrunitRow := cont_unitRow; have fPrX := D.cont_X; have fPrY := D.cont_Y; have fPrpairLaw := D.cont_pairLaw; fun_prop
lemma cont_major_joint : Continuous (Function.uncurry D.major) := by
  change Continuous (fun z : T × Plane => D.major z.1 z.2)
  unfold major
  have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrunitRow := cont_unitRow; have fPrX := D.cont_X; have fPrY := D.cont_Y; have fPrpairLaw := D.cont_pairLaw; have fPrmajor := D.cont_major; fun_prop

lemma pair_mass : (∫ z, D.pairLaw z ∂H₂) = 1 := by
  unfold pairLaw
  rw [integral_prod_mul D.ν.f D.ν.f,D.ν.mass,one_mul]

lemma major_average (x : T) (z : Plane) :
    (∫ u, (D.pairLaw u:ℂ) * D.major x (z+u) ∂H₂) = D.cross x z := by
  unfold major cross
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrunitRow := cont_unitRow; have fPrX := D.cont_X; have fPrY := D.cont_Y; have fPrpairLaw := D.cont_pairLaw; have fPrmajor := D.cont_major; have fPrmajor_joint := D.cont_major_joint; fun_prop))]
  apply sum_congr rfl
  intro i hi
  let f (y v : T) := (D.ν.f v:ℂ) * D.Y i (y+v)
  have he (u : Plane) : (D.pairLaw u:ℂ) *
      (D.Y i (z+u).1 * conj (D.Y i (z+u).2) * χ i x) =
      (f z.1 u.1 * conj (f z.2 u.2)) * χ i x := by
    simp only [pairLaw,Complex.ofReal_mul,Prod.fst_add,Prod.snd_add,f,map_mul,Complex.conj_ofReal]
    ring
  simp_rw [he]
  rw [integral_mul_const,integral_prod_mul (f z.1) (fun u => conj (f z.2 u)),integral_conj]
  unfold f
  rw [D.smooth_X hi,D.smooth_X hi]

end Rows
end Green411
end
end

-- Dichotomy.OffDiagonal
section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411.Rows

variable {E : Set ℤ} {m : ℕ} (D : Rows E m) {t : ℝ}

def weight (t : ℝ) (x : T) (z : Plane) := exp (t * ‖D.major x z‖)
def volume (t : ℝ) (x : T) := ∫ z, D.weight t x z ∂H₂
def error (t : ℝ) (x : T) := (2 * D.height + log (D.volume t x)) / t

lemma cont_weight (t : ℝ) (x : T) : Continuous (D.weight t x) := by
  unfold weight; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrunitRow := cont_unitRow; have fPrRowsX := D.cont_X; have fPrRowsY := D.cont_Y; have fPrRowspairLaw := D.cont_pairLaw; have fPrRowsmajor := D.cont_major; fun_prop

lemma joint_weight (t : ℝ) : Continuous (Function.uncurry (D.weight t)) :=
  (continuous_const.fun_mul D.cont_major_joint.norm).rexp
lemma cont_volume (t : ℝ) : Continuous (D.volume t) := cont_avg (D.joint_weight t)
lemma volume_pos (t : ℝ) (x : T) : 0 < D.volume t x :=
  int_positive (D.cont_weight _ _) (fun _ => exp_pos _)
lemma cont_log_volume (t : ℝ) : Continuous (fun x => log (D.volume t x)) :=
  (D.cont_volume _).log (fun _ => (D.volume_pos _ _).ne')
lemma cont_error (t : ℝ) : Continuous (D.error t) :=
  (continuous_const.add (D.cont_log_volume t)).div_const _

lemma cross_bound (ht : 0 < t) (x : T) (z : Plane) : ‖D.cross x z‖ ≤ D.error t x := by
  let f (u : Plane) := t * ‖D.major x (z+u)‖
  have hn (u : Plane) : 0 ≤ D.pairLaw u := mul_nonneg (D.ν.nn _) (D.ν.nn _)
  have he : t * ‖D.cross x z‖ ≤ ∫ u, D.pairLaw u * f u ∂H₂ := by
    rw [← D.major_average]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) ht.le) ?_
    rw [← integral_const_mul]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn u)]
    exact mul_left_comm _ _ _
  have hb (u : Plane) : D.pairLaw u ≤ exp (2*D.height) := by
    rw [two_mul,exp_add]
    exact mul_le_mul (D.bounded _) (D.bounded _) (D.ν.nn _) (exp_pos _).le
  have hh := exp_avg_le (μ := H₂) (f := f) (by unfold f; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrunitRow := cont_unitRow; have fPrRowsX := D.cont_X; have fPrRowsY := D.cont_Y; have fPrRowspairLaw := D.cont_pairLaw; have fPrRowsmajor := D.cont_major; have fPrweight := D.cont_weight; have fPrvolume := D.cont_volume;  have fPrerror := D.cont_error; fun_prop)
    D.cont_pairLaw hn D.pair_mass hb
  have hu : (∫ u, exp (f u) ∂H₂) = D.volume t x :=
    integral_add_left_eq_self (μ := H₂) (D.weight t x) z
  rw [hu] at hh
  rw [error,le_div_iff₀ ht,mul_comm]
  apply exp_le_exp.mp
  rw [exp_add,exp_log (D.volume_pos _ _)]
  exact (exp_le_exp.mpr he).trans hh

lemma mean_weight (hm : 0 < m) (ht : 0 ≤ t) (ht' : t ≤ 1/16) (z : Plane) :
    (∫ x, D.weight t x z ∂H) ≤ 4 * exp (128*t^2*D.centers.card) := by
  apply gauss_abs (c := fun i => D.Y i z.1 * conj (D.Y i z.2)) D.diss _ ht ht'
  intro i hi
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_mul (D.Y_bound hm hi _) (D.Y_bound hm hi _) (norm_nonneg _)
    (by norm_num)).trans (by norm_num)

lemma mean_volume (hm : 0 < m) (ht : 0 ≤ t) (ht' : t ≤ 1/16) :
    (∫ x, log (D.volume t x) ∂H) ≤ log 4 + 128*t^2*D.centers.card := by
  have hi : Integrable (Function.uncurry (D.weight t)) (H.prod H₂) := int_cont (D.joint_weight t)
  have hh : (∫ x, D.volume t x ∂H) ≤ 4 * exp (128*t^2*D.centers.card) := by
    unfold volume
    rw [integral_integral_swap hi]
    have hu := integral_mono hi.integral_prod_right (integrable_const _) (D.mean_weight hm ht ht')
    simpa using hu
  have he := avg_log_le (D.cont_volume t) (D.volume_pos t) hh
  rwa [log_mul (by norm_num) (exp_pos _).ne',log_exp] at he

theorem mean_error (hm : 2 ≤ m) (ht : 0 < t) (ht' : t ≤ 1/16)
    (hb : D.height ≤ t^2 * D.centers.card) :
    (∫ x, D.error t x ∂H) ≤ 150*t*D.centers.card := by
  unfold error
  rw [integral_div,integral_add (integrable_const _) (int_cont (D.cont_log_volume t)),
    integral_const,probReal_univ,one_smul,div_le_iff₀ ht]
  linarith only [D.mean_volume (by omega) ht.le ht', hb, D.height_low hm,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

end Green411.Rows
end
end

-- Dichotomy.Gram
section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

def offSum (A : Finset ℤ) (f : ℤ → ℤ → ℝ) :=
  ∑ a ∈ A, ∑ b ∈ A.erase a, f a b

lemma off_mono {A : Finset ℤ} {f g : ℤ → ℤ → ℝ}
    (h : ∀ a ∈ A, ∀ b ∈ A.erase a, f a b ≤ g a b) : offSum A f ≤ offSum A g :=
  sum_le_sum fun a ha => sum_le_sum fun b hb => h a ha b hb

lemma off_mul (A : Finset ℤ) (f : ℤ → ℤ → ℝ) (r : ℝ) :
    offSum A (fun i j => r * f i j) = r * offSum A f := by
  simp only [offSum,Finset.mul_sum]

lemma off_add (A : Finset ℤ) (f g : ℤ → ℤ → ℝ) :
    offSum A (fun i j => f i j + g i j) = offSum A f + offSum A g := by
  simp only [offSum,sum_add_distrib]

lemma off_comm (A J : Finset ℤ) (f : ℤ → ℤ → ℤ → ℝ) :
    (∑ i ∈ J, offSum A (f i)) = offSum A (fun a b => ∑ i ∈ J, f i a b) := by
  unfold offSum
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma double_diag (A : Finset ℤ) (f : ℤ → ℤ → ℝ) :
    (∑ i ∈ A, ∑ j ∈ A, f i j) = (∑ i ∈ A, f i i) + offSum A f := by
  unfold offSum
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i hi => (add_sum_erase _ (f i) hi).symm

def gram (J : Finset ℤ) (v : ℤ → ℤ → ℂ) (a b : ℤ) :=
  ∑ i ∈ J, v a i * conj (v b i)

lemma gram_diag (J : Finset ℤ) (v : ℤ → ℤ → ℂ) (a : ℤ) :
    ‖gram J v a a‖ = ∑ i ∈ J, ‖v a i‖ ^ 2 := by
  simp only [gram,Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)

lemma gram_expansion (J A : Finset ℤ) (v : ℤ → ℤ → ℂ) (z : ℤ → ℂ) :
    ((∑ i ∈ J, ‖∑ a ∈ A, z a * v a i‖ ^ 2 : ℝ) : ℂ) =
    ∑ a ∈ A, ∑ b ∈ A, z a * conj (z b) * gram J v a b := by
  rw [Complex.ofReal_sum]
  have he (i : ℤ) :
      ((‖∑ a ∈ A, z a * v a i‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ A, ∑ b ∈ A, z a * conj (z b) * (v a i * conj (v b i)) := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    rw [map_mul]
    ring
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp only [gram,Finset.mul_sum]

theorem gram_bound (J A : Finset ℤ) (v : ℤ → ℤ → ℂ) (z u : ℤ → ℂ)
    (hu : ∀ i ∈ J, ‖u i‖ = 1) :
    ‖∑ a ∈ A, z a * (∑ i ∈ J, u i * v a i)‖^2 ≤
      J.card * ((∑ a ∈ A, ‖z a‖^2 * ∑ i ∈ J, ‖v a i‖^2) +
         offSum A (fun a b => ‖z a‖ * ‖z b‖ * ‖gram J v a b‖)) := by
  have he : (∑ a ∈ A, z a * ∑ i ∈ J, u i * v a i) =
      ∑ i ∈ J, u i * ∑ a ∈ A, z a * v a i := by
    simp only [Finset.mul_sum,mul_left_comm (z _) (u _)]
    exact sum_comm
  rw [he]
  have hnorm : ‖∑ i ∈ J, u i * ∑ a ∈ A, z a * v a i‖ ≤
      ∑ i ∈ J, ‖∑ a ∈ A, z a * v a i‖ := by
    apply (norm_sum_le _ _).trans_eq
    exact sum_congr rfl fun i hi => by rw [norm_mul,hu i hi,one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ((cauchy_count _ _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hh := congrArg Complex.re (gram_expansion J A v z)
  simp only [Complex.ofReal_re,Complex.re_sum] at hh
  rw [hh]
  refine le_trans (b := ∑ a ∈ A, ∑ b ∈ A, ‖z a‖ * ‖z b‖ * ‖gram J v a b‖) ?_ ?_
  · apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_mul,Complex.norm_conj])
  · rw [double_diag]
    simp only [gram_diag,← sq]
    exact le_rfl

end Green411
end
end

-- Dichotomy.Diagonal
section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

lemma coeff_diag {A : Finset ℤ} {z : ℤ → ℂ} {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A) :
    ‖z a‖ * ‖z b‖ ≤ ∑ j ∈ A, ‖z j‖^2 := by
  have hh (i : ℤ) (hi : i ∈ A) : ‖z i‖^2 ≤ ∑ j ∈ A, ‖z j‖^2 :=
    single_le_sum (f := fun j => ‖z j‖^2) (fun _ _ => sq_nonneg _) hi
  nlinarith only [hh a ha,hh b hb,sq_nonneg (‖z a‖ - ‖z b‖)]

lemma unitRow_mul (J : Finset ℤ) (x : T) : (J.card:ℂ) * unitRow J x = raw J x := by
  rcases Nat.eq_zero_or_pos J.card with h|h
  · rw [card_eq_zero.mp h]
    simp [raw]
  · exact mul_div_cancel₀ _ (by exact_mod_cast h.ne')

lemma gram_unit (J : Finset ℤ) (d : ℤ → T) (a b : ℤ) :
    ‖gram J (fun j i => χ i (d j)) a b‖ = J.card * ‖unitRow J (d a - d b)‖ := by
  rw [← Complex.norm_natCast,← norm_mul,unitRow_mul]
  simp only [gram,raw,χ_minus]

theorem diagonal {J : Finset ℤ} (hj : 0 < J.card) (A : Finset ℤ) (d : ℤ → T) (y : T) :
    (∑ a ∈ A, ‖unitRow J (y+d a)‖^2) ≤ 1 + offSum A (fun a b => ‖unitRow J (d a-d b)‖) := by
  let z (a : ℤ) := conj (unitRow J (y+d a))
  let v (a i : ℤ) := χ i (d a)
  let u (i : ℤ) := χ i y
  let S := ∑ a ∈ A, ‖unitRow J (y+d a)‖^2
  let B := offSum A (fun a b => ‖unitRow J (d a-d b)‖)
  have hc : ∑ a ∈ A, ‖z a‖^2 = S := by simp [S,z]
  have hi (a : ℤ) : (∑ i ∈ J, u i * v a i) = (J.card:ℂ) * unitRow J (y+d a) := by
    simp only [u,v,unitRow_mul,raw,χ_plus]
  have hl : ‖∑ a ∈ A, z a * (∑ i ∈ J, u i * v a i)‖ = J.card * S := by
    have he (a : ℤ) : z a * (∑ i ∈ J, u i * v a i) =
        (J.card:ℂ) * ((‖unitRow J (y+d a)‖^2:ℝ):ℂ) := by
      rw [hi]
      unfold z
      rw [mul_left_comm, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [he,← Finset.mul_sum,← Complex.ofReal_sum,norm_mul,Complex.norm_natCast,
      Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  have he : (∑ a ∈ A, ‖z a‖^2 * ∑ i ∈ J, ‖v a i‖^2) = S * J.card := by
    simp only [v,norm_χ,one_pow,sum_const,nsmul_eq_mul,mul_one,← Finset.sum_mul,hc]
  have hb : offSum A (fun a b => ‖z a‖ * ‖z b‖ * ‖gram J v a b‖) ≤ S * J.card * B := by
    unfold B
    rw [← off_mul]
    apply off_mono
    intro a ha b hb
    unfold v
    rw [gram_unit,← mul_assoc]
    have h := coeff_diag (z := z) ha (mem_erase.mp hb).2
    rw [hc] at h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (norm_nonneg _)
  have h := gram_bound J A v z u (fun _ _ => norm_χ _ _)
  rw [hl,he] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left (add_le_add_right hb _) (by positivity))
  change S ≤ 1+B
  have hs : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  rcases hs.eq_or_lt with hz|hz
  · have hb' : 0 ≤ B := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · have hJ : (0:ℝ) < J.card := by exact_mod_cast hj
    apply le_of_mul_le_mul_left _ (show 0 < (J.card:ℝ)^2 * S by positivity)
    linarith only [hh]

end Green411
end
end

-- Dichotomy.Packet
section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411.Rows

variable {E : Set ℤ} {m : ℕ} (D : Rows E m)
def packet (y : T) := ∑ i ∈ D.centers, χ i y * D.X i y
def noise (t : ℝ) (x : T) := (∑ i ∈ D.centers, ‖D.X i x‖) + D.error t x
def matrix (d : ℤ → T) (y : T) (a i : ℤ) := χ i (d a) * D.X i (y+d a)

lemma gram_cross (d : ℤ → T) (y : T) (a b : ℤ) :
    gram D.centers (D.matrix d y) a b = D.cross (d a - d b) (y+d a,y+d b) := by
  apply sum_congr rfl
  intro i _
  simp only [matrix,map_mul,χ_minus]
  ring

lemma packet_matrix (d : ℤ → T) (y : T) (a : ℤ) :
    (∑ i ∈ D.centers, χ i y * D.matrix d y a i) = D.packet (y+d a) := by
  simp only [packet,matrix,χ_plus,mul_assoc]

lemma diagonal_sum (hm : 0 < m) (A : Finset ℤ) (d : ℤ → T) (y : T) (z : ℤ → ℂ)
    (hz : ∀ a, ‖z a‖ ≤ 1) :
    (∑ a ∈ A, ‖z a‖^2 * ∑ i ∈ D.centers, ‖D.matrix d y a i‖^2) ≤
      D.centers.card + offSum A (fun a b => ∑ i ∈ D.centers, ‖D.X i (d a - d b)‖) := by
  have he (a : ℤ) (i : ℤ) : ‖D.matrix d y a i‖ = ‖D.X i (y+d a)‖ := by
    rw [matrix,norm_mul,norm_χ,one_mul]
  have h (a : ℤ) (_ : a ∈ A) :
      ‖z a‖^2 * (∑ i ∈ D.centers, ‖D.matrix d y a i‖^2) ≤
      ∑ i ∈ D.centers, ‖D.X i (y+d a)‖^2 := by
    simp_rw [he]
    exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hz a))
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  have hi (i : ℤ) (hi : i ∈ D.centers) :
      (∑ a ∈ A, ‖D.X i (y+d a)‖^2) ≤ 1 + offSum A (fun a b => ‖D.X i (d a-d b)‖) :=
    diagonal (J := D.row i) (by rwa [D.size i hi]) A d y
  refine (sum_le_sum hi).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,off_comm A D.centers
    (fun i a b => ‖D.X i (d a - d b)‖)]

lemma cross_sum {t : ℝ} (ht : 0 < t) (A : Finset ℤ) (d : ℤ → T) (y : T) (z : ℤ → ℂ)
    (hz : ∀ a, ‖z a‖ ≤ 1) :
    offSum A (fun a b => ‖z a‖ * ‖z b‖ * ‖gram D.centers (D.matrix d y) a b‖) ≤
      offSum A (fun a b => D.error t (d a-d b)) := by
  apply off_mono
  intro a _ b _
  rw [D.gram_cross]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (D.cross_bound ht _ _)
  exact (mul_le_of_le_one_left (norm_nonneg _) (hz _)).trans (hz _)

theorem packet_bound (hm : 0 < m) {t : ℝ} (ht : 0 < t) (A : Finset ℤ) (d : ℤ → T) (y : T) :
    (∑ a ∈ A, ‖D.packet (y+d a)‖)^2 ≤
      D.centers.card * (D.centers.card + offSum A (fun a b => D.noise t (d a-d b))) := by
  let z (a : ℤ) := sgn (D.packet (y+d a))
  have hz (a : ℤ) : ‖z a‖ ≤ 1 := sgn_bound _
  have hh := gram_bound D.centers A (D.matrix d y) z (fun i => χ i y) (fun _ _ => norm_χ _ _)
  have he (a : ℤ) : z a * (∑ i ∈ D.centers, χ i y * D.matrix d y a i) =
      (‖D.packet (y+d a)‖ : ℂ) := by rw [D.packet_matrix]; exact sgn_mul _
  simp_rw [he,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  apply le_trans (add_le_add (D.diagonal_sum hm A d y z hz) (D.cross_sum ht A d y z hz))
  rw [add_assoc, ← off_add]
  exact le_rfl

lemma cont_noise (t : ℝ) : Continuous (D.noise t) := by unfold noise; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrRowsX := D.cont_X; have fPrRowsY := D.cont_Y; have fPrRowspairLaw := D.cont_pairLaw; have fPrRowsmajor := D.cont_major; have fPrRowsweight := D.cont_weight; have fPrRowsvolume := D.cont_volume; have fPrRowserror := D.cont_error; fun_prop

theorem mean_noise (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/16)
    (hb : D.height ≤ t^2 * D.centers.card) :
    (∫ x, D.noise t x ∂H) ≤ D.centers.card * (1/√(m:ℝ) + 150*t) := by
  unfold noise
  rw [integral_add (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrRowsX := D.cont_X; have fPrRowsY := D.cont_Y; have fPrRowspairLaw := D.cont_pairLaw; have fPrRowsmajor := D.cont_major; have fPrRowsweight := D.cont_weight; have fPrRowsvolume := D.cont_volume; have fPrRowserror := D.cont_error; have fPrnoise := D.cont_noise; fun_prop)) (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrRowsX := D.cont_X; have fPrRowsY := D.cont_Y; have fPrRowspairLaw := D.cont_pairLaw; have fPrRowsmajor := D.cont_major; have fPrRowsweight := D.cont_weight; have fPrRowsvolume := D.cont_volume; have fPrRowserror := D.cont_error; have fPrnoise := D.cont_noise; fun_prop)),
    integral_finsetSum _ (fun i _ => int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrRowsX := D.cont_X; have fPrRowsY := D.cont_Y; have fPrRowspairLaw := D.cont_pairLaw; have fPrRowsmajor := D.cont_major; have fPrRowsweight := D.cont_weight; have fPrRowsvolume := D.cont_volume; have fPrRowserror := D.cont_error; have fPrnoise := D.cont_noise; fun_prop))]
  have hh (i : ℤ) (hi : i ∈ D.centers) : (∫ x, ‖D.X i x‖ ∂H) ≤ 1/√(m:ℝ) := by
    have hu := mean_unitRow (A := D.row i) (by rw [D.size i hi]; omega)
    rw [D.size i hi] at hu
    exact hu
  refine (add_le_add (sum_le_sum hh) (D.mean_error hm ht ht' hb)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

end Green411.Rows
end
end

-- Dichotomy.Translate
section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

lemma off_average (A : Finset ℤ) {f : T → ℝ} (hf : Continuous f) {B : ℝ} (hb : 0 ≤ B)
    (hu : (∫ x, f x ∂H) ≤ B) :
    ∃ x : T, offSum A (fun a b => f (a • x - b • x)) ≤ (A.card:ℝ)^2 * B := by
  let g (a b : ℤ) (x : T) := f (a • x - b • x)
  have hc (a b : ℤ) : Continuous (g a b) := by unfold g; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop
  have hc' (a : ℤ) : Continuous (fun x => ∑ b ∈ A.erase a, g a b x) :=
    continuous_finsetSum _ (fun b _ => hc a b)
  have hh : Continuous (fun x => ∑ a ∈ A, ∑ b ∈ A.erase a, g a b x) :=
    continuous_finsetSum _ (fun a _ => hc' a)
  obtain ⟨x,hx⟩ := exists_le_avg (μ := H) hh
  refine ⟨x,hx.trans ?_⟩
  rw [integral_finsetSum _ (fun a _ => int_cont (hc' a))]
  have he (a : ℤ) (_ : a ∈ A) :
      (∫ x, ∑ b ∈ A.erase a, g a b x ∂H) ≤ A.card * B := by
    rw [integral_finsetSum _ (fun b _ => int_cont (hc a b))]
    have h (b : ℤ) (hb : b ∈ A.erase a) : (∫ x, g a b x ∂H) ≤ B := by
      have hne := (mem_erase.mp hb).1.symm
      unfold g
      simp only [← sub_smul]
      exact (int_mult (sub_ne_zero.mpr hne) hf).le.trans hu
    apply le_trans (sum_le_sum h)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) hb
  refine (sum_le_sum he).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

theorem translate {E : Set ℤ} (hE : ¬Sid E) (hslow : Slow E) (A : Finset ℤ) :
    ∃ (m : ℕ) (D : Rows E m) (x : T), 0 < m ∧
      ∀ y, (∑ a ∈ A, ‖D.packet (y+a • x)‖) ≤ 2*D.centers.card := by
  let K := (A.card:ℝ) + 1
  let t := 1 / (200*K^2)
  have hK : 1 ≤ K := by simp [K]
  have h0 : 0 < K := by linarith
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/16 := by
    unfold t
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨N,hN⟩ := exists_nat_gt (K^4)
  obtain ⟨m,hm,D,hD⟩ := rich_rows hE hslow (show 0 < t^2 by positivity) (max 2 N)
  have hm' : 2 ≤ m := (le_max_left _ _).trans hm
  have hm0 : 0 < m := by omega
  have hn : K^2 ≤ √(m:ℝ) := le_sqrt_of_sq_le (by
    rw [← pow_mul]
    exact hN.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hm)))
  have hh : 1/√(m:ℝ) + 150*t ≤ 2/K^2 := by
    have hu := one_div_le_one_div_of_le (by positivity) hn
    have he : 150*t ≤ 1/K^2 := by unfold t; field_simp; norm_num
    exact (add_le_add hu he).trans_eq (by ring)
  have hc := (D.mean_noise hm' ht ht' hD).trans
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  obtain ⟨x,hx⟩ := off_average A (D.cont_noise t) (by positivity) hc
  have hx' : offSum A (fun a b => D.noise t (a • x - b • x)) ≤ 2*D.centers.card := by
    apply hx.trans
    have he : (A.card:ℝ) ≤ K := by unfold K; linarith
    calc
      _ ≤ K^2 * (D.centers.card * (2/K^2)) := by gcongr
      _ = _ := by field_simp
  refine ⟨m,D,x,hm0,?_⟩
  intro y
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity)
  apply le_trans (D.packet_bound hm0 ht A (fun a => a • x) y)
  linarith only [mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg (α := ℝ) D.centers.card),
    sq_nonneg (D.centers.card:ℝ)]

end Green411
end
end

-- Dichotomy.Pattern
section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

def digits := insert (0:ℤ) wings

lemma lift_norm (P : Finset ℤ) (c : ℤ → ℂ) (z : Plane) :
    ‖liftPoly P c z‖ = ‖poly P c z.1‖ := by rw [lift_eq,norm_mul,norm_χ,mul_one]

lemma step_bound (P : Finset ℤ) (c : ℤ → ℂ) (x y : T) :
    ‖poly P (modulate c (x,0)) y‖ ≤ mainWt * ∑ k ∈ digits, ‖poly P c (y+k • x)‖ := by
  have he (k : ℤ) : ((y,0) + move k (x,0)).1 = y + k • x := by
    simp [move,offset]; split <;> simp
  rw [← lift_norm P (modulate c (x,0)) (y,0),modulate_translate]
  rw [digits,sum_insert (show 0 ∉ wings from fun h => wing_ne h rfl),zero_smul,add_zero,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos main_pos,lift_norm]
  · apply (norm_sum_le _ _).trans
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro k hk
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (flight_pos _),lift_norm,he]
    exact mul_le_mul_of_nonneg_right (flight_le k hk) (norm_nonneg _)

lemma separate (A : Finset ℤ) : ∃ d : ℤ, Set.InjOn (fun p : ℤ × ℤ => p.1 + p.2*d)
    ((A ×ˢ digits : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
  obtain ⟨N,hN⟩ := subset_box A
  let d : ℤ := 2*N+1
  refine ⟨d,?_⟩
  rintro ⟨a,b⟩ hp ⟨i,j⟩ hq h
  have ha : a ∈ box N := hN (mem_product.mp hp).1
  have hi : i ∈ box N := hN (mem_product.mp hq).1
  rw [box,mem_Icc] at ha hi
  change a+b*d = i+j*d at h
  have hh : b = j := by
    by_contra hn
    have hu : d ≤ |(b-j)*d| := by
      rw [abs_mul,abs_of_nonneg (by unfold d; omega : 0 ≤ d)]
      exact le_mul_of_one_le_left (by unfold d; omega) (Int.one_le_abs (sub_ne_zero.mpr hn))
    rw [sub_mul,show b*d - j*d = i-a by linarith] at hu
    have hlo : |i-a| ≤ 2*(N:ℤ) := abs_sub_le_iff.mpr ⟨by omega,by omega⟩
    unfold d at hu
    omega
  subst j
  have he : a = i := add_right_cancel h
  rw [he]

theorem pattern (k : ℕ) :
    ∃ A : Finset ℤ, ∀ x : T, ∃ v, Recover k v ∧
      ∀ (P : Finset ℤ) (c : ℤ → ℂ) (y : T),
      ‖poly P (fun n => c n * v n) y‖ ≤ mainWt^k * ∑ i ∈ A, ‖poly P c (y+i • x)‖ := by
  induction k with
  | zero =>
    exact ⟨{0},fun _ => ⟨_,recover_zero,by simp⟩⟩
  | succ k ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨d,hd⟩ := separate A
    refine ⟨(A ×ˢ digits).image (fun p => p.1 + p.2*d),?_⟩
    intro x
    obtain ⟨v,hv,hv'⟩ := hA x
    let z : Plane := (d • x,0)
    refine ⟨_,hv.mul (recover_modulator z),?_⟩
    intro P c y
    have he : (fun n => c n * (v n * modulator z n)) = fun n => modulate c z n * v n := by
      funext n
      unfold modulate
      ring
    rw [he,sum_image hd,sum_product,pow_succ,mul_assoc]
    apply le_trans (hv' P (modulate c z) y)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg main_pos.le _)
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a _
    simpa only [add_smul,mul_smul,← add_assoc] using step_bound P c (d • x) (y+a • x)

end Green411
end
end

-- Dichotomy.Dichotomy
section
noncomputable section
open Finset MeasureTheory Real Filter Topology
open scoped ComplexConjugate BigOperators
namespace Green411

lemma trig_poly {α : Type*} (s : Finset α) (m : α → ℤ) (c : α → ℂ) :
    ∃ b, trig s m c = poly (s.image m) b := by
  use fun n => ∑ i ∈ s with m i = n, c i
  funext y
  refine Eq.trans (sum_fiberwise_of_maps_to (s := s) (g := m)
    (t := s.image m) (fun i hi => mem_image_of_mem m hi) (fun i => c i * χ (m i) y)).symm ?_
  unfold poly
  apply sum_congr rfl
  intro n _
  rw [Finset.sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma Rows.as_poly {E : Set ℤ} {m : ℕ} (D : Rows E m) :
    ∃ P : Finset ℤ, (P : Set ℤ) ⊆ E ∧ ∃ c, D.packet = poly P c := by
  let s := D.centers.sigma D.row
  let f (z : (i : ℤ) × ℤ) := z.1 + z.2
  obtain ⟨b,hb⟩ := trig_poly s f (fun _ => (1:ℂ)/m)
  refine ⟨s.image f,?_,b,?_⟩
  · intro n hn
    obtain ⟨⟨i,j⟩,hz,rfl⟩ := mem_image.mp hn
    exact D.sub i (mem_sigma.mp hz).1 j (mem_sigma.mp hz).2
  · rw [← hb]
    funext y
    unfold trig s
    rw [sum_sigma]
    apply sum_congr rfl
    intro i hi
    rw [Rows.X,unitRow,D.size i hi,raw,Finset.sum_div,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [f,χ_add]
    ring

lemma Rows.at_zero {E : Set ℤ} {m : ℕ} (D : Rows E m) (hm : 0 < m) :
    ‖D.packet 0‖ = D.centers.card := by
  have he (i : ℤ) (hi : i ∈ D.centers) : χ i 0 * D.X i 0 = 1 := by
    have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [X,unitRow,raw,D.size i hi,div_self hn]
  rw [packet,sum_congr rfl he]
  simp

lemma main_decay : exp loss * mainWt < 1 := by
  have h : mainWt < exp (-loss) := by
    refine lt_of_lt_of_le ?_ (add_one_le_exp _)
    norm_num [loss,γ₀,mainWt,η]
  exact (mul_lt_mul_of_pos_left h (exp_pos loss)).trans_eq (by
    rw [← exp_add,add_neg_cancel,exp_zero])

theorem not_slow {E : Set ℤ} (hE : ¬Sid E) : ¬Slow E := by
  intro hs
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (exp_pos loss).le main_pos.le) main_decay
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨k,hk,hk'⟩ := hs γ₀ γ₀_pos N
  obtain ⟨A,hA⟩ := pattern k
  obtain ⟨m,D,x,hm,hx⟩ := translate hE hs A
  obtain ⟨v,hv,hv'⟩ := hA x
  obtain ⟨P,hP,c,hc⟩ := D.as_poly
  have ht : ∀ y, ‖poly P (fun n => c n * v n) y‖ ≤ mainWt^k * (2*D.centers.card) := by
    intro y
    apply (hv' P c y).trans
    rw [← hc]
    exact mul_le_mul_of_nonneg_left (hx y) (pow_nonneg main_pos.le _)
  obtain ⟨d,hd,hvd⟩ := hv.test hk'
  have he := hd.shift P hP _ _ (mul_nonneg (pow_nonneg main_pos.le _) (by positivity)) ht 0
  have hval : (fun i => c i * v i * d i) = c := by
    funext i
    rw [mul_assoc,hvd,mul_one]
  rw [hval,← hc,D.at_zero hm] at he
  have hsmall : (exp loss * mainWt)^k < 1/2 := hN k hk
  rw [mul_pow,← exp_nat_mul,mul_comm (k:ℝ)] at hsmall
  linarith only [he,mul_lt_mul_of_pos_right hsmall D.card_pos]

theorem dichotomy (E : Set ℤ) : Sid E ∨ ∀ F, Operates E F → AnalyticAt ℝ F 0 := by
  by_cases hs : Sid E
  · exact Or.inl hs
  right
  intro F hF
  by_contra hbad
  obtain ⟨E',hn,h⟩ := reduction hs hF hbad
  exact not_slow hn h

end Green411
end
end

-- Dichotomy.Extension
section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

def polynomials (E : Set ℤ) : Submodule ℂ C(T,ℂ) where
  carrier := {f | ∃ s : Finset ℤ, (s : Set ℤ) ⊆ E ∧ ∃ c : ℤ → ℂ, ⇑f = poly s c}
  zero_mem' := ⟨∅,by simp,0,by funext x; simp [poly]⟩; add_mem' := by
    rintro f g ⟨s,hs,c,hc⟩ ⟨t,ht,d,hd⟩
    refine ⟨s ∪ t,by rw [coe_union]; exact Set.union_subset hs ht,
      fun i => (if i ∈ s then c i else 0) + (if i ∈ t then d i else 0),?_⟩
    rw [ContinuousMap.coe_add,hc,hd,extend_poly (subset_union_left (s₂ := t)) c,
      extend_poly (subset_union_right (s₁ := s)) d]
    funext x
    simp [poly,add_mul,sum_add_distrib]
  smul_mem' := by
    rintro a f ⟨s,hs,c,hc⟩
    refine ⟨s,hs,fun i => a * c i,?_⟩
    rw [ContinuousMap.coe_smul,hc]
    funext x
    simp [poly,Finset.mul_sum,mul_assoc]

variable {E : Set ℤ} {v : ℤ → ℂ} {M : ℝ}

lemma poly_sum_bound (v : ℤ → ℂ) (f : polynomials E) :
    Summable fun n => fourierCoeff (f.val : T → ℂ) n * v n := by
  obtain ⟨s,_,c,hc⟩ := f.property
  apply summable_of_ne_finset_zero (s := s)
  intro n hn
  rw [hc,coeff_poly,ite_eq_right hn,zero_mul]

def evaluate (E : Set ℤ) (v : ℤ → ℂ) : polynomials E →ₗ[ℂ] ℂ where
  toFun f := ∑' n, fourierCoeff (f.val : T → ℂ) n * v n
  map_add' f g := by
    change (∑' n, fourierCoeff (⇑(f.val+g.val)) n * v n) = _
    rw [ContinuousMap.coe_add,fourierCoeff.add (int_cont f.val.continuous)
      (int_cont g.val.continuous)]
    simp only [Pi.add_apply,add_mul]
    exact (poly_sum_bound v f).tsum_add (poly_sum_bound v g)
  map_smul' c f := by
    change (∑' n, fourierCoeff (⇑(c • f.val)) n * v n) =
      c * ∑' n, fourierCoeff (f.val : T → ℂ) n * v n
    simp only [ContinuousMap.coe_smul,fourierCoeff.const_smul,smul_eq_mul,mul_assoc,
      tsum_mul_left]

lemma eval_poly (v : ℤ → ℂ) {f : polynomials E} {s : Finset ℤ} {c : ℤ → ℂ}
    (hc : ⇑f.val = poly s c) : evaluate E v f = ∑ n ∈ s, c n * v n := by
  change (∑' n, fourierCoeff (f.val : T → ℂ) n * v n) = _
  rw [tsum_eq_sum (s := s)]
  · exact sum_congr rfl fun n hn => by rw [hc,coeff_poly,ite_eq_left hn]
  · intro n hn
    rw [hc,coeff_poly,ite_eq_right hn,zero_mul]

lemma eval_bound (h : TestBound E v M) (f : polynomials E) : ‖evaluate E v f‖ ≤ M * ‖f‖ := by
  obtain ⟨s,hs,c,hc⟩ := f.property
  rw [eval_poly v hc]
  refine h s hs c ‖f.val‖ (norm_nonneg f.val) ?_
  rw [← hc]
  exact f.val.norm_coe_le_norm

lemma extend_bounded {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p : Submodule ℂ X) (L : p →ₗ[ℂ] ℂ) (hm : 0 ≤ M) (hL : ∀ x, ‖L x‖ ≤ M * ‖x‖) :
    ∃ g : X →ₗ[ℂ] ℂ, (∀ x : p, g x.val = L x) ∧ ∀ x, ‖g x‖ ≤ M * ‖x‖ := by
  obtain ⟨g,hg,hg'⟩ := exists_extension_norm_eq p (L.mkContinuous M hL)
  have hn : ‖g‖ ≤ M := hg'.le.trans (L.mkContinuous_norm_le hm hL)
  exact ⟨g.toLinearMap,hg,g.le_of_opNorm_le hn⟩

lemma TestBound.functional (h : TestBound E v M) (hm : 0 ≤ M) :
    ∃ g : C(T,ℂ) →L[ℂ] ℂ, (∀ n ∈ E, g (fourier n) = v n) ∧
      ∀ f, ‖g f‖ ≤ M * ‖f‖ := by
  obtain ⟨g,hg,hn⟩ := extend_bounded (polynomials E) (evaluate E v) hm (eval_bound h)
  refine ⟨g.mkContinuous M hn,?_,hn⟩
  intro n hn
  have hc : ⇑(fourier n : C(T,ℂ)) = poly {n} (fun _ => 1) := by
    funext x
    simp only [poly,sum_singleton,one_mul]
    rfl
  let f : polynomials E := ⟨fourier n,{n},by simpa,fun _ => 1,hc⟩
  exact (hg f).trans ((eval_poly (f := f) v hc).trans (by simp))

lemma test_functional (g : C(T,ℂ) →L[ℂ] ℂ) (hm : 0 ≤ M)
    (hn : ∀ f, ‖g f‖ ≤ M * ‖f‖) :
    TestBound Set.univ (fun n => g (fourier n)) M := by
  intro s _ c B hB hb
  let f : C(T,ℂ) := ∑ i ∈ s, c i • fourier i
  have he (x : T) : f x = poly s c x := by
    simp only [f,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    rfl
  have hbound : ‖f‖ ≤ B := (f.norm_le hB).mpr fun x => by rw [he]; exact hb x
  have hh := (hn f).trans (mul_le_mul_of_nonneg_left hbound hm)
  simpa only [f,map_sum,map_smul,smul_eq_mul] using hh

theorem TestBound.extend (h : TestBound E v M) (hm : 0 ≤ M) :
    ∃ b : ℤ → ℂ, (∀ n ∈ E, b n = v n) ∧ TestBound Set.univ b M := by
  obtain ⟨g,hg,hn⟩ := h.functional hm
  exact ⟨_,hg,test_functional g hm hn⟩

end Green411
end
end

-- Dichotomy.Riemann
section
noncomputable section
open Finset MeasureTheory Real Filter Topology
open scoped ENNReal
namespace Green411

abbrev LOne := Lp ℂ 1 H

lemma int_LOne (f : LOne) : Integrable f H :=
  memLp_one_iff_integrable.mp (Lp.memLp f)

def spectrum (f : LOne) := fourierCoeff (f : T → ℂ)

lemma spectrum_add (f g : LOne) : spectrum (f+g) = spectrum f + spectrum g := by
  rw [spectrum,fourierCoeff_congr_ae (Lp.coeFn_add f g),
    fourierCoeff.add (int_LOne f) (int_LOne g)]
  rfl

lemma spectrum_scale (f : LOne) (c : ℂ) : spectrum (c • f) = c • spectrum f := by
  rw [spectrum,fourierCoeff_congr_ae (Lp.coeFn_smul c f)]
  funext n
  exact fourierCoeff.const_smul _ _ _

lemma spectrum_sub (f g : LOne) : spectrum (f-g) = spectrum f - spectrum g := by
  rw [eq_sub_iff_add_eq,← spectrum_add,sub_add_cancel]

lemma spectrum_bound (f : LOne) (n : ℤ) : ‖spectrum f n‖ ≤ ‖f‖ := by
  rw [spectrum,int_fourier,L1.norm_eq_integral_norm]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp)

lemma eventual_zeros (g : LOne)
    (hg : g ∈ Submodule.span ℂ (Set.range (@fourierLp 1 _ 1 _))) :
    ∀ᶠ n in cofinite, spectrum g n = 0 := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    filter_upwards [(Set.finite_singleton i).eventually_cofinite_notMem] with n hn
    rw [spectrum,fourierCoeff_congr_ae (coeFn_fourierLp 1 i),
      fourierCoeff_fourier]
    exact Pi.single_eq_of_ne hn _
  | zero =>
    filter_upwards with n
    rw [spectrum,fourierCoeff_congr_ae (Lp.coeFn_zero ℂ 1 H)]
    simp [int_fourier]
  | add f g _ _ hf hg =>
    filter_upwards [hf,hg] with n hn hn'
    rw [spectrum_add,Pi.add_apply,hn,hn',zero_add]
  | smul c f _ hf =>
    filter_upwards [hf] with n hn
    rw [spectrum_scale,Pi.smul_apply,hn,smul_zero]

lemma vanish_LOne (f : LOne) : Tendsto (spectrum f) cofinite (𝓝 0) := by
  have hh : f ∈ closure ((Submodule.span ℂ (Set.range (@fourierLp 1 _ 1 _))) :
      Set LOne) := by
    rw [← Submodule.topologicalClosure_coe,span_fourierLp_closure_eq_top (by simp)]
    exact Submodule.mem_top
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g,hg,h⟩ := Metric.mem_closure_iff.mp hh ε hε
  filter_upwards [eventual_zeros _ hg] with n hn
  rw [dist_zero_right]
  rw [dist_eq_norm] at h
  have h' := (spectrum_bound (f-g) n).trans_lt h
  rwa [spectrum_sub,Pi.sub_apply,hn,sub_zero] at h'

theorem riemann_lebesgue {f : T → ℂ} (hf : Integrable f H) :
    Tendsto (fourierCoeff f) cofinite (𝓝 0) := by
  rw [← fourierCoeff_congr_ae hf.coeFn_toL1]
  exact vanish_LOne _

def transforms (E : Set ℤ) : Set (E → ℂ) :=
  {v | ∃ f : T → ℂ, Integrable f H ∧ ∀ n : E, v n = fourierCoeff f n.val}

def CZero (E : Set ℤ) : Set (E → ℂ) := {v | Tendsto v cofinite (𝓝 0)}

theorem transforms_sub (E : Set ℤ) : transforms E ⊆ CZero E := by
  rintro v ⟨f,hf,h⟩
  have he : v = fourierCoeff f ∘ (Subtype.val : E → ℤ) := funext h
  rw [he]
  exact (riemann_lebesgue hf).comp Subtype.val_injective.tendsto_cofinite

end Green411
end
end

-- Dichotomy.Germ
section
noncomputable section
open Finset MeasureTheory Real Filter Topology
namespace Green411

def ActsNear (E : Set ℤ) (δ : ℝ) (F : ℝ → ℂ) : Prop :=
  ∀ φ ∈ transforms E, (∀ n, (φ n).im = 0) →
    (∃ B : ℝ, 0 ≤ B ∧ B < δ ∧ ∀ n, ‖φ n‖ ≤ B) →
    (fun n => F (φ n).re) ∈ transforms E

lemma correct_finite {E : Set ℤ} {u : ℤ → ℂ} {f : T → ℂ} (hf : Integrable f H)
    (W : Finset ℤ) (h : ∀ n ∈ E, n ∉ W → fourierCoeff f n = u n) :
    ∃ g : T → ℂ, Integrable g H ∧ ∀ n ∈ E, fourierCoeff g n = u n := by
  let c (n : ℤ) := u n - fourierCoeff f n
  have hp := int_cont (μ := H) (cont_poly W c)
  refine ⟨f+poly W c,hf.add hp,?_⟩
  intro n hn
  rw [fourierCoeff.add hf hp,Pi.add_apply,coeff_poly]
  by_cases hw : n ∈ W
  · rw [ite_eq_left hw]
    unfold c
    ring
  · rw [ite_eq_right hw,add_zero,h n hn hw]

theorem ActsNear.global {E : Set ℤ} {F : ℝ → ℂ} {δ : ℝ} (hop : ActsNear E δ F)
    (hd : 0 < δ) : Operates E F := by
  intro u hu
  obtain ⟨f,hf,h⟩ := hu
  have hs := (Metric.tendsto_nhds.mp (riemann_lebesgue hf)) (δ/2) (by positivity)
  let W := (eventually_cofinite.mp hs).toFinset
  let v (n : ℤ) := if n ∈ W then (0:ℂ) else (u n:ℂ)
  obtain ⟨g,hg,hg'⟩ := correct_finite (E := E) (u := v) hf W (fun n hn hw => by
    simp [v,hw,h n hn])
  let φ (n : E) := v n
  have hφ : φ ∈ transforms E := ⟨g,hg,fun n => (hg' n n.property).symm⟩
  have hre (n : E) : (φ n).im = 0 := by unfold φ v; split <;> simp
  have hnorm (n : E) : ‖φ n‖ ≤ δ/2 := by
    by_cases hw : n.val ∈ W
    · simp [φ,v,hw]; positivity
    · have hh : dist (fourierCoeff f n.val) 0 < δ/2 := by
        by_contra hb
        exact hw ((Set.Finite.mem_toFinset _).mpr hb)
      rw [dist_zero_right,h _ n.property] at hh
      simpa only [φ,v,ite_eq_right hw] using hh.le
  obtain ⟨k,hk,hk'⟩ := hop φ hφ hre ⟨δ/2,by positivity,by linarith,hnorm⟩
  apply correct_finite hk W
  intro n hn hw
  have he := hk' ⟨n,hn⟩
  simpa [φ,v,hw] using he.symm

end Green411
end
end

-- Dichotomy.Interpolate
section
noncomputable section
open Finset MeasureTheory Real Filter Topology
namespace Green411

variable {E : Set ℤ} {v : ℤ → ℂ} {M : ℝ}

theorem finite_data (hv : TestBound E v M) (hm : 0 ≤ M) (W : Finset ℤ)
    (hf : ∀ i ∈ E, i ∉ W → v i = 0) :
    ∃ f : T → ℂ, Continuous f ∧ (∫ x, ‖f x‖ ∂H) ≤ 2*M ∧
      ∀ n ∈ E, fourierCoeff f n = v n := by
  obtain ⟨b,hb,hb'⟩ := hv.extend hm
  obtain ⟨N,hN⟩ := subset_box W
  let Z := box N ×ˢ box (2*N)
  let d (z : ℤ × ℤ) := z.1-z.2
  let f (x : T) := ((box N).card : ℂ)⁻¹ * trig Z d (fun z => b (d z)) x
  have hc : Continuous f := by unfold f; have fPrTrig := @cont_trig; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop
  refine ⟨f,hc,?_,?_⟩
  · have he := hb'.integral Z d (fun _ => 1)
    simp only [one_mul] at he
    have hu := he.trans (mul_le_mul_of_nonneg_left (raw_pair_bound N) hm)
    simp only [f,norm_mul,norm_inv,Complex.norm_natCast,integral_const_mul]
    have hcard : (0:ℝ) < (box N).card := by rw [box_card]; positivity
    apply (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hcard.le)).trans
    exact le_of_eq (by field_simp)
  intro n hn
  have he (z : ℤ × ℤ) : (if d z = n then b (d z) else 0) =
      if d z = n then v n else 0 := by split <;> simp_all only [hb n hn]
  unfold f
  rw [fourierCoeff.const_mul,coeff_trig]
  simp_rw [he]
  by_cases hw : n ∈ W
  · have hh (i : ℤ) (hi : i ∈ box N) :
        (∑ j ∈ box (2*N), if d (i,j) = n then v n else 0) = v n := by
      have hh := hN hw
      have hk : i-n ∈ box (2*N) := by
        simp only [box,mem_Icc] at *
        omega
      have he (j : ℤ) : d (i,j) = n ↔ j = i-n := by unfold d; dsimp; omega
      simp [he,hk]
    rw [show Z = _ from rfl,sum_product]
    rw [sum_congr (s₂ := box N) (g := fun _ => v n) rfl hh,sum_const,nsmul_eq_mul,
      inv_mul_cancel_left₀]
    rw [box_card]
    exact_mod_cast (by omega : 2*N+1 ≠ 0)
  · simp [hf n hn hw]

lemma Sid.test_bounded (h : Sid E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℤ → ℂ) (B : ℝ), 0 ≤ B → (∀ n ∈ E, ‖v n‖ ≤ B) →
    TestBound E v (C*B) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro v B hb hv s hs c b _ hh
  obtain ⟨x,hx⟩ := h s hs c
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ s, ‖c i‖ * B := sum_le_sum (fun i hi => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hv i (hs hi)) (norm_nonneg _))
    _ = (∑ i ∈ s, ‖c i‖) * B := (sum_mul _ _ _).symm
    _ ≤ C*b * B := mul_le_mul_of_nonneg_right
      (hx.trans (mul_le_mul_of_nonneg_left (hh x) hC.le)) hb
    _ = _ := by ring

lemma Sid.finite_interp (h : Sid E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℤ → ℂ) (B : ℝ), 0 ≤ B → (∀ n ∈ E, ‖v n‖ ≤ B) →
    ∀ W : Finset ℤ, (∀ n ∈ E, n ∉ W → v n = 0) →
      ∃ f : T → ℂ, Continuous f ∧ (∫ x, ‖f x‖ ∂H) ≤ C*B ∧
        ∀ n ∈ E, fourierCoeff f n = v n := by
  obtain ⟨C,hC,h'⟩ := h.test_bounded
  refine ⟨2*C,by positivity,?_⟩
  intro v B hb hv W hW
  rw [mul_assoc]
  exact finite_data (h' _ _ hb hv) (by positivity) W hW

end Green411
end
end

-- Dichotomy.CZero
section
noncomputable section
open Finset MeasureTheory Real Filter Topology
namespace Green411

def cut (i : ℕ) (z : ℂ) := if (1/2:ℝ)^i ≤ ‖z‖ then z else 0
def layer (i : ℕ) (z : ℂ) := cut (i+1) z - cut i z

lemma layer_small {i : ℕ} {z : ℂ} (h : ‖z‖ < (1/2:ℝ)^(i+1)) : layer i z = 0 := by
  have hh : ‖z‖ < (1/2:ℝ)^i :=
    h.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ i))
  rw [layer,cut,cut,ite_eq_right (not_le.mpr h),ite_eq_right (not_le.mpr hh),sub_zero]

lemma layer_bound (i : ℕ) (z : ℂ) : ‖layer i z‖ ≤ (1/2:ℝ)^i := by
  rcases le_or_gt ((1/2:ℝ)^i) ‖z‖ with h|h
  · have hh : (1/2:ℝ)^(i+1) ≤ ‖z‖ :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ i)).trans h
    rw [layer,cut,cut,ite_eq_left hh,ite_eq_left h,sub_self,norm_zero]
    positivity
  · unfold layer cut
    rw [ite_eq_right (not_le.mpr h),sub_zero]
    split <;> first | exact h.le | rw [norm_zero]; positivity

lemma sum_layer (z : ℂ) : ∑' i, layer i z = z - cut 0 z := by
  by_cases hz : z = 0
  · simp [hz,layer,cut]
  have hp := norm_pos_iff.mpr hz
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hp))
  have hh (i : ℕ) (hi : N ≤ i) : cut i z = z := ite_eq_left (hN i hi).le
  rw [tsum_eq_sum (s := range N)]
  · unfold layer
    rw [sum_range_sub (fun i => cut i z),hh N le_rfl]
  · intro i hi
    have hu := not_lt.mp (mt mem_range.mpr hi)
    rw [layer,hh _ (hu.trans (Nat.le_succ _)),hh _ hu,sub_self]

theorem Sid.czero {E : Set ℤ} (hs : Sid E) : transforms E = CZero E := by
  classical
  refine Set.Subset.antisymm (transforms_sub E) ?_
  intro φ hφ
  let v : ℤ → ℂ := Function.extend (Subtype.val : E → ℤ) φ 0
  have he (n : E) : v n = φ n := Subtype.val_injective.extend_apply _ _ _
  have hcut (i : ℕ) : ∃ W : Finset ℤ, ∀ n ∈ E, n ∉ W → ‖v n‖ < (1/2:ℝ)^i := by
    have ht : Tendsto φ cofinite (𝓝 0) := hφ
    have hh := eventually_cofinite.mp (Metric.tendsto_nhds.mp ht _ (by positivity :
      (0:ℝ) < (1/2:ℝ)^i))
    refine ⟨hh.toFinset.image Subtype.val,?_⟩
    intro n hn hw
    by_contra hb
    apply hw
    refine mem_image.mpr ⟨⟨n,hn⟩,hh.mem_toFinset.mpr ?_,rfl⟩
    change ¬ dist (φ ⟨n,hn⟩) 0 < _
    rw [dist_zero_right,← he]
    exact hb
  obtain ⟨C,hC,h⟩ := hs.finite_interp
  have hh (i : ℕ) : ∃ f : T → ℂ, Continuous f ∧ (∫ x, ‖f x‖ ∂H) ≤ C * (1/2:ℝ)^i ∧
      ∀ n ∈ E, fourierCoeff f n = layer i (v n) := by
    obtain ⟨W,hW⟩ := hcut (i+1)
    exact h (fun n => layer i (v n)) _ (by positivity) (fun _ _ => layer_bound i _)
      W (fun n hn hw => layer_small (hW n hn hw))
  choose f hf hnorm hcoeff using hh
  have summ : Summable (fun i => ∫ x, ‖f i x‖ ∂H) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      hnorm (summable_geometric_two.mul_left C)
  obtain ⟨g,hg,hg'⟩ := sum_represent f hf summ
  obtain ⟨W,hW⟩ := hcut 0
  have hc (n : ℤ) (hn : n ∈ E) (hw : n ∉ W) : fourierCoeff g n = v n := by
    rw [hg']
    have hv (i : ℕ) := hcoeff i n hn
    simp_rw [hv,sum_layer]
    rw [cut,ite_eq_right (not_le.mpr (hW n hn hw)),sub_zero]
  obtain ⟨G,hG,hG'⟩ := correct_finite hg W hc
  exact ⟨G,hG,fun n => (he n).symm.trans (hG' n n.property).symm⟩

end Green411
end
end

-- Dichotomy.Exact
section
noncomputable section
open Finset MeasureTheory Real Filter Topology
namespace Green411

def OnlyAnalytic (E : Set ℤ) := ∀ δ : ℝ, 0 < δ → ∀ F, ActsNear E δ F → AnalyticAt ℝ F 0

def Acts (E : Set ℤ) (F : ℝ → ℂ) : Prop :=
  ∀ φ ∈ transforms E, (∀ n, (φ n).im = 0) → (fun n => F (φ n).re) ∈ transforms E

lemma acts_abs {E : Set ℤ} (h : transforms E = CZero E) : Acts E (fun x => ((|x|:ℝ):ℂ)) := by
  intro φ hφ _
  rw [h] at hφ ⊢
  have ht : Tendsto φ cofinite (𝓝 0) := hφ
  have hc : Continuous (fun z : ℂ => ((|z.re|:ℝ):ℂ)) := by fun_prop
  simpa only [CZero,Set.mem_ofPred,Function.comp_def,Complex.zero_re,abs_zero,Complex.ofReal_zero]
    using (hc.tendsto 0).comp ht

lemma nonanalytic_abs : ¬AnalyticAt ℝ (fun x : ℝ => ((|x|:ℝ):ℂ)) 0 := by
  intro h
  exact not_differentiableAt_abs_zero (Complex.reCLM.differentiableAt.comp 0 h.differentiableAt)

lemma exclusive {E : Set ℤ} (h : transforms E = CZero E) : ¬OnlyAnalytic E := by
  intro he
  exact nonanalytic_abs (he 1 one_pos _ (fun φ hφ hr _ => acts_abs h φ hφ hr))

theorem exact_local (E : Set ℤ) : transforms E = CZero E ∨ OnlyAnalytic E := by
  rcases dichotomy E with h|h
  · exact Or.inl h.czero
  · exact Or.inr fun _ hd _ hop => h _ (hop.global hd)

theorem exact_global (E : Set ℤ) : transforms E = CZero E ∨
    ∀ F, Acts E F → AnalyticAt ℝ F 0 := by
  rcases exact_local E with h|h
  · exact Or.inl h
  · exact Or.inr fun F hop => h 1 one_pos F (fun φ hφ hr _ => hop φ hφ hr)

theorem sid_iff_czero (E : Set ℤ) : Sid E ↔ transforms E = CZero E := by
  refine ⟨Sid.czero,?_⟩
  intro h
  rcases dichotomy E with hs|ha
  · exact hs
  · exact (exclusive h (fun _ hd _ hop => ha _ (hop.global hd))).elim

theorem iff_not_analytic (E : Set ℤ) : transforms E = CZero E ↔ ¬OnlyAnalytic E := by
  exact ⟨exclusive,fun h => (exact_local E).resolve_right h⟩

end Green411
end
end

