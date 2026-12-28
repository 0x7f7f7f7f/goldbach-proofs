import Conjectures.BenGreen.AnalyticityDichotomy.Block03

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

-- Dichotomy.Quadratic
section
noncomputable section
open Finset MeasureTheory Real Filter Topology
open scoped ComplexConjugate BigOperators
namespace Green411

def quad (z : ℂ) := 1 + z + z^2/2

lemma TestBound.tail3 {E : Set ℤ} {v : ℤ → ℂ} {M : ℝ} (h : TestBound E v M)
    (hm : 0 ≤ M) (hm' : M ≤ 1) :
    TestBound E (fun n => Complex.exp (v n) - quad (v n)) (M^3) := by
  let c (n : ℕ) (z : ℂ) := z^n / n.factorial
  let d (n : ℕ) := M^n / (n.factorial:ℝ)
  have he (k : ℕ) : TestBound E (fun i => c k (v i)) (d k) := by
    simpa [c,d,div_eq_mul_inv,mul_comm] using (h.pow hm k).scaled (k.factorial:ℂ)⁻¹
  have hh (n : ℤ) : HasSum (fun j => c (j+3) (v n)) (Complex.exp (v n) - quad (v n)) := by
    have hh := (hasSum_nat_add_iff' 3).mpr (NormedSpace.expSeries_div_hasSum_exp (v n))
    rw [← Complex.exp_eq_exp_ℂ] at hh
    simpa [c,quad,sum_range_succ,Nat.factorial] using hh
  have hr : HasSum (fun j => d (j+3)) (exp M - ∑ j ∈ range 3, d j) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (hasSum_nat_add_iff' 3).mpr (NormedSpace.expSeries_div_hasSum_exp M)
  have hu : exp M - (∑ j ∈ range 3, d j) ≤ M^3 := by
    have hh := Real.exp_bound' hm hm' (by norm_num : 0 < 3)
    change exp M ≤ ∑ j ∈ range 3, d j + _ at hh
    norm_num [Nat.factorial] at hh
    linarith only [hh,pow_nonneg hm 3]
  refine TestBound.mono ?_ hu
  exact TestBound.limit (l := atTop) (v' := fun k i => ∑ j ∈ range k, c (j+3) (v i))
    (M' := fun k => ∑ j ∈ range k, d (j+3))
    (fun k => TestBound.fin_sum _ fun j _ => he (j+3))
    (fun n => (hh n).tendsto_sum_nat) hr.tendsto_sum_nat

lemma TestBound.invert {v : ℤ → ℂ} {M : ℝ} (h : TestBound Set.univ v M)
    (hm : 0 ≤ M) (hm' : M < 1) :
    TestBound Set.univ (fun n => (1 - v n)⁻¹) (1-M)⁻¹ := by
  apply TestBound.limit (l := atTop) (v' := fun k n => ∑ j ∈ range k, v n ^ j)
    (M' := fun k => ∑ j ∈ range k, M^j)
  · exact fun _ => TestBound.fin_sum _ fun j _ => h.pow hm j
  · intro n
    exact (hasSum_geometric_of_norm_lt_one
      (lt_of_le_of_lt (h.pointwise (Set.mem_univ n)) hm')).tendsto_sum_nat
  · exact (hasSum_geometric_of_lt_one hm hm').tendsto_sum_nat

def η : ℝ := 1 / 1000000000000
def γ₀ : ℝ := η^2 / 10000
def loss : ℝ := 2 * γ₀
def mainWt : ℝ := 1 - η^2/4
def sideWt : ℝ := η + η^2/4
def rot (x : ℝ) : ℂ := quad ((η:ℂ)*Complex.I*x)

lemma η_pos : 0 < η := by norm_num [η]
lemma η_le : η ≤ 1 := by norm_num [η]
lemma γ₀_pos : 0 < γ₀ := by norm_num [γ₀,η]
lemma loss_pos : 0 < loss := by norm_num [loss,γ₀,η]
lemma main_pos : 0 < mainWt := by norm_num [mainWt,η]
lemma side_pos : 0 < sideWt := by norm_num [sideWt,η]
lemma side_le_main : sideWt ≤ mainWt := by norm_num [sideWt,mainWt,η]
lemma main_lt : mainWt < 1 := by norm_num [mainWt,η]

def Recover (m : ℕ) (v : ℤ → ℂ) : Prop :=
  ∃ (u : ℤ → ℝ) (e : ℤ → ℂ), RealTest u m ∧ TestBound Set.univ e (exp (γ₀*m)) ∧
    ∀ n, v n * (phase (u n) * e n) = 1

lemma recover_zero : Recover 0 (fun _ => 1) := by
  refine ⟨fun _ => 0,fun _ => 1,?_,?_,?_⟩
  · simpa [RealTest] using TestBound.zero Set.univ
  · simpa using TestBound.one Set.univ
  · simp

lemma recover_rot {w : ℤ → ℝ} (hw : RealTest w 1) : Recover 1 (fun n => rot (w n)) := by
  let z (n : ℤ) := (η:ℂ)*Complex.I*w n
  let u (n : ℤ) := -η*w n
  have hz : TestBound Set.univ z η := by
    simpa only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos η_pos,
      mul_one] using TestBound.scaled hw ((η:ℂ) * Complex.I)
  have hn : TestBound Set.univ (fun n => - z n) η := by
    simpa using hz.scaled (-1)
  have hu : RealTest u 1 := TestBound.mono (hw.scale (-η)) (by
    rw [abs_neg,abs_of_pos η_pos,mul_one]; exact η_le)
  let r (n : ℤ) := (Complex.exp (z n) - quad (z n)) * Complex.exp (-z n)
  have hr : TestBound Set.univ r (3*η^3) := by
    have ht := hz.tail3 η_pos.le η_le
    refine (ht.mul (hn.exponential η_pos.le) (pow_nonneg η_pos.le _)).mono ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((exp_le_exp.mpr η_le).trans (by linarith [exp_one_lt_d9])) (pow_nonneg η_pos.le _)
  have hm : 3*η^3 < 1 := by norm_num [η]
  have hi := hr.invert (by have := η_pos; positivity) hm
  refine ⟨u,fun n => (1-r n)⁻¹,?_,?_,?_⟩
  · simpa using hu
  · apply hi.mono
    refine le_trans ?_ (add_one_le_exp _)
    norm_num [γ₀,η]
  · intro n
    have hne : 1 - r n ≠ 0 := sub_ne_zero.mpr fun e => by
      have hh := (hr.pointwise (Set.mem_univ n)).trans_lt hm
      rw [←e,norm_one] at hh
      exact lt_irrefl _ hh
    have he : phase (u n) = Complex.exp (-z n) := by
      unfold phase u z
      push_cast
      congr 1
      ring
    rw [← mul_assoc,he,mul_inv_eq_one₀ hne]
    change quad (z n) * Complex.exp (-z n) = 1 - (Complex.exp (z n) - quad (z n))*_
    rw [sub_mul,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
    ring

lemma Recover.mul {m k : ℕ} {v d : ℤ → ℂ} (hv : Recover m v) (hd : Recover k d) :
    Recover (m+k) (fun n => v n * d n) := by
  obtain ⟨u,e,hu,he,h⟩ := hv
  obtain ⟨t,f,ht,hf,h'⟩ := hd
  refine ⟨fun n => u n + t n,fun n => e n * f n,?_,?_,?_⟩
  · simpa [RealTest] using TestBound.add hu ht
  · rw [Nat.cast_add,mul_add,exp_add]
    exact he.mul hf (exp_pos _).le
  · intro n
    rw [phase_add]
    calc
      _ = (v n * (phase (u n) * e n)) * (d n * (phase (t n) * f n)) := by ring
      _ = _ := by rw [h,h',mul_one]

theorem Recover.test {m : ℕ} {E : Set ℤ} {v : ℤ → ℂ} (hv : Recover m v) (hr : Rate E m γ₀) :
    ∃ d : ℤ → ℂ, TestBound E d (exp (loss*m)) ∧ ∀ n, v n * d n = 1 := by
  obtain ⟨u,e,hu,he,h⟩ := hv
  refine ⟨_,?_,h⟩
  rw [loss,two_mul,add_mul,exp_add]
  exact (hr u hu).mul (he.restrict (Set.subset_univ E)) (exp_pos _).le

end Green411
end
end

-- Dichotomy.Dense
section
noncomputable section
open Finset Sidon.Arithmetic Real
namespace Green411

def dim (s : Finset ℤ) := log (sums s).card

lemma zero_in_sums (s : Finset ℤ) : 0 ∈ sums s :=
  mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),sum_empty⟩

lemma mem_sums {s : Finset ℤ} {n : ℤ} (hn : n ∈ s) : n ∈ sums s :=
  mem_image.mpr ⟨{n},mem_powerset.mpr (singleton_subset_iff.mpr hn),sum_singleton _ _⟩

lemma sums_pos (s : Finset ℤ) : (0 : ℝ) < (sums s).card := by
  exact_mod_cast (Finset.card_pos.mpr ⟨_,zero_in_sums s⟩)

lemma exp_dim (s : Finset ℤ) : exp (dim s) = (sums s).card := exp_log (sums_pos _)

lemma dim_nonneg (s : Finset ℤ) : 0 ≤ dim s := by
  apply log_nonneg
  exact_mod_cast (Finset.card_pos.mpr ⟨_,zero_in_sums s⟩)

lemma dim_lb {s : Finset ℤ} (hs : s.Nonempty) (hz : 0 ∉ s) : 1/2 ≤ dim s := by
  obtain ⟨n,hn⟩ := hs
  have hn' : n ≠ 0 := by intro e; exact hz (e ▸ hn)
  have he : ({n,0} : Finset ℤ) ⊆ sums s := by
    exact insert_subset (mem_sums hn) (singleton_subset_iff.mpr (zero_in_sums s))
  have h2 : (2:ℝ) ≤ (sums s).card := by
    have hh := card_le_card he
    rw [card_insert_of_notMem (by simpa using hn'),card_singleton] at hh
    exact_mod_cast hh
  exact le_trans (by linarith [log_two_gt_d9]) (log_le_log (by norm_num) h2)

def slope (R : ℝ) := 2 * log (4*R)

lemma slope_pos {R : ℝ} (hR : 1 ≤ R) : 0 < slope R :=
  mul_pos (by norm_num) (log_pos (by linarith))

lemma large_diss {R : ℝ} (hR : 1 ≤ R) {s : Finset ℤ} (h : (s.card:ℝ) ≤ R * dim s) :
    ∃ Q ⊆ s, AddDissociated (Q : Set ℤ) ∧ (s.card:ℝ) ≤ 2*R * slope R * Q.card := by
  classical
  let D := s.powerset.filter fun Q : Finset ℤ => AddDissociated (Q : Set ℤ)
  obtain ⟨Q,hq,hmax⟩ := D.exists_max_image Finset.card (by exact ⟨∅,by simp [D]⟩)
  have hm (B : Finset ℤ) (hB : B ⊆ s) (hd : AddDissociated (B : Set ℤ)) : B.card ≤ Q.card :=
    hmax B (mem_filter.mpr ⟨mem_powerset.mpr hB,hd⟩)
  have hR0 : 0 < R := by linarith
  have ht : exp (-(slope R)) ≤ ((4*R)⁻¹)^2 := by
    rw [exp_neg,slope,two_mul,exp_add,exp_log (by positivity),inv_pow,sq]
  have hb : dim s ≤ 2*(4*R)⁻¹*s.card + Q.card*slope R :=
    (log_le_iff_le_exp (sums_pos s)).mpr (sums_bound (by positivity) (slope_pos hR) ht hm)
  obtain ⟨hsub,hd⟩ := mem_filter.mp hq
  refine ⟨Q,mem_powerset.mp hsub,hd,?_⟩
  have he : R * (2*(4*R)⁻¹*s.card) = (s.card:ℝ)/2 := by field_simp; ring
  linarith only [mul_le_mul_of_nonneg_left hb hR0.le,h,he]

structure Dense (E : Set ℤ) (R : ℝ) (P : Finset ℤ) : Prop where
  sub : (P : Set ℤ) ⊆ E
  nz : 0 ∉ P
  ne : P.Nonempty
  large : R * dim P ≤ P.card
  minimal : ∀ U ⊂ P, (U.card:ℝ) ≤ R * dim U

theorem exists_dense {E : Set ℤ} (hE : ¬Sid E) {R : ℝ} (hR : 1 ≤ R) :
    ∃ P, Dense E R P := by
  have hR0 : 0 < R := by linarith
  have hp := slope_pos hR
  have hex : ∃ s : Finset ℤ, (s : Set ℤ) ⊆ E \ {0} ∧ R * dim s < s.card := by
    by_contra! h
    apply hE
    apply sid_of_density (δ := (2*R*slope R)⁻¹) (by positivity)
    intro s hs
    obtain ⟨Q,hq,hd,hb⟩ := large_diss hR (h s hs)
    exact ⟨Q,hq,hd,(inv_mul_le_iff₀ (by positivity)).mpr hb⟩
  obtain ⟨s,hs,h⟩ := hex
  let D := s.powerset.filter fun u => R * dim u < u.card
  obtain ⟨P,hP,hmin⟩ := D.exists_min_image Finset.card
    ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),h⟩⟩
  obtain ⟨hsub,hbig⟩ := mem_filter.mp hP
  have hs' : (P : Set ℤ) ⊆ E \ {0} := (show (P : Set ℤ) ⊆ s from mem_powerset.mp hsub).trans hs
  have hn : P.Nonempty := by
    have hh := lt_of_le_of_lt (mul_nonneg hR0.le (dim_nonneg P)) hbig
    exact card_pos.mp (by exact_mod_cast hh)
  refine ⟨P,fun x hx => (hs' hx).1,fun hz => (hs' hz).2 rfl,hn,hbig.le,?_⟩
  intro U hU
  by_contra! hf
  exact (card_lt_card hU).not_ge (hmin U (mem_filter.mpr
    ⟨mem_powerset.mpr (hU.1.trans (mem_powerset.mp hsub)),hf⟩))

lemma dim_mono {s t : Finset ℤ} (h : s ⊆ t) : dim s ≤ dim t :=
  log_le_log (sums_pos _) (Nat.cast_le.mpr (card_le_card (image_mono _ (powerset_mono.mpr h))))

lemma Dense.extract {E : Set ℤ} {R : ℝ} {P U : Finset ℤ} (hP : Dense E R P) (hR : 2 ≤ R)
    (hu : U ⊆ P) {b : ℝ} (hb : 1 ≤ b) (h : (P.card:ℝ) ≤ b * U.card) :
    ∃ Q ⊆ U, AddDissociated (Q : Set ℤ) ∧ dim P ≤ 4 * b * slope (2*R) * Q.card := by
  have hr : 0 < R := by linarith
  have hn : (U.card:ℝ) ≤ (2*R) * dim U := by
    rcases eq_or_ne U P with rfl|hne
    · obtain ⟨x,hx⟩ := hP.ne
      have hh := (hP.minimal _ (erase_ssubset hx)).trans
        (mul_le_mul_of_nonneg_left (dim_mono (erase_subset x U)) hr.le)
      have hd : 1 ≤ R * dim U := by nlinarith [dim_lb hP.ne hP.nz]
      have he : (U.card:ℝ) = (U.erase x).card + 1 := by
        exact_mod_cast (card_erase_add_one hx).symm
      linarith only [hh, hd, he]
    · have hsmall := hP.minimal U (Finset.ssubset_iff_subset_ne.mpr ⟨hu,hne⟩)
      linarith only [hsmall,Nat.cast_nonneg (α := ℝ) U.card]
  obtain ⟨Q,hq,hq',hq''⟩ := large_diss (by linarith : 1 ≤ 2*R) hn
  refine ⟨Q,hq,hq',?_⟩
  apply le_of_mul_le_mul_left _ hr
  linarith only [hP.large,h,mul_le_mul_of_nonneg_left hq'' (by linarith : 0 ≤ b)]

end Green411
end
end

-- Dichotomy.Kernel
section
noncomputable section
open Finset MeasureTheory Real Sidon.Arithmetic
open scoped ComplexConjugate BigOperators
namespace Green411

def overlaps (s : Finset ℤ) (n : ℤ) := s.filter (fun a => a+n ∈ s)

lemma raw_corr (s : Finset ℤ) (n : ℤ) :
    (∫ x, ((‖raw s x‖^2 : ℝ) : ℂ) * χ n x ∂H) = ((overlaps s n).card : ℂ) := by
  have he (x : T) : ((‖raw s x‖^2 : ℝ) : ℂ) * χ n x =
      ∑ a ∈ s, ∑ b ∈ s, χ (a+n) x * conj (χ b x) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_right_comm]
    simp only [raw, map_sum, χ_add, Finset.sum_mul, Finset.mul_sum]
    exact sum_comm
  simp_rw [he]
  rw [integral_finsetSum _ (fun _ _ => int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop))]
  have hh (a : ℤ) :
      (∫ x, ∑ b ∈ s, χ (a+n) x * conj (χ b x) ∂H) = if a+n ∈ s then 1 else 0 := by
    rw [integral_finsetSum _ (fun _ _ => int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop))]
    simp [orthog]
  simp [hh,overlaps]

lemma overlaps_sums {P : Finset ℤ} {n : ℤ} (hn : n ∈ P) :
    (sums P).card ≤ 2*(overlaps (sums P) n).card := by
  let S := overlaps (sums P) n
  have hs : sums P ⊆ S ∪ S.image (· + n) := by
    intro x hx
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
    have h := mem_powerset.mp hA
    by_cases ha : n ∈ A
    · have h' : (∑ i ∈ A.erase n, i) ∈ S := by
        apply mem_filter.mpr
        exact ⟨mem_image.mpr ⟨A.erase n, mem_powerset.mpr ((erase_subset _ _).trans h), rfl⟩,
          mem_image.mpr ⟨A,hA,(sum_erase_add _ _ ha).symm⟩⟩
      exact mem_union_right _ (mem_image.mpr ⟨_,h',sum_erase_add _ _ ha⟩)
    · apply mem_union_left
      apply mem_filter.mpr
      refine ⟨mem_image.mpr ⟨A,hA,rfl⟩,mem_image.mpr ⟨insert n A,mem_powerset.mpr
        (insert_subset hn h),?_⟩⟩
      rw [sum_insert ha,add_comm]
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm))

def kernel (P : Finset ℤ) : Law where
  f x := ‖raw (sums P) x‖^2 / (sums P).card
  cont := by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop
  nn := fun x => by positivity
  mass := by rw [integral_div, raw_square,div_self (sums_pos P).ne']

lemma kernel_bound (P : Finset ℤ) (x : T) : (kernel P).f x ≤ exp (dim P) := by
  rw [exp_dim]
  unfold kernel
  simp only
  rw [div_le_iff₀ (sums_pos P), ← sq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [raw, norm_χ, sum_const, nsmul_eq_mul, mul_one] using
    (norm_sum_le (sums P) (fun n => χ n x))

lemma kernel_cf (P : Finset ℤ) (n : ℤ) :
    (kernel P).cf n = (((overlaps (sums P) n).card / ((sums P).card : ℝ) : ℝ) : ℂ) := by
  simp only [Law.cf,kernel,Complex.ofReal_div,div_mul_eq_mul_div,integral_div,raw_corr,
    Complex.ofReal_natCast]

lemma kernel_real {P : Finset ℤ} {n : ℤ} (hn : n ∈ P) : 1/2 ≤ ((kernel P).cf n).re := by
  rw [kernel_cf, Complex.ofReal_re, le_div_iff₀ (sums_pos P)]
  have he : ((sums P).card:ℝ) ≤ 2 * (overlaps (sums P) n).card := by
    exact_mod_cast overlaps_sums hn
  linarith

def rotor : Law where
  f x := 1 + cosi 1 x
  cont := by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop
  nn x := by linarith [neg_le_cosi 1 x]
  mass := by rw [integral_add (integrable_const _) (int_cont (cont_cosi 1)),
    int_cosi (by decide : (1:ℤ) ≠ 0)]; simp

lemma rotor_bound (x : T) : rotor.f x ≤ 2 := by
  change 1 + cosi 1 x ≤ 2
  linarith [cosi_le 1 x]

lemma rotor_cf : rotor.cf 1 = 1/2 := by
  have he (x : T) : (rotor.f x : ℂ) * χ 1 x = χ 1 x + (χ 2 x + 1) / 2 := by
    change ((1 + (χ 1 x).re : ℝ) : ℂ) * χ 1 x = _
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.re_eq_add_conj,
      show χ 2 x = χ 1 x * χ 1 x from χ_add 1 1 x]
    linear_combination (norm := ring) (1/2 : ℂ) * conj_χ 1 x
  unfold Law.cf
  simp_rw [he]
  rw [integral_add (int_cont (cont_χ _)) (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop)),integral_div,
    integral_add (int_cont (cont_χ _)) (integrable_const _)]
  norm_num [int_char]

end Green411
end
end

-- Dichotomy.Moments
section
noncomputable section
open Finset MeasureTheory Real Filter Topology
open scoped ComplexConjugate BigOperators
namespace Green411

lemma int_exp_series {f : T → ℝ} (hf : Continuous f) :
    HasSum (fun k : ℕ => (∫ x, f x ^ k ∂H) / k.factorial) (∫ x, exp (f x) ∂H) := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.norm.continuousOn
  let g (k : ℕ) (x : T) := f x ^ k / (k.factorial:ℝ)
  have he (x : T) : ∑' k, g k x = exp (f x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (f x)).tsum_eq
  have hc (k : ℕ) : Continuous (g k) := by unfold g; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop
  have hg : Summable (fun k => ∫ x, ‖g k x‖ ∂H) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      ?_ (NormedSpace.expSeries_div_hasSum_exp ‖f y‖).summable
    intro k
    apply avg_le_of_le (hc k).norm
    intro x
    simp only [g,norm_div,norm_pow,Real.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hy (Set.mem_univ _)) _)
      (Nat.cast_nonneg _)
  have hh := hasSum_integral_of_summable_integral_norm (fun k => int_cont (hc k)) hg
  simp_rw [he] at hh
  simpa only [g,integral_div] using hh

def angular (P : Finset ℤ) (w : ℤ → ℝ) (r y : T) :=
  ∑ n ∈ P, w n * (χ n y * χ 1 r).re

lemma cont_angular (P : Finset ℤ) (w : ℤ → ℝ) (r : T) :
    Continuous (angular P w r) := continuous_finsetSum _ fun _ _ => by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; fun_prop

def powerInt (P : Finset ℤ) (w : ℤ → ℝ) (r : T) (k : ℕ) (i : ℤ) :=
  ∫ y, χ i y * (angular P w r y : ℂ)^k ∂H

lemma powerInt_succ (P : Finset ℤ) (w : ℤ → ℝ) (r : T) (k : ℕ) (i : ℤ) :
    powerInt P w r (k+1) i = ∑ n ∈ P, (w n / 2 : ℂ) *
      (χ 1 r * powerInt P w r k (i+n) + conj (χ 1 r) * powerInt P w r k (i-n)) := by
  let g (j : ℤ) (y : T) := χ j y * (angular P w r y : ℂ)^k
  have he (y : T) : χ i y * (angular P w r y : ℂ)^(k+1) =
      ∑ n ∈ P, (w n / 2 : ℂ) * (χ 1 r * g (i+n) y + conj (χ 1 r) * g (i-n) y) := by
    rw [pow_succ,← mul_assoc]
    change g i y * ((∑ n ∈ P, w n * (χ n y * χ 1 r).re : ℝ) : ℂ) = _
    rw [Complex.ofReal_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    rw [Complex.ofReal_mul,Complex.re_eq_add_conj,map_mul]
    unfold g
    rw [χ_add,χ_sub]
    ring
  have hc (j : ℤ) : Continuous (g j) := by unfold g; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrangular := cont_angular; fun_prop
  unfold powerInt
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrangular := cont_angular; fun_prop))]
  apply sum_congr rfl
  intro n _
  rw [integral_const_mul,integral_add (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrangular := cont_angular; fun_prop)) (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrangular := cont_angular; fun_prop)),
    integral_const_mul,integral_const_mul]

lemma powerInt_le {P : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ n ∈ P, 0 ≤ w n)
    (r : T) (k : ℕ) (i : ℤ) :
    ‖powerInt P w r k i‖ ≤ (powerInt P w 0 k i).re := by
  induction k generalizing i with
  | zero =>
    simp [powerInt,int_char]
    split <;> simp
  | succ k ih =>
    rw [powerInt_succ,powerInt_succ,Complex.re_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro n hn
    rw [norm_mul, norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw n hn),
      Complex.norm_ofNat,χ_at_zero,map_one,one_mul,one_mul,Complex.mul_re]
    norm_num
    apply mul_le_mul_of_nonneg_left _ (by have := hw n hn; positivity)
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_conj,norm_χ,one_mul,one_mul]
    exact add_le_add (ih _) (ih _)

lemma angular_int_le {P : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ n ∈ P, 0 ≤ w n) (r : T) :
    (∫ y, exp (angular P w r y) ∂H) ≤ ∫ y, exp (angular P w 0 y) ∂H := by
  refine hasSum_le ?_ (int_exp_series (cont_angular P w r)) (int_exp_series (cont_angular P w 0))
  intro k
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hh := powerInt_le hw r k 0
  simp only [powerInt,χ_zero,one_mul,← Complex.ofReal_pow,integral_complex_ofReal,
    Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

def field (P : Finset ℤ) (w : ℤ → ℝ) (y : T) := ∑ n ∈ P, w n * cosi n y
lemma cont_field (P : Finset ℤ) (w : ℤ → ℝ) :
    Continuous (field P w) := continuous_finsetSum _ fun _ _ => by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrangular := cont_angular; fun_prop

def part (P : Finset ℤ) (w : ℤ → ℝ) (t : ℝ) :=
  ∫ y, exp (t * field P w y) ∂H

lemma part_pos (P : Finset ℤ) (w : ℤ → ℝ) (t : ℝ) : 0 < part P w t :=
  int_positive (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrangular := cont_angular; have fPrfield := cont_field; fun_prop) (fun _ => exp_pos _)

lemma angular_part {P : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ n ∈ P, 0 ≤ w n) (r : T)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ y, exp (t * angular P w r y) ∂H) ≤ part P w t := by
  simpa only [part,angular,field,cosi,χ_at_zero,mul_one,Finset.mul_sum,mul_assoc]
    using angular_int_le (P := P) (w := fun n => t * w n)
      (fun n hn => mul_nonneg ht (hw n hn)) r

end Green411
end
end

-- Dichotomy.Plane
section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

abbrev Plane := T × T
abbrev H₂ : Measure Plane := H.prod H
def wave (n : ℤ) (x : Plane) := χ n x.1 * χ 1 x.2
lemma cont_wave (n : ℤ) : Continuous (wave n) := by unfold wave; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrfield := cont_field; fun_prop
@[simp] lemma norm_wave (n : ℤ) (x : Plane) : ‖wave n x‖ = 1 := by simp [wave]
@[simp] lemma wave_zero (n : ℤ) : wave n 0 = 1 := by simp [wave]
@[simp] lemma wave_neg (n : ℤ) (x : Plane) : wave n (-x) = conj (wave n x) := by
  simp [wave]
lemma wave_add (n : ℤ) (x y : Plane) : wave n (x+y) = wave n x * wave n y := by
  simp only [wave,Prod.fst_add,Prod.snd_add,χ_plus]
  ring

def liftPoly (P : Finset ℤ) (c : ℤ → ℂ) (z : Plane) := ∑ n ∈ P, c n * wave n z
lemma cont_liftPoly (P : Finset ℤ) (c : ℤ → ℂ) : Continuous (liftPoly P c) :=
  continuous_finsetSum _ fun _ _ => by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrfield := cont_field; have fPrwave := cont_wave; fun_prop
lemma lift_eq (P : Finset ℤ) (c : ℤ → ℂ) (z : Plane) :
    liftPoly P c z = poly P c z.1 * χ 1 z.2 := by
  simp only [liftPoly,wave,poly,Finset.sum_mul,mul_assoc]

def modulator (x : Plane) (n : ℤ) := rot (wave n x).re
def modulate (c : ℤ → ℂ) (x : Plane) (n : ℤ) := c n * modulator x n

lemma recover_modulator (x : Plane) : Recover 1 (modulator x) :=
  recover_rot (TestBound.real_char x.1 x.2)

def wings : Finset ℤ := {1,-1,2,-2}
def flight (k : ℤ) : ℝ := if k = 1 ∨ k = -1 then η/2 else η^2/8
def offset (k : ℤ) : Plane :=
  if k = 1 ∨ k = -1 then (0,argPoint (π/2)) else (0,argPoint π)
def move (k : ℤ) (x : Plane) := k • x + offset k

lemma wing_ne {k : ℤ} (hk : k ∈ wings) : k ≠ 0 := by
  simp only [wings,mem_insert,mem_singleton] at hk
  omega
lemma flight_pos (k : ℤ) : 0 < flight k := by unfold flight; split <;> have := η_pos <;> positivity
lemma flight_sum : ∑ k ∈ wings, flight k = sideWt := by
  norm_num [wings,flight,sideWt,η]
lemma flight_le (k : ℤ) (hk : k ∈ wings) : flight k ≤ mainWt := by
  apply le_trans _ side_le_main
  rw [← flight_sum]
  exact single_le_sum (fun i _ => (flight_pos i).le) hk

lemma rot_formula (z : ℂ) (hz : ‖z‖ = 1) :
    rot z.re = (mainWt : ℂ) + ((η:ℂ)/2 * (z*Complex.I) + ((η:ℂ)/2 * (conj z*Complex.I) +
      ((η:ℂ)^2/8 * (z*z*(-1)) + (η:ℂ)^2/8 * (conj z * conj z * (-1))))) := by
  have he : z * conj z = 1 := by simp [Complex.mul_conj',hz]
  unfold rot quad mainWt
  rw [Complex.re_eq_add_conj]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  linear_combination (norm := ring) (-((η:ℂ)^2)/4) * he

lemma wave_move (n : ℤ) (x : Plane) :
    modulator x n = (mainWt:ℂ) + ∑ k ∈ wings, (flight k:ℂ) * wave n (move k x) := by
  rw [modulator,rot_formula _ (norm_wave _ _)]
  have he : wave n (0,argPoint (π/2)) = Complex.I := by
    simp [wave,χ_argPoint,Complex.exp_pi_div_two_mul_I]
  have he' : wave n (0,argPoint π) = -1 := by simp [wave,χ_argPoint,Complex.exp_pi_mul_I]
  have hd : (2:ℤ) • x = x + x := two_smul ℤ x
  simp [wings,flight,move,offset,neg_smul,hd,wave_add,he,he']

theorem modulate_translate (P : Finset ℤ) (c : ℤ → ℂ) (x z : Plane) :
    liftPoly P (modulate c x) z = (mainWt:ℂ) * liftPoly P c z +
      ∑ k ∈ wings, (flight k:ℂ) * liftPoly P c (z + move k x) := by
  unfold liftPoly
  simp only [modulate,wave_move,wave_add,Finset.mul_sum]
  rw [sum_comm (s := wings) (t := P),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · ring
  · apply sum_congr rfl
    intro k _
    ring

def prob (k : ℤ) := flight k / sideWt
lemma prob_pos (k : ℤ) : 0 < prob k := div_pos (flight_pos k) side_pos
lemma prob_sum : ∑ k ∈ wings, prob k = 1 := by
  unfold prob
  rw [← Finset.sum_div,flight_sum,div_self side_pos.ne']

lemma real_modulate (P : Finset ℤ) (c : ℤ → ℂ) (x z : Plane) (t : ℝ) :
    t * (liftPoly P (modulate c x) z).re = ∑ k ∈ wings, prob k *
      ((t*mainWt) * (liftPoly P c z).re + (t*sideWt) * (liftPoly P c (z+move k x)).re) := by
  rw [modulate_translate,Complex.add_re,Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [mul_add, sum_add_distrib,← Finset.sum_mul,prob_sum,one_mul]
  rw [Finset.mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro k _
    unfold prob
    have := side_pos
    field_simp

end Green411
end
end

-- Dichotomy.Positive
section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

structure PosKernel (K : Plane → ℝ) : Prop where
  cont : Continuous K
  pos : ∀ f : T → ℝ, Continuous f → 0 ≤ ∫ z, K z * (f z.1 * f z.2) ∂H₂

variable {K L : Plane → ℝ}

lemma pos_one : PosKernel (fun _ => 1) := by
  refine ⟨continuous_const,?_⟩
  intro f _
  simp only [one_mul]
  rw [integral_prod_mul f f]
  exact mul_self_nonneg _

lemma PosKernel.add (h : PosKernel K) (h' : PosKernel L) :
    PosKernel (fun z => K z + L z) := by
  refine ⟨h.cont.add h'.cont,?_⟩
  intro f hf
  have hc := h.cont
  have hd := h'.cont
  simp_rw [add_mul]
  rw [integral_add (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; fun_prop)) (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; fun_prop))]
  exact add_nonneg (h.pos _ hf) (h'.pos _ hf)

lemma PosKernel.const (h : PosKernel K) {a : ℝ} (ha : 0 ≤ a) :
    PosKernel (fun z => a * K z) := by
  refine ⟨continuous_const.mul h.cont,?_⟩
  intro f hf
  simp_rw [mul_assoc,integral_const_mul]
  exact mul_nonneg ha (h.pos _ hf)

lemma PosKernel.pair (h : PosKernel K) {g : T → ℝ} (hg : Continuous g) :
    PosKernel (fun z => K z * (g z.1 * g z.2)) := by
  have hc := h.cont
  refine ⟨by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; fun_prop,?_⟩
  intro f hf
  have he (z : Plane) : K z * (g z.1 * g z.2) * (f z.1 * f z.2) =
      K z * ((g z.1 * f z.1) * (g z.2 * f z.2)) := by ring
  simp_rw [he]
  exact h.pos (fun x => g x * f x) (hg.fun_mul hf)

def stepCos (n : ℤ) (x : T) := (1/4:ℝ) * cosi n x
def invCos (n : ℤ) (x : T) := (1 - stepCos n x)⁻¹

lemma cont_stepCos (n : ℤ) : Continuous (stepCos n) := by unfold stepCos; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; fun_prop

lemma step_abs (n : ℤ) (x : T) : |stepCos n x| ≤ 1/4 := by
  rw [stepCos,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  exact mul_le_of_le_one_right (by norm_num) (cosi_bound _ _)

lemma step_lt (n : ℤ) (x : T) : stepCos n x < 1 :=
  lt_of_le_of_lt ((le_abs_self _).trans (step_abs n x)) (by norm_num)

lemma invCos_pos (n : ℤ) (x : T) : 0 < invCos n x := inv_pos.mpr (sub_pos.mpr (step_lt _ _))
lemma cont_invCos (n : ℤ) : Continuous (invCos n) :=
  (continuous_const.sub (cont_stepCos n)).inv₀ (fun x => (sub_pos.mpr (step_lt n x)).ne')

lemma PosKernel.step (h : PosKernel K) (n : ℤ) :
    PosKernel (fun z => K z * stepCos n (z.1-z.2)) := by
  have he : (fun z => K z * stepCos n (z.1-z.2)) = fun z =>
      (1/4:ℝ) * (K z * (cosi n z.1 * cosi n z.2) + K z * (sini n z.1 * sini n z.2)) := by
    funext z
    rw [stepCos,cosi_sub]
    ring
  rw [he]
  exact ((h.pair (cont_cosi n)).add (h.pair (cont_sini n))).const (by norm_num)

lemma PosKernel.stepPow (h : PosKernel K) (n : ℤ) (k : ℕ) :
    PosKernel (fun z => K z * stepCos n (z.1-z.2)^k) := by
  induction k with
  | zero => simpa
  | succ k ih => simpa only [pow_succ,mul_assoc] using ih.step n

lemma PosKernel.inv (h : PosKernel K) (n : ℤ) :
    PosKernel (fun z => K z * invCos n (z.1-z.2)) := by
  have hc := h.cont
  refine ⟨by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; fun_prop,?_⟩
  intro f hf
  let G (z : Plane) := K z * (f z.1 * f z.2)
  let A (k : ℕ) (z : Plane) := stepCos n (z.1-z.2)^k * G z
  have hg : Continuous G := by unfold G; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; fun_prop
  have ha (k : ℕ) : Continuous (A k) := by unfold A; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; fun_prop
  have hab (k : ℕ) (z : Plane) : ‖A k z‖ ≤ (1/4:ℝ)^k * ‖G z‖ := by
    rw [show A k z = _ from rfl, norm_mul,norm_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (step_abs _ _) _) (norm_nonneg _)
  have hs : Summable (fun k => ∫ z, ‖A k z‖ ∂H₂) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_right
        (∫ z, ‖G z‖ ∂H₂))
    intro k
    rw [← integral_const_mul]
    exact integral_mono (int_cont (ha k).norm) (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; fun_prop)) (hab k)
  have ht := hasSum_integral_of_summable_integral_norm (fun k => int_cont (ha k)) hs
  have he (z : Plane) : (∑' k, A k z) = K z * invCos n (z.1-z.2) * (f z.1 * f z.2) := by
    have hh : ‖stepCos n (z.1-z.2)‖ < 1 := by
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_lt (step_abs _ _) (by norm_num)
    rw [((hasSum_geometric_of_norm_lt_one hh).mul_right (G z)).tsum_eq]
    unfold invCos G
    ring
  simp_rw [he] at ht
  rw [← ht.tsum_eq]
  apply tsum_nonneg
  intro k
  have he' (z : Plane) : A k z = K z * stepCos n (z.1-z.2)^k * (f z.1 * f z.2) := by
    unfold A G
    ring
  simp_rw [he']
  exact (h.stepPow n k).pos _ hf

lemma PosKernel.mixed (h : PosKernel K) (n : ℤ) :
    PosKernel (fun z => K z * lin (1/4) n (z.1+z.2) * invCos n (z.1-z.2)) := by
  have he : (fun z => K z * lin (1/4) n (z.1+z.2) * invCos n (z.1-z.2)) =
      (fun z => K z + 1/2 * (K z * invCos n (z.1-z.2) * (cosi n z.1 * cosi n z.2))) := by
    funext z
    have hh : 1 - stepCos n (z.1-z.2) ≠ 0 := (sub_pos.mpr (step_lt _ _)).ne'
    rw [invCos]
    field_simp
    simp only [lin,stepCos,cosi_add,cosi_sub]
    ring
  rw [he]
  exact h.add (((h.inv n).pair (cont_cosi n)).const (by norm_num))

end Green411
end
end

-- Dichotomy.Comparison
section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

def geo (a : ℕ → ℤ) (s : Finset ℕ) (x : T) := ∏ i ∈ s, invCos (a i) x
def heavy (a : ℕ → ℤ) (s : Finset ℕ) (x : T) := (geo a s x)^2
lemma cont_geo (a : ℕ → ℤ) (s : Finset ℕ) : Continuous (geo a s) :=
  continuous_finsetProd s (fun _ _ => cont_invCos _)
lemma cont_heavy (a : ℕ → ℤ) (s : Finset ℕ) : Continuous (heavy a s) := by
  unfold heavy
  have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; have fPrliftPoly := cont_liftPoly; have fPrgeo := cont_geo; fun_prop
lemma geo_pos (a : ℕ → ℤ) (s : Finset ℕ) (x : T) : 0 < geo a s x :=
  prod_pos fun _ _ => invCos_pos _ _
lemma heavy_pos (a : ℕ → ℤ) (s : Finset ℕ) (x : T) : 0 < heavy a s x :=
  pow_pos (geo_pos _ _ _) _
lemma geo_insert (a : ℕ → ℤ) {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (x : T) :
    geo a (insert i s) x = invCos (a i) x * geo a s x := prod_insert hi

lemma mixed_positive (a : ℕ → ℤ) {s t : Finset ℕ} (h : t ⊆ s) :
    PosKernel (fun z => active a t (z.1+z.2) * heavy a s (z.1-z.2)) := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have ht : t = ∅ := subset_empty.mp h
    simpa [ht,active,riesz,heavy,geo] using pos_one
  | @insert i s hi ih =>
    by_cases hit : i ∈ t
    · have hsub : t.erase i ⊆ s := fun j hj =>
        (mem_insert.mp (h (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      have hh := ((ih hsub).mixed (a i)).inv (a i)
      have he (z : Plane) :
          active a t (z.1+z.2) * heavy a (insert i s) (z.1-z.2) =
            active a (t.erase i) (z.1+z.2) * heavy a s (z.1-z.2) *
            lin (1/4) (a i) (z.1+z.2) * invCos (a i) (z.1-z.2) * invCos (a i) (z.1-z.2) := by
        have ha := active_insert a (notMem_erase i t) (z.1+z.2)
        rw [insert_erase hit] at ha
        rw [ha,heavy,geo_insert a hi,heavy]
        ring
      simp_rw [he]
      exact hh
    · have hsub := (subset_insert_iff_of_notMem hit).mp h
      have hh := ((ih hsub).inv (a i)).inv (a i)
      have he (z : Plane) :
          active a t (z.1+z.2) * heavy a (insert i s) (z.1-z.2) =
          active a t (z.1+z.2) * heavy a s (z.1-z.2) * invCos (a i) (z.1-z.2) *
            invCos (a i) (z.1-z.2) := by
        rw [heavy,geo_insert a hi,heavy]
        ring
      simp_rw [he]
      exact hh

def splitPair (z : Plane) : Plane := (z.1 + z.2,z.1 - z.2)

lemma int_splitPair {f : Plane → ℝ} (hf : Continuous f) :
    (∫ z, f (splitPair z) ∂H₂) = ∫ z, f z ∂H₂ := by
  refine int_surjection H₂ H₂ (b := splitPair) (by unfold splitPair; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; have fPrliftPoly := cont_liftPoly; have fPrgeo := cont_geo; have fPrheavy := cont_heavy; fun_prop) ?_ ?_ hf
  · intro x y
    ext <;> simp only [splitPair,Prod.fst_add,Prod.snd_add] <;> abel
  · rintro ⟨x,y⟩
    obtain ⟨u,hu⟩ := surj_mult (by norm_num : (2:ℤ) ≠ 0) (x+y)
    change (2:ℤ) • u = x + y at hu
    rw [two_smul] at hu
    refine ⟨(u,x-u),?_⟩
    change (u+(x-u),u-(x-u)) = (x,y)
    rw [add_sub_cancel,show u-(x-u) = u+u-x by abel,hu,add_sub_cancel_left]

lemma compare_moment (a : ℕ → ℤ) {s t : Finset ℕ} (h : t ⊆ s) (n : ℤ) :
    moment (active a t) n * mass (heavy a s) ≤ mass (active a t) * moment (heavy a s) n := by
  let A := active a t
  let B := heavy a s
  let f (z : Plane) := A z.1 * (B z.2 * cosi n z.2) - (A z.1 * cosi n z.1) * B z.2
  have ha := cont_active a t
  have hb := cont_heavy a s
  have hf : Continuous f := by unfold f A B; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; have fPrliftPoly := cont_liftPoly; have fPrgeo := cont_geo; have fPrheavy := cont_heavy; fun_prop
  have he (z : Plane) : f (splitPair z) =
      2 * (A (z.1+z.2) * B (z.1-z.2) * (sini n z.1 * sini n z.2)) := by
    simp only [f,splitPair,cosi_sub,cosi_add]
    ring
  have hp : 0 ≤ ∫ z, f z ∂H₂ := by
    rw [← int_splitPair hf]
    simp_rw [he,integral_const_mul]
    exact mul_nonneg (by norm_num) ((mixed_positive a h).pos (sini n) (cont_sini n))
  unfold f A B at hp
  rw [integral_sub (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; have fPrliftPoly := cont_liftPoly; have fPrgeo := cont_geo; have fPrheavy := cont_heavy; fun_prop)) (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; have fPrliftPoly := cont_liftPoly; have fPrgeo := cont_geo; have fPrheavy := cont_heavy; fun_prop)),
    integral_prod_mul (active a t) (fun y => heavy a s y * cosi n y),
    integral_prod_mul (fun x => active a t x * cosi n x) (heavy a s)] at hp
  exact sub_nonneg.mp hp

theorem hit_heavy {a : ℕ → ℤ} {s : Finset ℕ} {n : ℤ} {δ : ℝ} (h : hit a δ n s) :
    δ/4 * mass (heavy a s) ≤ moment (heavy a s) n := by
  obtain ⟨t,ht,ht'⟩ := h
  have hb : 0 < mass (heavy a s) := int_positive (cont_heavy _ _) (heavy_pos _ _)
  apply le_of_mul_le_mul_left _ (active_mass a t)
  rw [← mul_assoc,mul_comm (mass (active a t))]
  exact (mul_le_mul_of_nonneg_right ht' hb.le).trans (compare_moment a ht n)

end Green411
end
end

-- Dichotomy.Band
section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

def Band (a : ℕ → ℤ) (s : Finset ℕ) (N : ℕ) (f : T → ℂ) : Prop :=
  ∃ (A : Finset ℤ) (c : ℤ → ℂ), (∀ n ∈ A, Word a s N n) ∧ f = poly A c

variable {a : ℕ → ℤ} {s : Finset ℕ} {N : ℕ} {f g : T → ℂ}

lemma Band.const (a : ℕ → ℤ) (s : Finset ℕ) (N : ℕ) (c : ℂ) :
    Band a s N (fun _ => c) := by
  exact ⟨{0},fun _ => c,by simpa using Word.zero a s N,by ext; simp [poly]⟩

lemma Band.add (hf : Band a s N f) (hg : Band a s N g) :
    Band a s N (fun x => f x + g x) := by
  obtain ⟨A,c,hA,rfl⟩ := hf
  obtain ⟨B,d,hB,rfl⟩ := hg
  refine ⟨A ∪ B,fun n => (if n ∈ A then c n else 0) + (if n ∈ B then d n else 0),?_,?_⟩
  · intro n hn
    exact (mem_union.mp hn).elim (hA n) (hB n)
  · rw [extend_poly (subset_union_left (s₂ := B)) c,extend_poly (subset_union_right (s₁ := A)) d]
    ext x
    simp [poly,add_mul,sum_add_distrib]

lemma Band.shift (hf : Band a s N f) {i : ℤ} (hi : Word a s 1 i) (w : ℂ) :
    Band a s (N+1) (fun x => w * (f x * χ i x)) := by
  obtain ⟨A,c,hA,rfl⟩ := hf
  refine ⟨A.image (· + i),fun n => w * c (n-i),?_,?_⟩
  · intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    exact (hA k hk).add hi
  · funext x
    unfold poly
    rw [sum_image (by intro j _ k _ e; exact add_right_cancel e),Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    simp only [add_sub_cancel_right,χ_add]
    ring

lemma Band.step (hf : Band a s N f) {i : ℕ} (hi : i ∈ s) :
    Band a s (N+1) (fun x => (stepCos (a i) x:ℂ) * f x) := by
  have hh := (hf.shift (Word.gen hi a) (1/8)).add (hf.shift (Word.gen hi a).neg (1/8))
  convert hh using 1
  funext x
  unfold stepCos cosi
  rw [Complex.ofReal_mul,Complex.re_eq_add_conj,χ_neg]
  push_cast
  ring

lemma Band.insert (hf : Band a s N f) {i : ℕ} (hi : i ∉ s) : Band a (insert i s) N f := by
  obtain ⟨A,c,hA,rfl⟩ := hf
  exact ⟨A,c,fun n hn => (hA n hn).insert hi,rfl⟩

lemma invCos_le (n : ℤ) (x : T) : invCos n x ≤ 2 := by
  unfold invCos
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr (step_lt _ _))]
  linarith only [(abs_le.mp (step_abs n x)).2]

lemma invCos_low (n : ℤ) (x : T) : 1/2 ≤ invCos n x := by
  unfold invCos
  rw [← one_div (1-stepCos n x),le_div_iff₀ (sub_pos.mpr (step_lt _ _))]
  linarith only [(abs_le.mp (step_abs n x)).1]

lemma geo_le (a : ℕ → ℤ) (s : Finset ℕ) (x : T) : geo a s x ≤ 2^s.card := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => (invCos_pos _ _).le) (fun _ _ => invCos_le _ _)

lemma geo_low (a : ℕ → ℤ) (s : Finset ℕ) (x : T) : (1/2:ℝ)^s.card ≤ geo a s x := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => by norm_num) (fun _ _ => invCos_low _ _)

lemma geo_rec (a : ℕ → ℤ) {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (x : T) :
    geo a (insert i s) x = geo a s x + stepCos (a i) x * geo a (insert i s) x := by
  rw [geo_insert a hi,invCos]
  have h := (sub_pos.mpr (step_lt (a i) x)).ne'
  field_simp
  ring

def Approx (a : ℕ → ℤ) (s : Finset ℕ) (N : ℕ) (f : T → ℝ) : Prop :=
  Continuous f ∧ Band a s N (fun x => (f x:ℂ)) ∧ ∀ x, |geo a s x - f x| ≤ 2^s.card / 2^N

theorem approx_geo (a : ℕ → ℤ) (s : Finset ℕ) (N : ℕ) : ∃ f, Approx a s N f := by
  induction s using Finset.induction_on generalizing N with
  | empty =>
    refine ⟨fun _ => 1,continuous_const,Band.const _ _ _ _,?_⟩
    intro x
    simp [geo]
  | @insert i s hi ih =>
    induction N with
    | zero =>
      refine ⟨fun _ => 0,continuous_const,Band.const _ _ _ _,?_⟩
      intro x
      rw [sub_zero,abs_of_pos (geo_pos _ _ _),pow_zero,div_one]
      exact geo_le _ _ _
    | succ N hn =>
      obtain ⟨f,hf,hb,he⟩ := ih (N+1)
      obtain ⟨g,hg,hc,hd⟩ := hn
      refine ⟨fun x => f x + stepCos (a i) x * g x,by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; have fPrliftPoly := cont_liftPoly; have fPrgeo := cont_geo; have fPrheavy := cont_heavy; fun_prop,?_,?_⟩
      · simp only [Complex.ofReal_add,Complex.ofReal_mul]
        exact (hb.insert hi).add (hc.step (mem_insert_self _ _))
      intro x
      have hh : geo a (insert i s) x - (f x + stepCos (a i) x * g x) =
          (geo a s x - f x) + stepCos (a i) x * (geo a (insert i s) x - g x) := by
        linear_combination (norm := ring) geo_rec a hi x
      rw [hh]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      refine (add_le_add (he x) (mul_le_mul (step_abs _ _) (hd x) (abs_nonneg _) (by norm_num))).trans ?_
      rw [card_insert_of_notMem hi,pow_succ,pow_succ]
      exact le_of_eq (by ring)

end Green411
end
end

-- Dichotomy.Trunc
section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

def budget (r : ℕ) (L : ℝ) := ⌈20 * r * L⌉₊

lemma budget_error {L : ℝ} (hL : 100 ≤ L) {r : ℕ} (hr : 0 < r) :
    (2:ℝ)^r / 2^budget r L ≤ exp (-L) / 100 * (1/2)^r := by
  let N := budget r L
  have hn : 20 * (r:ℝ) * L ≤ N := Nat.le_ceil _
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have he : 100 ≤ exp L := by linarith [add_one_le_exp L]
  have hl : exp (L + r * log 2) ≤ exp (-L + (N:ℝ) * log 2 - r * log 2) := by
    rw [exp_le_exp]
    have h1 : (r:ℝ) ≤ r*L := le_mul_of_one_le_right (by positivity) (by linarith)
    have h2 : L ≤ r*L := le_mul_of_one_le_left (by linarith) hr'
    linarith only [hn,h1,h2,
      mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9])
        (Nat.cast_nonneg (α := ℝ) r),
      mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith [log_two_gt_d9])
        (Nat.cast_nonneg (α := ℝ) N)]
  rw [exp_add,exp_sub,exp_add,exp_nat_mul,exp_nat_mul,exp_log (by norm_num)] at hl
  rw [div_pow,one_pow]
  change 2^r / (2:ℝ)^N ≤ _
  have h := (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2:ℝ)^r)).trans hl
  field_simp at h ⊢
  linarith only [h]

lemma relative_square {δ u v : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hu : 0 < u)
    (h : |u-v| ≤ δ/100 * u) : 0 < v ∧ |u^2-v^2| ≤ δ/32 * u^2 := by
  have h' := mul_le_mul_of_nonneg_right hd' hu.le
  have he := abs_le.mp h
  have hv : 0 < v := by linarith
  have hv' : |u+v| ≤ 3 * u := by rw [abs_of_pos (by positivity)]; linarith
  refine ⟨hv,?_⟩
  rw [sq_sub_sq,abs_mul]
  have hs : |u-v| * |u+v| ≤ δ/100 * u * (3*u) :=
    mul_le_mul h hv' (abs_nonneg _) (by positivity)
  linarith only [hs,mul_pos hd (sq_pos_of_pos hu)]

lemma transfer_bias {g f : T → ℝ} (hg : Continuous g) (hf : Continuous f)
    (hg' : ∀ x, 0 ≤ g x) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : ∀ x, |g x-f x| ≤ δ/32 * g x) {n : ℤ} (h : δ/8 * mass g ≤ moment g n) :
    δ/32 * mass f ≤ moment f n := by
  have hm : mass f ≤ 2 * mass g := by
    unfold mass
    rw [← integral_const_mul]
    apply integral_mono (int_cont hf) (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; have fPrliftPoly := cont_liftPoly; have fPrgeo := cont_geo; have fPrheavy := cont_heavy; fun_prop))
    intro x
    linarith only [(abs_le.mp (he x)).1, mul_le_mul_of_nonneg_right hd' (hg' x), hg' x]
  have hc : moment g n - moment f n ≤ δ/32 * mass g := by
    unfold mass moment
    rw [← integral_sub (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; have fPrliftPoly := cont_liftPoly; have fPrgeo := cont_geo; have fPrheavy := cont_heavy; fun_prop)) (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; have fPrliftPoly := cont_liftPoly; have fPrgeo := cont_geo; have fPrheavy := cont_heavy; fun_prop)),← integral_const_mul]
    apply integral_mono (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; have fPrliftPoly := cont_liftPoly; have fPrgeo := cont_geo; have fPrheavy := cont_heavy; fun_prop)) (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; have fPrliftPoly := cont_liftPoly; have fPrgeo := cont_geo; have fPrheavy := cont_heavy; fun_prop))
    intro x
    change g x * cosi n x - f x * cosi n x ≤ _
    rw [← sub_mul]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cosi_bound _ _)).trans (he _)
  have hg0 : 0 ≤ mass g := integral_nonneg hg'
  linarith only [h,hc,mul_le_mul_of_nonneg_left hm hd.le,mul_nonneg hd.le hg0]

theorem truncate (a : ℕ → ℤ) {s : Finset ℕ} (hs : s.Nonempty)
    {L δ : ℝ} (hL : 100 ≤ L) (hl : exp (-L) ≤ δ) (hd : δ ≤ 1) :
    ∃ (A : Finset ℤ) (c : ℤ → ℂ), (∀ n ∈ A, Word a s (budget s.card L) n) ∧
      0 < mass (fun x => ‖poly A c x‖^2) ∧
      ∀ n, hit a (δ/2) n s →
      δ/32 * mass (fun x => ‖poly A c x‖^2) ≤ moment (fun x => ‖poly A c x‖^2) n := by
  obtain ⟨f,hf,⟨A,c,hA,hpol⟩,he⟩ := approx_geo a s (budget s.card L)
  have hd0 := lt_of_lt_of_le (exp_pos _) hl
  have hh (x : T) : 0 < f x ∧ |heavy a s x - f x^2| ≤ δ/32 * heavy a s x := by
    apply relative_square hd0 hd (geo_pos _ _ _)
    exact (he x).trans ((budget_error hL hs.card_pos).trans
      (mul_le_mul (div_le_div_of_nonneg_right hl (by norm_num)) (geo_low _ _ _)
        (by positivity) (by positivity)))
  have heq : (fun x => ‖poly A c x‖^2) = fun x => f x^2 := by
    rw [← hpol]
    funext x
    simp
  refine ⟨A,c,hA,?_,?_⟩
  · rw [heq]
    exact int_positive (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; have fPrliftPoly := cont_liftPoly; have fPrgeo := cont_geo; have fPrheavy := cont_heavy; fun_prop) (fun x => sq_pos_of_pos (hh x).1)
  · rw [heq]
    intro n hn
    have hu := hit_heavy hn
    rw [show δ/2/4 = δ/8 by ring] at hu
    exact transfer_bias (cont_heavy a s) (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrstepCos := cont_stepCos; have fPrinvCos := cont_invCos; have fPrliftPoly := cont_liftPoly; have fPrgeo := cont_geo; have fPrheavy := cont_heavy; fun_prop) (fun x => (heavy_pos a s x).le)
      hd0 hd (fun x => (hh x).2) hu

end Green411
end
end

-- Dichotomy.Correlation
section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

lemma cauchy_count {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f

def squarePoly (A : Finset ℤ) (c : ℤ → ℂ) (x : T) := ‖poly A c x‖^2
lemma cont_squarePoly (A : Finset ℤ) (c : ℤ → ℂ) :
    Continuous (squarePoly A c) := by unfold squarePoly; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; fun_prop

variable {A : Finset ℤ} {c : ℤ → ℂ}

lemma corr_formula (hc : ∀ i, i ∉ A → c i = 0) (n : ℤ) :
    (∫ x, (squarePoly A c x:ℂ) * χ n x ∂H) = ∑ i ∈ A, c i * conj (c (i+n)) := by
  have he (x : T) : (squarePoly A c x:ℂ) * χ n x =
      ∑ i ∈ A, ∑ j ∈ A, c i * conj (c j) * (χ (i+n) x * conj (χ j x)) := by
    rw [squarePoly,Complex.ofReal_pow,← Complex.mul_conj',mul_right_comm]
    unfold poly
    rw [map_sum,Finset.sum_mul,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [χ_add,map_mul]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun _ _ => int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrsquarePoly := cont_squarePoly; fun_prop))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun _ _ => int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrsquarePoly := cont_squarePoly; fun_prop))]
  simp only [integral_const_mul,orthog,mul_ite,mul_one,mul_zero,sum_ite_eq]
  split
  · rfl
  · rename_i h; simp [hc _ h]

lemma mass_square (hc : ∀ i, i ∉ A → c i = 0) :
    mass (squarePoly A c) = ∑ i ∈ A, ‖c i‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [χ_zero,mul_one,integral_complex_ofReal,add_zero,Complex.mul_conj',
    Complex.ofReal_sum,Complex.ofReal_pow,mass] using corr_formula hc 0

def spectralLaw (A : Finset ℤ) (c : ℤ → ℂ) (hc : ∀ i, i ∉ A → c i = 0)
    (hm : 0 < mass (squarePoly A c)) : Discrete where
  S := A
  p i := ‖c i‖^2 / mass (squarePoly A c)
  nn _ := by positivity
  off := by intro i hi; simp [hc _ hi]
  total := by rw [← sum_div,← mass_square hc,div_self hm.ne']

lemma spectral_affinity (hc : ∀ i, i ∉ A → c i = 0) (hm : 0 < mass (squarePoly A c)) (n : ℤ) :
    moment (squarePoly A c) n ≤ (spectralLaw A c hc hm).affinity n * mass (squarePoly A c) := by
  have he : moment (squarePoly A c) n = (∑ i ∈ A, c i * conj (c (i+n))).re := by
    rw [← corr_formula hc n,← int_re (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrsquarePoly := cont_squarePoly; fun_prop)]
    simp [moment,cosi]
  rw [he]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans_eq ?_)
  rw [Discrete.affinity,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  change _ = √(‖c i‖^2 / mass (squarePoly A c)) *
    √(‖c (i+n)‖^2 / mass (squarePoly A c)) * _
  rw [norm_mul,Complex.norm_conj,sqrt_div (sq_nonneg _),sqrt_div (sq_nonneg _),
    sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _),div_mul_div_comm,← sq,sq_sqrt hm.le,
    div_mul_cancel₀ _ hm.ne']

namespace Discrete
variable (Q : Discrete)
def root (i : ℤ) : ℂ := √(Q.p i)

lemma root_off (i : ℤ) (hi : i ∉ Q.S) : Q.root i = 0 := by simp [root,Q.off i hi]

lemma root_mass : mass (squarePoly Q.S Q.root) = 1 := by
  rw [mass_square Q.root_off]
  refine Eq.trans (sum_congr rfl ?_) Q.total
  intro i _
  simp [root,sq_sqrt (Q.nn i)]

def density : Law where
  f := squarePoly Q.S Q.root
  cont := cont_squarePoly _ _
  nn _ := sq_nonneg _
  mass := Q.root_mass

lemma density_cf (n : ℤ) : Q.density.cf n = (Q.affinity n:ℂ) := by
  change (∫ x, (squarePoly Q.S Q.root x:ℂ) * χ n x ∂H) = _
  rw [corr_formula Q.root_off]
  simp [affinity,root]

lemma density_bound (x : T) : Q.density.f x ≤ Q.S.card := by
  have hh := cauchy_count Q.S (fun i => ‖Q.root i‖)
  rw [← mass_square Q.root_off,Q.root_mass,mul_one] at hh
  exact (pow_le_pow_left₀ (norm_nonneg _) (poly_bound Q.S Q.root x) 2).trans hh

end Discrete

theorem finite_spectrum (a : ℕ → ℤ) {s : Finset ℕ} (hs : s.Nonempty)
    {L δ : ℝ} (hL : 100 ≤ L) (hl : exp (-L) ≤ δ) (hd : δ ≤ 1) :
    ∃ Q : Discrete, (∀ n ∈ Q.S, Word a s (budget s.card L) n) ∧
      ∀ n, hit a (δ/2) n s → δ/32 ≤ Q.affinity n := by
  obtain ⟨A,b,hA,hp,hb⟩ := truncate a hs hL hl hd
  let c (n : ℤ) := if n ∈ A then b n else 0
  have hc : ∀ i, i ∉ A → c i = 0 := fun _ hi => by simp [c,hi]
  have he : poly A b = poly A c := extend_poly Subset.rfl b
  rw [he] at hp hb
  refine ⟨spectralLaw A c hc hp,hA,?_⟩
  intro n hn
  exact le_of_mul_le_mul_right ((hb n hn).trans (spectral_affinity hc hp n)) hp

end Green411
end
end

-- Dichotomy.Amplify
section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

def steps (L : ℝ) := ⌈exp (6*L)⌉₊

lemma steps_gain {L δ p : ℝ} (hL : 20000 ≤ L) (hl : exp (-L) ≤ δ) (hp : δ/32 ≤ p) :
    16 ≤ p^2 * √((steps L:ℝ)+1) := by
  have he : exp (3*L) ≤ √((steps L:ℝ)+1) := by
    apply le_sqrt_of_sq_le
    rw [sq,← exp_add,show 3*L + 3*L = 6*L by ring]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hh : exp (-L) / 32 ≤ p := (div_le_div_of_nonneg_right hl (by norm_num)).trans hp
  calc
    _ ≤ exp L / 1024 := by linarith [add_one_le_exp L]
    _ = (exp (-L) / 32)^2 * exp (3*L) := by
      rw [div_pow,sq,← exp_add,div_mul_eq_mul_div,← exp_add,
        show -L + -L + 3*L = L by ring]
      norm_num
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hh 2) he (by positivity) (sq_nonneg _)

lemma steps_cost {r : ℕ} (hr : 0 < r) {L : ℝ} (hL : 20000 ≤ L) :
    exp (-(10*L)) * (((steps L + 1) * budget r L : ℕ) : ℝ) ≤ r := by
  have hL0 : 0 < L := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have he : (steps L:ℝ)+1 ≤ 3 * exp (6*L) := by
    unfold steps
    linarith [Nat.ceil_lt_add_one (exp_pos (6*L)).le,one_le_exp (show 0 ≤ 6*L by positivity)]
  have hb : (budget r L:ℝ) ≤ 21*r*L := by
    unfold budget
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 20 * (r:ℝ) * L),
      le_mul_of_one_le_left hL0.le hr']
  have hh : 63*L ≤ exp (4*L) := by
    rw [show 4*L = 2*L + 2*L by ring,exp_add]
    have hx : 63 ≤ exp (2*L) := by linarith [add_one_le_exp (2*L)]
    exact mul_le_mul hx (by linarith [add_one_le_exp (2*L)]) hL0.le (exp_pos _).le
  push_cast
  calc
    _ ≤ exp (-(10*L)) * (3*exp (6*L)*(21*r*L)) := by gcongr
    _ = r * (63 * L) * exp (-(4*L)) := by
      rw [show -(4*L) = -(10*L)+6*L by ring,exp_add]
      ring
    _ ≤ r * exp (4*L) * exp (-(4*L)) := by gcongr
    _ = _ := by rw [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]

lemma walk_size {s : Finset ℕ} (hs : s.Nonempty) {L : ℝ} (hL : 20000 ≤ L)
    {Q : Discrete} {a : ℕ → ℤ} (ha : ∀ n ∈ Q.S, Word a s (budget s.card L) n) :
    ((Q.walk (steps L+1)).S.card:ℝ) ≤ exp (16 * s.card * L) := by
  refine (word_count (by linarith : 0 ≤ 10*L) (Q.word_walk ha _)).trans ?_
  rw [exp_le_exp]
  linarith only [steps_cost hs.card_pos hL, mul_le_mul_of_nonneg_left hL
    (Nat.cast_nonneg (α := ℝ) s.card),Nat.cast_nonneg (α := ℝ) s.card]

lemma empty_hit {a : ℕ → ℤ} {δ : ℝ} (hd : 0 < δ) {n : ℤ} (h : hit a δ n ∅) : n = 0 := by
  obtain ⟨t,ht,he⟩ := h
  have hh := subset_empty.mp ht
  by_contra hn
  simp [hh,mass,moment,int_cosi hn,active,riesz] at he
  linarith

theorem amplify (a : ℕ → ℤ) (s : Finset ℕ) {L δ : ℝ} (hL : 20000 ≤ L)
    (hl : exp (-L) ≤ δ) (hd : δ ≤ 1) :
    ∃ ν : Law, (∀ x, ν.f x ≤ exp (16 * s.card * L)) ∧
      ∀ i j, hit a (δ/2) i s → hit a (δ/2) j s → 1/2 ≤ (ν.cf (i-j)).re := by
  rcases s.eq_empty_or_nonempty with h|hs
  · subst s
    have hδ := (exp_pos _).trans_le hl
    refine ⟨⟨fun _ => 1,continuous_const,fun _ => zero_le_one,by simp⟩,by simp,?_⟩
    intro i j hi hj
    rw [empty_hit (by positivity) hi,empty_hit (by positivity) hj]
    norm_num [Law.cf]
  obtain ⟨Q,hQ,hb⟩ := finite_spectrum a hs (by linarith : 100 ≤ L) hl hd
  let R := Q.walk (steps L+1)
  have hh (n : ℤ) (hn : hit a (δ/2) n s) : R.Near n :=
    Q.walk_near _ n (steps_gain hL hl (hb n hn))
  refine ⟨R.density,fun x => (R.density_bound x).trans (walk_size hs hL hQ),?_⟩
  intro i j hi hj
  rw [Discrete.density_cf,Complex.ofReal_re]
  exact R.affinity_diff (hh _ hi) (hh _ hj)

end Green411
end
end

-- Dichotomy.OneStep
section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

def boltz (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) (z : Plane) :=
  exp (t * (liftPoly P c z).re)
def avgExp (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :=
  ∫ z, boltz P c t z ∂H₂
def energy (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) := log (avgExp P c t)

lemma cont_boltz (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    Continuous (boltz P c t) := by unfold boltz; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrsquarePoly := cont_squarePoly; fun_prop

lemma cont_modulator (n : ℤ) : Continuous (fun x => modulator x n) := by
  unfold modulator rot quad
  have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrsquarePoly := cont_squarePoly; have fPrboltz := cont_boltz; fun_prop

lemma cont_joint (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    Continuous (Function.uncurry (fun x => boltz P (modulate c x) t)) := by
  change Continuous (fun p : Plane × Plane => exp (t * (liftPoly P (modulate c p.1) p.2).re))
  have hs : Continuous (fun p : Plane × Plane => liftPoly P (modulate c p.1) p.2) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_const.mul ((cont_modulator i).comp continuous_fst)).mul
      ((cont_wave i).comp continuous_snd)
  exact (continuous_const.mul (Complex.continuous_re.comp hs)).rexp

lemma avgExp_pos (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) : 0 < avgExp P c t :=
  int_positive (cont_boltz _ _ _) (fun _ => exp_pos _)

lemma cont_avgExp (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    Continuous (fun x => avgExp P (modulate c x) t) :=
  cont_avg (cont_joint P c t)
lemma cont_energy (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    Continuous (fun x => energy P (modulate c x) t) :=
  (cont_avgExp P c t).log (fun _ => (avgExp_pos _ _ _).ne')

lemma int_move {k : ℤ} (hk : k ∈ wings) (z : Plane) {f : Plane → ℝ} (hf : Continuous f) :
    (∫ x, f (z + move k x) ∂H₂) = ∫ y, f y ∂H₂ := by
  have hs : Function.Surjective (fun x : Plane => k • x) := by
    rintro ⟨x,y⟩
    obtain ⟨u,hu⟩ := surj_mult (wing_ne hk) x
    obtain ⟨v,hv⟩ := surj_mult (wing_ne hk) y
    exact ⟨(u,v),Prod.ext hu hv⟩
  have hh := int_surjection H₂ H₂ (continuous_zsmul k) (fun x y => smul_add k x y) hs
    (f := fun u => f (z + (u + offset k))) (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrsquarePoly := cont_squarePoly; have fPrboltz := cont_boltz; have fPrmodulator := cont_modulator; have fPrjoint := cont_joint; have fPravgExp := cont_avgExp; have fPrenergy := cont_energy; fun_prop)
  rw [integral_add_right_eq_self (μ := H₂) (fun y => f (z+y)) (offset k),
    integral_add_left_eq_self] at hh
  exact hh

lemma boltz_step (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) (x z : Plane) :
    boltz P (modulate c x) t z ≤ ∑ k ∈ wings, prob k *
      (boltz P c (t*mainWt) z * boltz P c (t*sideWt) (z+move k x)) := by
  unfold boltz
  rw [real_modulate]
  simp_rw [← exp_add]
  exact convexOn_exp.map_sum_le (w := prob) (p := fun k =>
    (t*mainWt)*(liftPoly P c z).re + (t*sideWt)*(liftPoly P c (z+move k x)).re)
    (fun k _ => (prob_pos k).le) prob_sum (fun _ _ => Set.mem_univ _)

lemma boltz_avg (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) (z : Plane) :
    (∫ x, boltz P (modulate c x) t z ∂H₂) ≤ boltz P c (t*mainWt) z * avgExp P c (t*sideWt) := by
  have hu (k : ℤ) : Continuous (fun x => prob k *
      (boltz P c (t*mainWt) z * boltz P c (t*sideWt) (z+move k x))) := by
    unfold move
    have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrsquarePoly := cont_squarePoly; have fPrboltz := cont_boltz; have fPrmodulator := cont_modulator; have fPrjoint := cont_joint; have fPravgExp := cont_avgExp; have fPrenergy := cont_energy; fun_prop
  have hc : Continuous (fun x => boltz P (modulate c x) t z) :=
    (cont_joint P c t).comp (f := fun x => (x,z)) (continuous_id.prodMk continuous_const)
  refine (integral_mono (int_cont hc)
    (int_cont (continuous_finsetSum wings (fun k _ => hu k))) (fun x => boltz_step P c t x z)).trans_eq ?_
  rw [integral_finsetSum _ (fun k _ => int_cont (hu k))]
  conv_rhs => rw [← one_mul (boltz P c (t*mainWt) z * _),← prob_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [integral_const_mul,integral_const_mul,int_move hk z (cont_boltz _ _ _)]
  rfl

theorem energy_step (P : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    (∫ x, energy P (modulate c x) t ∂H₂) ≤ energy P c (t*mainWt) + energy P c (t*sideWt) := by
  unfold energy
  rw [← log_mul (avgExp_pos _ _ _).ne' (avgExp_pos _ _ _).ne']
  refine avg_log_le (cont_avgExp _ _ _) (fun _ => avgExp_pos _ _ _) ?_
  have hi : Integrable (Function.uncurry (fun x => boltz P (modulate c x) t)) (H₂.prod H₂) :=
    int_cont (cont_joint _ _ _)
  unfold avgExp
  rw [integral_integral_swap hi, ← integral_mul_const]
  exact integral_mono hi.integral_prod_right
    (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrsquarePoly := cont_squarePoly; have fPrboltz := cont_boltz; have fPrmodulator := cont_modulator; have fPrjoint := cont_joint; have fPravgExp := cont_avgExp; have fPrenergy := cont_energy; fun_prop)) (boltz_avg P c t)

lemma initial_energy {P : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ n ∈ P, 0 ≤ w n) {t : ℝ}
    (ht : 0 ≤ t) : energy P (fun n => w n) t ≤ log (part P w t) := by
  refine log_le_log (avgExp_pos _ _ _) ?_
  let f := boltz P (fun n => w n) t
  have hf : Continuous f := cont_boltz P (fun n => w n) t
  unfold avgExp H₂
  rw [integral_prod f (int_cont hf),integral_integral_swap (f := fun y r => f (y,r)) (int_cont hf)]
  apply avg_le_of_le
  · exact cont_avg (f := fun r y => f (y,r)) (hf.comp (f := Prod.swap) continuous_swap)
  intro r
  have he (y : T) : (liftPoly P (fun n => w n) (y,r)).re = angular P w r y := by
    simp [liftPoly,wave,Complex.re_sum,angular]
  simpa only [f,boltz,he] using angular_part hw r ht

end Green411
end
end

-- Dichotomy.Potential
section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

def scale (m j : ℕ) := mainWt^(m-j) * sideWt^j
def level (m j : ℕ) : ℝ := m.choose j
def ladder (m : ℕ) (f : ℝ → ℝ) :=
  ∑ j ∈ range (m+1), level m j * f (scale m j)

lemma scale_pos (m j : ℕ) : 0 < scale m j :=
  mul_pos (pow_pos main_pos _) (pow_pos side_pos _)

lemma level_nn (m j : ℕ) : 0 ≤ level m j := Nat.cast_nonneg _
lemma level_pos {j m : ℕ} (hj : j ∈ range (m+1)) : 0 < level m j :=
  Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj)))

lemma pascal_sum (m : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (m+2), level (m+1) j * f j) =
      ∑ j ∈ range (m+1), level m j * (f j + f (j+1)) := by
  rw [sum_range_succ']
  simp only [level,Nat.choose_succ_succ,Nat.cast_add,Nat.choose_zero_right,Nat.cast_one,one_mul,
    mul_add,add_mul,sum_add_distrib]
  have h : (∑ j ∈ range (m+1), (m.choose j : ℝ) * f j) =
      (∑ j ∈ range (m+1), (m.choose (j+1) : ℝ) * f (j+1)) + f 0 := by
    conv_rhs => rw [sum_range_succ]
    conv_lhs => rw [sum_range_succ']
    simp
  rw [h]
  ring

lemma ladder_succ (m : ℕ) (f : ℝ → ℝ) :
    ladder (m+1) f = ladder m (fun t => f (t*mainWt) + f (t*sideWt)) := by
  unfold ladder
  rw [pascal_sum m (fun j => f (scale (m+1) j))]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [scale,scale,scale,show m+1-j = m-j+1 by omega,Nat.add_sub_add_right,pow_succ,pow_succ,
    mul_right_comm (mainWt^(m-j)) mainWt]
  simp only [mul_assoc]

lemma ladder_mono {m : ℕ} {f g : ℝ → ℝ} (h : ∀ t, 0 < t → f t ≤ g t) :
    ladder m f ≤ ladder m g :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _ (scale_pos m j)) (level_nn _ _)

lemma ladder_step (m : ℕ) (P : Finset ℤ) (c : ℤ → ℂ) :
    ∃ x, ladder m (energy P (modulate c x)) ≤ ladder (m+1) (energy P c) := by
  have hi (j : ℕ) : Continuous (fun x => level m j * energy P (modulate c x) (scale m j)) :=
    continuous_const.mul (cont_energy _ _ _)
  have hc : Continuous (fun x => ladder m (energy P (modulate c x))) :=
    continuous_finsetSum _ (fun j _ => hi j)
  obtain ⟨x,hx⟩ := exists_le_avg (μ := H₂) hc
  refine ⟨x,hx.trans ?_⟩
  rw [ladder_succ]
  unfold ladder
  rw [integral_finsetSum _ fun j _ => int_cont (hi j)]
  apply sum_le_sum
  intro j _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (energy_step _ _ _) (level_nn _ _)

theorem iter_energy (m : ℕ) (P : Finset ℤ) (c : ℤ → ℂ) :
    ∃ v, Recover m v ∧ energy P (fun n => c n * v n) 1 ≤ ladder m (energy P c) := by
  induction m generalizing c with
  | zero =>
    exact ⟨_,recover_zero,by simp [ladder,scale,level]⟩
  | succ m ih =>
    obtain ⟨x,hx⟩ := ladder_step m P c
    obtain ⟨v,hv,he⟩ := ih (modulate c x)
    refine ⟨_,hv.mul (recover_modulator x),?_⟩
    have hh : (fun n => c n * (v n * modulator x n)) = fun n => modulate c x n * v n := by
      funext n
      unfold modulate
      ring
    rw [hh]
    exact he.trans hx

def potential (P : Finset ℤ) (m : ℕ) (w : ℤ → ℝ) :=
  ladder m (fun t => log (part P w t))

theorem potential_upper (m : ℕ) {P : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ n ∈ P, 0 ≤ w n) :
    ∃ v, Recover m v ∧ energy P (fun n => w n * v n) 1 ≤ potential P m w := by
  obtain ⟨v,hv,h⟩ := iter_energy m P (fun n => w n)
  exact ⟨v,hv,h.trans (ladder_mono fun _ ht => initial_energy hw ht.le)⟩

end Green411
end
end

-- Dichotomy.Reverse
section
noncomputable section
open Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
namespace Green411

def sheet (P : Finset ℤ) (x : Plane) := (kernel P).f x.1 * rotor.f x.2

lemma cont_sheet (P : Finset ℤ) : Continuous (sheet P) := by
  unfold sheet
  have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrsquarePoly := cont_squarePoly; have fPrboltz := cont_boltz; have fPrmodulator := cont_modulator; fun_prop

lemma sheet_mass (P : Finset ℤ) : (∫ x, sheet P x ∂H₂) = 1 := by
  rw [sheet_def,integral_prod_mul (kernel P).f rotor.f,Law.mass,Law.mass,one_mul]
  where sheet_def : sheet P = fun x => (kernel P).f x.1 * rotor.f x.2 := rfl

lemma sheet_int (P : Finset ℤ) (n : ℤ) :
    (∫ x, (sheet P x : ℂ) * wave n x ∂H₂) = (kernel P).cf n * (1/2) := by
  rw [← rotor_cf]
  unfold Law.cf
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [sheet,wave,Complex.ofReal_mul]
  ring

lemma sheet_average (P : Finset ℤ) (c : ℤ → ℂ) (z : Plane) :
    (∫ x, (sheet P x:ℂ) * liftPoly P c (z+x) ∂H₂) =
      poly P (fun n => c n * (kernel P).cf n) z.1 * χ 1 z.2 / 2 := by
  simp only [liftPoly,Finset.mul_sum,poly,Finset.sum_mul,Finset.sum_div]
  rw [integral_finsetSum _ (fun n _ => int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrsquarePoly := cont_squarePoly; have fPrboltz := cont_boltz; have fPrmodulator := cont_modulator; have fPrsheet := cont_sheet; fun_prop))]
  apply sum_congr rfl
  intro n _
  have he (x : Plane) :
      (sheet P x:ℂ) * (c n * wave n (z+x)) = (c n * wave n z)*((sheet P x:ℂ)*wave n x) := by
    rw [wave_add]
    ring
  simp_rw [he,integral_const_mul,sheet_int]
  rw [wave]
  ring

lemma align (z : ℂ) : z * χ 1 (argPoint (-z.arg)) = (‖z‖ : ℂ) := by
  rw [χ_argPoint,Int.cast_one,one_mul,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
  exact (mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)).mpr (Complex.norm_mul_exp_arg_mul_I z).symm

lemma energy_lower (P : Finset ℤ) (c : ℤ → ℂ) (y : T) :
    ‖poly P (fun n => c n * (kernel P).cf n) y‖ / 2 ≤ dim P + log 2 + energy P c 1 := by
  let a := poly P (fun n => c n * (kernel P).cf n) y
  let z : Plane := (y,argPoint (-a.arg))
  have hi : (∫ x, sheet P x * (liftPoly P c (z+x)).re ∂H₂) = ‖a‖/2 := by
    have hh := congrArg Complex.re (sheet_average P c z)
    have hcont : Continuous (fun x => (sheet P x : ℂ)*liftPoly P c (z+x)) := by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrsquarePoly := cont_squarePoly; have fPrboltz := cont_boltz; have fPrmodulator := cont_modulator; have fPrsheet := cont_sheet; fun_prop
    have hr : (∫ x, ((sheet P x:ℂ)*liftPoly P c (z+x)).re ∂H₂) =
        (∫ x, (sheet P x:ℂ)*liftPoly P c (z+x) ∂H₂).re := integral_re (int_cont hcont)
    rw [← hr] at hh
    change _ = (a * χ 1 (argPoint (-a.arg)) / 2).re at hh
    rw [align, Complex.div_ofNat_re,Complex.ofReal_re] at hh
    simpa using hh
  have hh := exp_avg_le (μ := H₂) (f := fun x => (liftPoly P c (z+x)).re) (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrwave := cont_wave; have fPrliftPoly := cont_liftPoly; have fPrsquarePoly := cont_squarePoly; have fPrboltz := cont_boltz; have fPrmodulator := cont_modulator; have fPrsheet := cont_sheet; fun_prop)
    (cont_sheet P) (fun x => mul_nonneg ((kernel P).nn _) (rotor.nn _)) (sheet_mass P)
    (B := exp (dim P)*2)
    (fun x => mul_le_mul (kernel_bound P _) (rotor_bound _) (rotor.nn _) (exp_pos _).le)
  rw [hi,integral_add_left_eq_self (μ := H₂) (fun u => exp (liftPoly P c u).re) z] at hh
  apply exp_le_exp.mp
  rw [exp_add,exp_add,exp_log (by norm_num : (0:ℝ) < 2),energy,exp_log (avgExp_pos _ _ _)]
  simpa only [avgExp,boltz,one_mul] using hh

def beta (m : ℕ) := 1 / (8 * exp (loss * m))

lemma beta_pos (m : ℕ) : 0 < beta m := by unfold beta; positivity

theorem potential_lower {P : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ n ∈ P, 0 ≤ w n)
    {E : Set ℤ} (hP : (P : Set ℤ) ⊆ E) {m : ℕ} (hr : Rate E m γ₀) :
    2 * beta m * (∑ n ∈ P, w n) ≤ dim P + log 2 + potential P m w := by
  obtain ⟨v,hv,he⟩ := potential_upper m hw
  obtain ⟨d,hd,hvd⟩ := hv.test hr
  let c (n : ℤ) := (w n:ℂ) * v n
  let b (n : ℤ) := c n * (kernel P).cf n
  obtain ⟨y,hy⟩ := max_poly P b
  have hh : (∑ n ∈ P, w n) * (1/2) ≤ exp (loss*m) * ‖poly P b y‖ := by
    refine le_trans ?_ (hd P hP b _ (norm_nonneg _) hy)
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum,Finset.sum_mul]
    apply sum_le_sum
    intro n hn
    rw [show b n * d n = (w n:ℂ) * (kernel P).cf n from by
      unfold b c
      calc
        _ = (w n:ℂ) * (kernel P).cf n * (v n * d n) := by ring
        _ = _ := by rw [hvd,mul_one]]
    simpa using mul_le_mul_of_nonneg_left (kernel_real hn) (hw n hn)
  have hlo : 2 * beta m * (∑ n ∈ P, w n) ≤ ‖poly P b y‖ / 2 := by
    unfold beta
    field_simp
    linarith
  exact hlo.trans ((energy_lower P c y).trans (add_le_add_right he _))

end Green411
end
end

-- Dichotomy.Gibbs
section
noncomputable section
open Finset MeasureTheory Real Filter Topology
namespace Green411

def gibbs (P : Finset ℤ) (w : ℤ → ℝ) (t : ℝ) : Law where
  f x := exp (t * field P w x) / part P w t
  cont := by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrfield := cont_field; have fPrangular := cont_angular; fun_prop
  nn _ := div_nonneg (exp_pos _).le (part_pos _ _ _).le
  mass := by rw [integral_div]; exact div_self (part_pos P w t).ne'

lemma gibbs_pos (P : Finset ℤ) (w : ℤ → ℝ) (t : ℝ) (x : T) : 0 < (gibbs P w t).f x :=
  div_pos (exp_pos _) (part_pos _ _ _)

def response (P : Finset ℤ) (w v : ℤ → ℝ) (t : ℝ) :=
  ∫ x, (gibbs P w t).f x * (t * field P v x) ∂H

lemma entropy_formula (P : Finset ℤ) (w : ℤ → ℝ) (t : ℝ) :
    (gibbs P w t).ent = response P w w t - log (part P w t) := by
  let μ := gibbs P w t
  have he (x : T) : log (μ.f x) = t * field P w x - log (part P w t) := by
    change log (exp (t * field P w x) / part P w t) = _
    rw [log_div (exp_pos _).ne' (part_pos _ _ _).ne',log_exp]
  change (∫ x, μ.f x * log (μ.f x) ∂H) = _
  simp_rw [he,mul_sub]
  rw [integral_sub (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrfield := cont_field; have fPrangular := cont_angular; fun_prop)) (int_cont (by have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrfield := cont_field; have fPrangular := cont_angular; fun_prop)),integral_mul_const,
    μ.mass,one_mul]
  rfl

def ray (w v : ℤ → ℝ) (u : ℝ) (n : ℤ) := w n + u * v n
@[simp] lemma ray_zero (w v : ℤ → ℝ) : ray w v 0 = w := by ext; simp [ray]

lemma field_ray (P : Finset ℤ) (w v : ℤ → ℝ) (u : ℝ) (x : T) :
    field P (ray w v u) x = field P w x + u * field P v x := by
  simp only [field,ray,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]

lemma der_log_part (P : Finset ℤ) (w v : ℤ → ℝ) (t : ℝ) :
    HasDerivAt (fun u => log (part P (ray w v u) t)) (response P w v t) 0 := by
  let F (u : ℝ) (x : T) := exp (t * field P (ray w v u) x)
  let D (u : ℝ) (x : T) := F u x * (t * field P v x)
  have hc : Continuous (Function.uncurry D) := by
    simp only [D,F,field_ray]
    have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrfield := cont_field; have fPrangular := cont_angular; fun_prop
  have hd (x : T) (u : ℝ) : HasDerivAt (fun a => F a x) (D u x) u := by
    simp only [D,F,field_ray]
    simpa using ((((hasDerivAt_id' u).mul_const (field P v x)).const_add
      (field P w x)).const_mul t).exp
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1) |>.prod isCompact_univ).exists_bound_of_continuousOn
    hc.continuousOn
  have hf (u : ℝ) : Continuous (F u) := by unfold F; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrfield := cont_field; have fPrangular := cont_angular; fun_prop
  have hd0 : Continuous (D 0) := by unfold D; have fLawCont := Law.cont; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrfield := cont_field; have fPrangular := cont_angular; fun_prop
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := H)
    (F := F) (F' := D) (bound := fun _ => B) (x₀ := 0)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun u => (hf u).aestronglyMeasurable) (int_cont (hf 0))
    hd0.aestronglyMeasurable
    (Eventually.of_forall fun x u hu => hB (u,x) ⟨hu,Set.mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun x u _ => hd x u)).2
  change HasDerivAt (fun u => part P (ray w v u) t) _ _ at ht
  have hh := ht.log (part_pos _ _ _).ne'
  simp only [D,F,ray_zero] at hh
  unfold response
  simp only [gibbs,div_mul_eq_mul_div,integral_div]
  exact hh

def score (P : Finset ℤ) (m : ℕ) (w : ℤ → ℝ) := beta m * (∑ n ∈ P, w n) - potential P m w

lemma score_zero (P : Finset ℤ) (m : ℕ) : score P m 0 = 0 := by
  simp [score,potential,ladder,part,field]

lemma der_score (P : Finset ℤ) (m : ℕ) (w v : ℤ → ℝ) :
    HasDerivAt (fun u => score P m (ray w v u))
      (beta m * (∑ n ∈ P, v n) - ladder m (response P w v)) 0 := by
  have hh (n : ℤ) : HasDerivAt (fun u => ray w v u n) (v n) 0 := by
    simpa [ray] using (((hasDerivAt_id' (0:ℝ)).mul_const (v n)).const_add (w n))
  exact ((HasDerivAt.fun_sum (u := P) (A := fun n u => ray w v u n)
    (fun n _ => hh n)).const_mul (beta m)).fun_sub
    (HasDerivAt.fun_sum (u := range (m+1))
      (A := fun j u => level m j * log (part P (ray w v u) (scale m j)))
      (fun j _ => (der_log_part P w v (scale m j)).const_mul (level m j)))

lemma variational {P : Finset ℤ} {m : ℕ} {w v : ℤ → ℝ}
    (hm : ∀ u ∈ Set.Ioc (0:ℝ) 1, score P m (ray w v u) ≤ score P m w) :
    beta m * (∑ n ∈ P, v n) ≤ ladder m (response P w v) := by
  apply sub_nonpos.mp
  apply le_of_tendsto ((der_score P m w v).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with u hu
  rw [slope_def_field,sub_zero,ray_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm u hu)) hu.1.le

end Green411
end
end

-- Dichotomy.Maximize
section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

lemma continuous_score {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (P : Finset ℤ) (m : ℕ) {g : X → ℤ → ℝ}
    (hc : ∀ i, Continuous fun w => g w i) : Continuous (fun w => score P m (g w)) := by
  have hc' (t : ℝ) : Continuous (fun w => part P (g w) t) := by
    refine cont_avg (f := fun w => fun x => exp (t * field P (g w) x)) ?_
    have hf : Continuous (fun p : X × T => field P (g p.1) p.2) :=
      continuous_finsetSum _ (fun n _ => ((hc n).comp continuous_fst).fun_mul
        ((cont_cosi n).comp continuous_snd))
    exact (continuous_const.fun_mul hf).rexp
  unfold score potential ladder
  refine (continuous_const.fun_mul (continuous_finsetSum P fun i _ => hc i)).fun_sub ?_
  exact continuous_finsetSum (range (m+1)) fun j _ =>
    (continuous_const (y := level m j)).fun_mul
      ((hc' (scale m j)).log (fun _ => (part_pos _ _ _).ne'))

lemma max_aux {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [CompactSpace X] [T2Space X] [Nonempty X] (P : Finset ℤ) (m : ℕ) {g : X → ℤ → ℝ}
    (hc : ∀ i, Continuous fun w => g w i) :
    ∃ x, ∀ y, score P m (g y) ≤ score P m (g x) := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_score P m hc).continuousOn
  exact ⟨x,fun y => hx (Set.mem_univ y)⟩

lemma score_max (P : Finset ℤ) (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ w : ℤ → ℝ, (∀ n, 0 ≤ w n ∧ w n ≤ B) ∧
      ∀ v, (∀ n, 0 ≤ v n ∧ v n ≤ B) → score P m v ≤ score P m w := by
  let W := ℤ → Set.Icc (0:ℝ) B
  let g (w : W) (n : ℤ) := (w n).val
  have hc (i : ℤ) : Continuous (fun w : W => g w i) :=
    continuous_subtype_val.comp (continuous_apply i)
  have : Nonempty W := ⟨fun _ => ⟨0,le_rfl,hB⟩⟩
  obtain ⟨w,hw⟩ := max_aux P m (g := g) hc
  exact ⟨g w,fun n => (w n).property,fun v hv => hw (fun n => ⟨v n,hv n⟩)⟩

lemma response_delta (P : Finset ℤ) (w : ℤ → ℝ) {n : ℤ} (hn : n ∈ P) (t : ℝ) :
    response P w (fun i => if i = n then 1 else 0) t = t * moment (gibbs P w t).f n := by
  have he (x : T) : field P (fun i => if i = n then 1 else 0) x = cosi n x := by
    simp [field,ite_mul,hn]
  simp only [response,he,moment,← integral_const_mul,mul_left_comm t]

lemma response_neg (P : Finset ℤ) (w : ℤ → ℝ) (t : ℝ) :
    response P w (-w) t = -response P w w t := by
  simp [response,field,Finset.sum_neg_distrib,integral_neg]

structure Efficient (P : Finset ℤ) (m : ℕ) (μ : ℝ → Law) : Prop where
  pos : ∀ t x, 0 < (μ t).f x
  entropy : ladder m (fun t => (μ t).ent) ≤ dim P + log 2
  bias : ∀ n ∈ P, beta m ≤ ladder m (fun t => t * moment (μ t).f n)

theorem exists_efficient {E : Set ℤ} {P : Finset ℤ} (hP : (P : Set ℤ) ⊆ E)
    {m : ℕ} (hr : Rate E m γ₀) : ∃ μ, Efficient P m μ := by
  let B := (dim P + log 2) / beta m + 1
  have hβ := beta_pos m
  have hB : 0 ≤ B := by
    have := dim_nonneg P
    have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    unfold B
    positivity
  obtain ⟨w,hw,hmax⟩ := score_max P m hB
  have hs : 0 ≤ score P m w := (score_zero _ _).symm.le.trans (hmax 0 (fun _ => ⟨le_rfl,hB⟩))
  have hwn (i : ℤ) (_ : i ∈ P) := (hw i).1
  have hl := potential_lower hwn hP hr
  have hw' : ∀ i ∈ P, w i + 1 ≤ B := by
    intro i hi
    have hu := mul_le_mul_of_nonneg_left (single_le_sum hwn hi) hβ.le
    unfold B
    apply add_le_add_left
    rw [le_div_iff₀ hβ]
    unfold score at hs
    linarith only [hs,hl,hu]
  refine ⟨gibbs P w, gibbs_pos _ _,?_,?_⟩
  · have hn := variational (P := P) (m := m) (w := w) (v := -w) (by
      intro u hu
      apply hmax
      intro n
      simp only [ray,Pi.neg_apply,mul_neg,← sub_eq_add_neg]
      exact ⟨sub_nonneg.mpr (mul_le_of_le_one_left (hw n).1 hu.2),
        (sub_le_self _ (mul_nonneg hu.1.le (hw n).1)).trans (hw n).2⟩)
    have h1 : ladder m (response P w w) ≤ beta m * ∑ n ∈ P, w n := by
      simpa only [ladder,response_neg,Pi.neg_apply,sum_neg_distrib,mul_neg,neg_le_neg_iff] using hn
    have he : ladder m (fun t => (gibbs P w t).ent) =
        ladder m (response P w w) - potential P m w := by
      simp only [ladder,entropy_formula,mul_sub,sum_sub_distrib,potential]
    rw [he]
    linarith only [h1,hl,mul_nonneg hβ.le (sum_nonneg hwn)]
  · intro n hn
    let v (i : ℤ) : ℝ := if i = n then 1 else 0
    have hv := variational (P := P) (m := m) (w := w) (v := v) (by
      intro u hu
      apply hmax
      intro i
      by_cases h : i = n
      · subst i
        simp only [ray,v,ite_true,mul_one]
        exact ⟨add_nonneg (hw n).1 hu.1.le,(add_le_add_right hu.2 _).trans (hw' n hn)⟩
      · simpa [ray,v,h] using hw i)
    simpa [v,hn,ladder,response_delta P w hn] using hv

end Green411
end
end

-- Dichotomy.Contraction
section
noncomputable section
open Finset Real
namespace Green411

def U := 1 - η^2/4
def V := η^2/16

lemma U_pos : 0 < U := main_pos
lemma V_pos : 0 < V := by norm_num [V,η]
lemma support_main : mainWt^7 ≤ U^3 := by
  exact pow_le_pow_of_le_one main_pos.le main_lt.le (by norm_num)
lemma support_side : sideWt^7 ≤ V^3 := by norm_num [sideWt,V,η]

lemma uv_decay : U+V ≤ exp (-6 * γ₀) := by
  refine le_trans ?_ (add_one_le_exp _)
  norm_num [U,V,γ₀,η]

lemma scale_seven (m j : ℕ) :
    scale m j ^ 7 ≤ (V^j * U^(m-j))^3 := by
  rw [scale,mul_comm (mainWt ^ _),mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    Nat.mul_comm j 7,Nat.mul_comm (m-j) 7,Nat.mul_comm j 3,Nat.mul_comm (m-j) 3,
    pow_mul,pow_mul,pow_mul,pow_mul]
  have := side_pos
  have := main_pos
  have := V_pos
  gcongr
  · exact support_side
  · exact support_main

lemma contraction {m j : ℕ} (hj : j ∈ range (m+1)) :
    level m j ^ 3 * scale m j ^ 7 ≤ exp (-18 * γ₀ * m) := by
  have hh : V^j * U^(m-j) * level m j ≤ (V+U)^m := by
    rw [add_pow]
    have := V_pos
    have := U_pos
    exact single_le_sum (f := fun i => V^i * U^(m-i) * (m.choose i:ℝ))
      (fun _ _ => by positivity) hj
  have hl := level_nn m j
  have hs : V^j * U^(m-j) * level m j ≤ exp (-6 * γ₀ * m) := by
    rw [mul_comm (-6 * γ₀),exp_nat_mul]
    exact hh.trans (pow_le_pow_left₀ (add_nonneg V_pos.le U_pos.le)
      (by rw [add_comm]; exact uv_decay) _)
  calc
    _ ≤ level m j ^ 3 * (V^j * U^(m-j))^3 :=
      mul_le_mul_of_nonneg_left (scale_seven m j) (pow_nonneg hl _)
    _ = (V^j * U^(m-j) * level m j)^3 := by ring
    _ ≤ exp (-6 * γ₀ * m)^3 := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (pow_nonneg V_pos.le _) (pow_nonneg U_pos.le _)) hl) hs _
    _ = _ := by rw [← exp_nat_mul]; push_cast; congr 1; ring

lemma scale_le (m j : ℕ) : scale m j ≤ 1 :=
  (mul_le_of_le_one_left (pow_nonneg side_pos.le _)
    (pow_le_one₀ main_pos.le main_lt.le)).trans
    (pow_le_one₀ side_pos.le (side_le_main.trans main_lt.le))

lemma level_scale_le (m j : ℕ) : level m j * scale m j ≤ exp m := by
  apply le_trans (mul_le_of_le_one_right (level_nn _ _) (scale_le _ _))
  have ht : level m j ≤ (2:ℝ)^m := by unfold level; exact_mod_cast Nat.choose_le_two_pow m j
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  apply ht.trans
  simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) he m

def gap (m j : ℕ) := beta m / ((m+1:ℝ) * level m j * scale m j)
def small (m j : ℕ) := gap m j / 100000000
def cost (m : ℕ) := 10^22 * ((m:ℝ)+1)^2 * exp (-γ₀*m)
def window (m : ℕ) := 1000000000 * ((m:ℝ)+1)

lemma cost_pos (m : ℕ) : 0 < cost m := by unfold cost; positivity
lemma window_one (m : ℕ) : 1 ≤ window m := by unfold window; linarith [Nat.cast_nonneg (α := ℝ) m]
lemma small_pos {m j : ℕ} (hj : j ∈ range (m+1)) : 0 < small m j := by
  have := level_pos hj
  have := scale_pos m j
  have := beta_pos m
  unfold small gap
  positivity

lemma small_eq (m j : ℕ) :
    small m j = 1 / (800000000 * ((m:ℝ)+1) * exp (loss*m) * (level m j * scale m j)) := by
  unfold small gap beta
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma small_lb {m j : ℕ} (hj : j ∈ range (m+1)) :
    exp (-window m) ≤ small m j := by
  have hl := level_pos hj
  have hs := scale_pos m j
  rw [small_eq,exp_neg,one_div]
  apply inv_anti₀ (by positivity)
  have he : exp (loss*m) ≤ exp (m:ℝ) := exp_le_exp.mpr
    (mul_le_of_le_one_left (by positivity) (by norm_num [loss,γ₀,η]))
  calc
    _ ≤ exp 800000000 * exp m * exp m * exp m := by
      have hh : (800000000:ℝ) ≤ exp 800000000 := by linarith [add_one_le_exp 800000000]
      exact mul_le_mul (mul_le_mul (mul_le_mul hh (add_one_le_exp _) (by positivity)
        (by positivity)) he (by positivity) (by positivity)) (level_scale_le _ _)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
      unfold window
      linarith [Nat.cast_nonneg (α := ℝ) m]

lemma level_cost {m j : ℕ} (hj : j ∈ range (m+1)) :
    (3:ℝ)^4 ≤ (level m j * cost m)^4 * small m j ^ 7 := by
  have hl := level_pos hj
  have hs := scale_pos m j
  have he : exp (loss*m)^7 * (level m j ^ 3 * scale m j ^ 7) ≤ exp (-γ₀*m)^4 := by
    refine le_trans (mul_le_mul_of_nonneg_left (contraction hj) (by positivity)) ?_
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
    push_cast
    unfold loss
    exact le_of_eq (congrArg exp (by ring))
  have hk : (3:ℝ)^4 * 800000000^7 ≤ (10^22)^4 := by norm_num
  have hn : ((m:ℝ)+1)^7 ≤ (((m:ℝ)+1)^2)^4 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by simp) (by norm_num)
  rw [small_eq,div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  let X := level m j ^ 4
  calc
    _ = X * ((3^4 * 800000000^7 * ((m:ℝ)+1)^7) *
        (exp (loss*m)^7 * (level m j ^ 3 * scale m j ^ 7))) := by
      unfold X
      ring
    _ ≤ X * (((10^22)^4 * (((m:ℝ)+1)^2)^4) * exp (-γ₀*m)^4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hk hn (by positivity) (by positivity))
        he (by positivity) (by positivity)) (pow_nonneg hl.le _)
    _ = _ := by unfold cost X; ring

theorem cost_bound {m j : ℕ} (hj : j ∈ range (m+1)) {D d q : ℝ} (hd : 0 ≤ d)
    (hD : level m j * D ≤ 3*d) (hD' : 0 ≤ D) (hq : 0 ≤ q) (he : q^4 = small m j) :
    D ≤ d * cost m * q^7 := by
  have hc := cost_pos m
  have hl := level_pos hj
  apply le_of_mul_le_mul_left _ hl
  apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ (3*d)^4 := pow_le_pow_left₀ (mul_nonneg hl.le hD') hD _
    _ = d^4 * 3^4 := by ring
    _ ≤ d^4 * ((level m j * cost m)^4 * small m j^7) :=
      mul_le_mul_of_nonneg_left (level_cost hj) (by positivity)
    _ = _ := by rw [← he]; ring

end Green411
end
end

-- Dichotomy.Bias
section
noncomputable section
open Finset MeasureTheory Real
namespace Green411

variable {P F : Finset ℤ} {m j : ℕ} {μ : ℝ → Law}

theorem Efficient.large (h : Efficient P m μ) {n : ℤ} (hn : n ∈ P) :
    ∃ j ∈ range (m+1), gap m j ≤ moment (μ (scale m j)).f n := by
  let c := beta m / ((m:ℝ)+1)
  have he : (∑ _ ∈ range (m+1), c) = beta m := by
    rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨j,hj,hj'⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (Nat.succ_ne_zero m))
    (he.le.trans (h.bias n hn))
  refine ⟨j,hj,?_⟩
  have := level_pos hj
  have := scale_pos m j
  unfold gap
  rw [div_le_iff₀ (by positivity)]
  unfold c at hj'
  rw [div_le_iff₀ (by positivity)] at hj'
  linarith only [hj']

lemma Efficient.select (h : Efficient P m μ) :
    ∃ j ∈ range (m+1), ∃ F ⊆ P, P.card ≤ (m+1) * F.card ∧
      ∀ n ∈ F, gap m j ≤ moment (μ (scale m j)).f n := by
  let U (j : ℕ) := P.filter (fun n => gap m j ≤ moment (μ (scale m j)).f n)
  have hs : P ⊆ (range (m+1)).biUnion U := by
    intro n hn
    obtain ⟨j,hj,hj'⟩ := h.large hn
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hn,hj'⟩⟩
  obtain ⟨j,hj,hmax⟩ := (range (m+1)).exists_max_image (fun k => (U k).card)
    (nonempty_range_iff.mpr (Nat.succ_ne_zero m))
  refine ⟨j,hj,U j,filter_subset _ _,?_,fun n hn => (mem_filter.mp hn).2⟩
  have hh := (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_sum (g := fun _ => (U j).card) hmax))
  simpa using hh

lemma Efficient.ent_le (h : Efficient P m μ) (hp : P.Nonempty) (hz : 0 ∉ P)
    (hj : j ∈ range (m+1)) : level m j * (μ (scale m j)).ent ≤ 3 * dim P := by
  apply le_trans _ (h.entropy.trans (by linarith [dim_lb hp hz,log_two_lt_d9]))
  exact single_le_sum (f := fun i => level m i * (μ (scale m i)).ent)
    (fun i _ => mul_nonneg (level_nn _ _) (Law.ent_nonneg _ (h.pos _))) hj

structure Bias (P F : Finset ℤ) (m : ℕ) (q : ℝ) (ν : Law) : Prop where
  sub : F ⊆ P
  large : P.card ≤ (m+1) * F.card
  ne : F.Nonempty
  pos : 0 < q
  tiny : q ≤ 1/100
  lower : exp (-window m) ≤ q^4
  positive : ∀ x, 0 < ν.f x
  entropy : ν.ent ≤ dim P * cost m * q^7
  bias : ∀ n ∈ F, q^4 ≤ moment ν.f n

theorem bias_from_rate {E : Set ℤ} (hs : (P : Set ℤ) ⊆ E) (hp : P.Nonempty) (hz : 0 ∉ P)
    (hr : Rate E m γ₀) : ∃ F q ν, Bias P F m q ν := by
  obtain ⟨μ,hμ⟩ := exists_efficient hs hr
  obtain ⟨j,hj,F,hF,hsize,hbias⟩ := hμ.select
  have hf : F.Nonempty := by
    by_contra! h
    simp [h] at hsize
    exact hp.ne_empty hsize
  let q := √(√(small m j))
  have hs0 := small_pos hj
  have hq : 0 < q := by unfold q; positivity
  have he : q^4 = small m j := by
    unfold q
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt hs0.le]
  have hg : 0 < gap m j := by unfold small at hs0; linarith only [hs0]
  have hu : q ≤ 1/100 := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by norm_num)
    rw [he,small]
    obtain ⟨n,hn⟩ := hf
    linarith only [(hbias n hn).trans ((μ (scale m j)).moment_le n)]
  refine ⟨F,q,μ (scale m j),hF,hsize,hf,hq,hu,by rw [he]; exact small_lb hj,
    hμ.pos _,cost_bound hj (dim_nonneg P) (hμ.ent_le hp hz hj)
      (Law.ent_nonneg _ (hμ.pos _)) hq.le he,?_⟩
  intro n hn
  rw [he,small]
  exact (div_le_self hg.le (by norm_num)).trans (hbias n hn)

end Green411
end
end

-- Dichotomy.Pivot
section
noncomputable section
open Finset MeasureTheory Real
open scoped Classical
namespace Green411

def win (s : Finset ℕ) (a : ℕ → ℤ) (δ : ℝ) (n : ℤ) (t : Finset ℕ) : Prop :=
  hit a δ n t ∨ ∃ i ∈ s, hit a δ n (insert i t)

variable {s t : Finset ℕ} {a : ℕ → ℤ} {F : Finset ℤ} {q δ : ℝ} {n : ℤ}

lemma win_prob (h : Trained F (q^4) s a) (hq : 0 < q) (hq' : q ≤ 1/100)
    (hn : n ∈ F) : 1/10 ≤ Cube.av s q (fun t => if win s a (q^4) n t then 1 else 0) := by
  have hq1 : q ≤ 1 := by linarith
  have hp : q^4 ≤ q := by
    simpa using pow_le_pow_of_le_one hq.le hq1 (by norm_num : (1:ℕ) ≤ 4)
  have he := h.hit_prob (by positivity) (hp.trans hq1) hn
  have hbig : (q^4)^3 < (Cube.av s (q^4) (flag a (q^4) n))^2 * q^3 := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) he 2) (by positivity))
    have hh := mul_lt_mul_of_pos_left (show q < 1/16 by linarith)
      (show 0 < q^11 by positivity)
    linarith only [hh]
  rcases Cube.one_coordinate (flag_event a (q^4) n) (by positivity) hp hq1 hbig with h0|h1
  · apply le_trans h0.le
    apply Cube.av_mono hq.le hq1
    intro t _
    by_cases ht : hit a (q^4) n t
    · simp [flag,win,ht]
    · simp [flag,ht]; split <;> norm_num
  · obtain ⟨i,hi,hh⟩ := h1
    apply le_trans hh.le
    apply Cube.av_mono hq.le hq1
    intro t _
    by_cases ht : hit a (q^4) n (insert i t)
    · have hwin : win s a (q^4) n t := Or.inr ⟨i,hi,ht⟩
      simp [Cube.inc,flag,ht,hwin]
    · simp [Cube.inc,flag,ht]; split <;> norm_num

def pivots (a : ℕ → ℤ) (s : Finset ℕ) :=
  insert 0 ((s.image a) ∪ s.image (fun i => -a i))

lemma pivots_count (a : ℕ → ℤ) (s : Finset ℕ) : (pivots a s).card ≤ 2*s.card + 1 := by
  refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq
    (two_mul _).symm)

lemma active_moment {i : ℕ} (hi : i ∉ t) (a : ℕ → ℤ) (n : ℤ) :
    moment (active a (insert i t)) n = moment (active a t) n +
      1/8 * (moment (active a t) (n+a i) + moment (active a t) (n-a i)) := by
  have he (x : T) : active a (insert i t) x * cosi n x =
      active a t x * cosi n x + 1/8 * (active a t x * cosi (n+a i) x +
        active a t x * cosi (n-a i) x) := by
    rw [active_insert a hi,lin]
    linear_combination (norm := ring) (active a t x / 4) * cosi_prod n (a i) x
  unfold moment
  simp_rw [he]
  rw [integral_add (int_cont (by have fActive := cont_active; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrfield := cont_field; have fPrangular := cont_angular; fun_prop)) (int_cont (by have fActive := cont_active; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrfield := cont_field; have fPrangular := cont_angular; fun_prop)),integral_const_mul,
    integral_add (int_cont (by have fActive := cont_active; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrfield := cont_field; have fPrangular := cont_angular; fun_prop)) (int_cont (by have fActive := cont_active; have fPrχ := cont_χ; have fPrcosi := cont_cosi; have fPrsini := cont_sini; have fPrpoly := cont_poly; have fPrraw := cont_raw; have fPrlin := cont_lin; have fPrriesz := cont_riesz; have fPrfield := cont_field; have fPrangular := cont_angular; fun_prop))]

lemma hit_unshifted (h : hit a δ n t) (hd : 0 < δ) (s : Finset ℕ) :
    ∃ b ∈ pivots a s, hit a (δ/2) (n-b) t := by
  obtain ⟨r,hr,hr'⟩ := h
  refine ⟨0,mem_insert_self _ _,?_⟩
  rw [sub_zero]
  exact ⟨r,hr,(mul_le_mul_of_nonneg_right (by linarith) (active_mass a r).le).trans hr'⟩

lemma win_residual (h : win s a δ n t) (hd : 0 < δ) :
    ∃ b ∈ pivots a s, hit a (δ/2) (n-b) t := by
  rcases h with h|⟨i,hi,r,hr,hr'⟩
  · exact hit_unshifted h hd s
  by_cases hir : i ∈ r
  · let u := r.erase i
    have hut : u ⊆ t := by
      intro j hj
      obtain ⟨hj1,hj2⟩ := mem_erase.mp hj
      exact (mem_insert.mp (hr hj2)).resolve_left hj1
    have hu : i ∉ u := notMem_erase _ _
    have he : r = insert i u := (insert_erase hir).symm
    rw [he,active_moment hu] at hr'
    have hmass := (active_ratio a hu).1
    by_contra! hfail
    have hv (b : ℤ) (hb : b ∈ pivots a s) :
        moment (active a u) (n-b) < δ/2/4 * mass (active a u) :=
      lt_of_not_ge (fun e => hfail b hb ⟨u,hut,e⟩)
    have h1 := hv 0 (mem_insert_self _ _)
    have h2 := hv (a i) (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem a hi)))
    have h3 := hv (-a i) (mem_insert_of_mem (mem_union_right _
      (mem_image_of_mem (fun j => -a j) hi)))
    rw [sub_zero] at h1
    rw [sub_neg_eq_add] at h3
    linarith only [h1,h2,h3,hr',mul_le_mul_of_nonneg_left hmass hd.le,
      mul_pos hd (active_mass a u)]
  · have hrt : r ⊆ t := by
      intro j hj
      exact (mem_insert.mp (hr hj)).resolve_left (by rintro rfl; contradiction)
    exact hit_unshifted ⟨r,hrt,hr'⟩ hd s

theorem sample_residual (h : Trained F (q^4) s a) (hf : F.Nonempty) (hz : 0 ∉ F)
    (hq : 0 < q) (hq' : q ≤ 1/100) :
    ∃ t ⊆ s, (t.card:ℝ) ≤ 20 * (q * s.card) ∧ ∃ U ⊆ F, F.card ≤ 20 * U.card ∧
      ∀ n ∈ U, ∃ b ∈ pivots a s, hit a (q^4/2) (n-b) t := by
  have hs : (0:ℝ) < s.card := by exact_mod_cast (h.nonempty hf hz (by positivity)).card_pos
  obtain ⟨t,ht,ht',hu⟩ := Cube.exists_good F hf s hq.le (by linarith)
    (mul_pos hq hs) (win s a (q^4)) (fun _ hn => win_prob h hq hq' hn)
  refine ⟨t,ht,ht',F.filter (fun n => win s a (q^4) n t),filter_subset _ _,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num),mul_comm] at hu
    exact_mod_cast hu
  · exact fun _ hn => win_residual (mem_filter.mp hn).2 (by positivity)

end Green411
end
end

-- Dichotomy.Clusters
section
noncomputable section
open Finset MeasureTheory Real
open scoped Classical
namespace Green411

def radius (m : ℕ) := exp (10 * window m)
lemma window_big (m : ℕ) : 20000 ≤ window m := by unfold window; linarith [Nat.cast_nonneg (α := ℝ) m]
lemma radius_large (m : ℕ) : 2 ≤ radius m := by
  unfold radius
  linarith only [window_big m,add_one_le_exp (10*window m)]

lemma cost_le_exp (m : ℕ) : cost m ≤ exp (3*window m) := by
  have he : window m ≤ exp (window m) := by linarith only [add_one_le_exp (window m)]
  have he' : exp (-γ₀*m) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr γ₀_pos.le) (by positivity))
  unfold cost
  refine le_trans (mul_le_of_le_one_right (by positivity) he') ?_
  have hw : 0 ≤ window m := by linarith only [window_big m]
  have h3 := pow_le_pow_left₀ hw he 3
  rw [← exp_nat_mul] at h3
  push_cast at h3
  refine le_trans ?_ h3
  unfold window
  nlinarith only [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m:ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3]

lemma slope_upper (m : ℕ) : slope (2*radius m) ≤ 30*window m := by
  unfold slope radius
  rw [← mul_assoc,log_mul (by norm_num) (exp_pos _).ne',log_exp]
  linarith only [window_big m,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4*2)]

lemma expense {m : ℕ} {d q : ℝ} (hd : 1/2 ≤ d) (hq : 0 < q) (hq' : q ≤ 1)
    (hl : exp (-window m) ≤ q^4) {s : Finset ℕ}
    (hs : q*s.card ≤ 32*d*cost m) (a : ℕ → ℤ) :
    40 * ((m:ℝ)+1) * ((pivots a s).card:ℝ) * m ≤ radius m * d := by
  let L := window m
  have hd0 : 0 ≤ d := by linarith
  have ho : exp (-L) ≤ q := hl.trans (by
    simpa using pow_le_pow_of_le_one hq.le hq' (by norm_num : (1:ℕ) ≤ 4))
  have hs' : (s.card:ℝ) ≤ 32*d * exp (4*L) := by
    apply le_of_mul_le_mul_left _ (exp_pos (-L))
    calc
      _ ≤ q*s.card := by gcongr
      _ ≤ 32*d*cost m := hs
      _ ≤ 32*d*exp (3*L) := mul_le_mul_of_nonneg_left (cost_le_exp m) (by positivity)
      _ = exp (-L) * (32*d * exp (4*L)) := by
        rw [mul_left_comm,← exp_add]
        congr 2
        ring
  have hL : 20000 ≤ L := window_big _
  have hb : ((pivots a s).card:ℝ) ≤ 66*d * exp (4*L) := by
    have hh : ((pivots a s).card:ℝ) ≤ 2*(s.card:ℝ) + 1 := by exact_mod_cast pivots_count a s
    have hl' : 1 ≤ exp (4*L) := one_le_exp (by linarith)
    linarith only [hh,hs',le_trans hd (le_mul_of_one_le_right hd0 hl')]
  have he : 40 * ((m:ℝ)+1) * 66 * m ≤ exp (6*L) := by
    have hm : 40 * ((m:ℝ)+1) * 66 ≤ exp (3*L) := by
      have hh := add_one_le_exp (3*L)
      unfold L window at *
      linarith only [hh,Nat.cast_nonneg (α := ℝ) m]
    have hn : (m:ℝ) ≤ exp (3*L) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [show 6*L = 3*L+3*L by ring,exp_add]
    exact mul_le_mul hm hn (by positivity) (exp_pos _).le
  calc
    _ ≤ 40 * ((m:ℝ)+1) * (66*d * exp (4*L)) * m := by gcongr
    _ = (40 * ((m:ℝ)+1) * 66 * m) * exp (4*L) * d := by ring
    _ ≤ exp (6*L) * exp (4*L) * d := by gcongr
    _ = _ := by rw [← exp_add,show 6*L + 4*L = 10*L by ring]; rfl

lemma prune {U B : Finset ℤ} {m : ℕ} (C : ℤ → Finset ℤ)
    (hc : ∀ b, C b ⊆ U) (hu : ∀ n ∈ U, ∃ b ∈ B, n ∈ C b)
    (hs : 2 * B.card * m ≤ U.card) :
    ∃ V ⊆ U, U.card ≤ 2 * V.card ∧
      ∀ n ∈ V, ∃ b ∈ B, n ∈ C b ∧ m ≤ (C b).card := by
  let D := B.filter (fun b => m ≤ (C b).card)
  let V := D.biUnion C
  have hv : V ⊆ U := by
    intro n hn
    obtain ⟨b,_,h⟩ := mem_biUnion.mp hn
    exact hc b h
  refine ⟨V,hv,?_,?_⟩
  · have hh : U \ V ⊆ (B \ D).biUnion C := by
      intro n hn
      obtain ⟨hn1,hn2⟩ := mem_sdiff.mp hn
      obtain ⟨b,hb,hb'⟩ := hu n hn1
      exact mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨hb,fun e => hn2
        (mem_biUnion.mpr ⟨b,e,hb'⟩)⟩,hb'⟩
    have hsm (b : ℤ) (hb : b ∈ B \ D) : (C b).card ≤ m := by
      obtain ⟨hb1,hb2⟩ := mem_sdiff.mp hb
      exact (lt_of_not_ge (fun e => hb2 (mem_filter.mpr ⟨hb1,e⟩))).le
    have hcnt := (card_le_card hh).trans (card_biUnion_le.trans
      (sum_le_sum (g := fun _ => m) hsm))
    rw [sum_const,smul_eq_mul] at hcnt
    have hcnt' := hcnt.trans (Nat.mul_le_mul_right m (card_le_card sdiff_subset))
    have he := card_sdiff_add_card_eq_card hv
    rw [mul_assoc] at hs
    omega
  · intro n hn
    obtain ⟨b,hb,hbn⟩ := mem_biUnion.mp hn
    exact ⟨b,(mem_filter.mp hb).1,hbn,(mem_filter.mp hb).2⟩

end Green411
end
end

