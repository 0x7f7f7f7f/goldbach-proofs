import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalPairSelection
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalExchangeBounds
-- SPDX-License-Identifier: Apache-2.0

section
/-! Sign-compatible reduction of polynomials to products of linear factors
vanishing on sample points. No distinctness assumption on the samples. -/

namespace HeckeShadow.Ray

open Polynomial Finset

noncomputable section

def poly (T : Finset ℝ) : ℝ[X] := ∏ z ∈ T, (X - C z)

theorem degree (T : Finset ℝ) : (poly T).natDegree = T.card :=
  natDegree_finsetProd_X_sub_C_eq_card T (fun z => z)

theorem at_point (T : Finset ℝ) (z : ℝ) : eval z (poly T) = ∏ y ∈ T, (z-y) := by
  simp only [poly,eval_prod,eval_sub,eval_X,eval_C]

theorem vanishes (T : Finset ℝ) (z : ℝ) : eval z (poly T) = 0 ↔ z ∈ T := by
  rw [at_point,prod_eq_zero_iff]
  simp [sub_eq_zero]

def alive (S : Finset ℕ) (x : ℕ → ℝ) (f : ℝ[X]) := S.filter fun i => eval (x i) f ≠ 0

def zeros (S : Finset ℕ) (x : ℕ → ℝ) (f : ℝ[X]) :=
  (S.image x).filter fun z => eval z f = 0

variable {S : Finset ℕ} {x : ℕ → ℝ} {f : ℝ[X]}

theorem zero_card (h : (alive S x f).Nonempty) :
    (zeros S x f).card ≤ f.natDegree := by
  obtain ⟨i,hi⟩ := h
  have hn := (mem_filter.mp hi).2
  have hne : f ≠ 0 := by rintro rfl; exact hn (eval_zero)
  apply card_le_degree_of_subset_roots
  intro z hz
  exact (mem_roots hne).mpr (mem_filter.mp (show z ∈ zeros S x f from hz)).2

theorem at_zero {i : ℕ} (hi : i ∈ S) :
    eval (x i) (poly (zeros S x f)) = 0 ↔ eval (x i) f = 0 := by
  rw [vanishes,zeros,mem_filter]
  exact and_iff_right (mem_image_of_mem x hi)

def quotient (x : ℕ → ℝ) (f g : ℝ[X]) (i : ℕ) := eval (x i) g / eval (x i) f

theorem ratio_eq {g : ℝ[X]} {i : ℕ}
    (hi : i ∈ S) (hg : ∀ j ∈ S, eval (x j) f = 0 → eval (x j) g = 0) :
    eval (x i) g = quotient x f g i * eval (x i) f := by
  by_cases he : eval (x i) f = 0
  · rw [he,hg _ hi he,mul_zero]
  rw [quotient,div_mul_cancel₀ _ he]

theorem smaller {g u : ℝ[X]} {j : ℕ} (hj : j ∈ alive S x f)
    (hg : ∀ i ∈ S, eval (x i) f = 0 → eval (x i) g = 0)
    (he : ∀ i ∈ S, eval (x i) u = 0 ↔
      eval (x i) g = quotient x f g j * eval (x i) f) :
    (alive S x u).card < (alive S x f).card := by
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,fun hz => hn ((he _ hi).mpr (by rw [hg _ hi hz,hz,mul_zero]))⟩
  intro hs
  have hi := (mem_filter.mp hj).1
  exact (mem_filter.mp (hs hj)).2 ((he _ hi).mpr (ratio_eq hi hg))

theorem same_sign {a b u v : ℝ} (ha : a ≤ v) (hb : v ≤ b) :
    |v*u-a*u| + |b*u-v*u| = (b-a)*|u| := by
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonneg (sub_nonneg.mpr hb)]
  ring

end

end HeckeShadow.Ray
end

section
/-! Reduction of every sign-linear inequality to a finite list of monic
polynomials and their negatives. -/

namespace HeckeShadow.Ray

open Polynomial Finset

noncomputable section

def score (S : Finset ℕ) (x c b : ℕ → ℝ) (f : ℝ[X]) :=
  ∑ i ∈ S, (c i * eval (x i) f + b i * |eval (x i) f|)

def Tests (S : Finset ℕ) (x c b : ℕ → ℝ) (d : ℕ) :=
  ∀ T ⊆ S.image x, T.card ≤ d →
    score S x c b (poly T) ≤ 0 ∧ score S x c b (-poly T) ≤ 0

variable {S : Finset ℕ} {x c b : ℕ → ℝ} {d : ℕ} {f g : ℝ[X]}

theorem scale_score (c b : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ i ∈ S, eval (x i) g = a * eval (x i) f) :
    score S x c b g = a * score S x c b f := by
  rw [score,score,mul_sum]
  exact sum_congr rfl fun i hi => by rw [he i hi,abs_mul,abs_of_nonneg ha]; ring

theorem proportional {a : ℝ} (ha : a ≠ 0)
    (he : ∀ i ∈ S, eval (x i) g = a * eval (x i) f)
    (h : score S x c b g ≤ 0 ∧ score S x c b (-g) ≤ 0) :
    score S x c b f ≤ 0 := by
  rcases lt_or_gt_of_ne ha with hl|hr
  · have hh (i) (hi : i ∈ S) : eval (x i) (-g) = -a * eval (x i) f := by
      rw [eval_neg,he i hi,neg_mul]
    have hz := h.2
    rw [scale_score c b (neg_nonneg.mpr hl.le) hh] at hz
    exact nonpos_of_mul_nonpos_right hz (neg_pos.mpr hl)
  have hz := h.1
  rw [scale_score c b hr.le he] at hz
  exact nonpos_of_mul_nonpos_right hz hr

theorem split_score (c b : ℕ → ℝ) {a u : ℝ}
    (hg : ∀ i ∈ S, eval (x i) f = 0 → eval (x i) g = 0)
    (he : ∀ i ∈ alive S x f, a ≤ quotient x f g i ∧ quotient x f g i ≤ u) :
    score S x c b (g - C a * f) + score S x c b (C u * f - g) =
      (u-a)*score S x c b f := by
  unfold score
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [eval_sub,eval_mul,eval_C]
  by_cases hn : eval (x i) f = 0
  · simp [hg i hi hn,hn]
  have ht := he i (mem_filter.mpr ⟨hi,hn⟩)
  rw [ratio_eq hi hg]
  linear_combination b i * (same_sign (u := eval (x i) f) ht.1 ht.2)

set_option maxHeartbeats 500000 in
theorem Tests.all (h : Tests S x c b d) {f : ℝ[X]} (hf : f.natDegree ≤ d) :
    score S x c b f ≤ 0 := by
  classical
  by_contra! hbad
  let bad := fun n : ℕ => ∃ f : ℝ[X], f.natDegree ≤ d ∧ 0 < score S x c b f ∧
    (alive S x f).card = n
  have hw : ∃ n, bad n := ⟨_,f,hf,hbad,rfl⟩
  obtain ⟨f,hf,hbad,hsize⟩ := Nat.find_spec hw
  have hh : (alive S x f).Nonempty := by
    by_contra hn
    have he (i) (hi : i ∈ S) : eval (x i) f = 0 := by
      by_contra hv
      exact hn ⟨i,mem_filter.mpr ⟨hi,hv⟩⟩
    exact hbad.ne (sum_eq_zero fun i hi => by simp [he i hi]).symm
  let g := poly (zeros S x f)
  have hg (i) (hi : i ∈ S) : eval (x i) f = 0 → eval (x i) g = 0 := (at_zero hi).mpr
  have hc := (zero_card hh).trans hf
  have hd : g.natDegree ≤ d := (degree _).le.trans hc
  obtain ⟨i,hi,hl⟩ := (alive S x f).exists_min_image (quotient x f g) hh
  obtain ⟨j,hj,hr⟩ := (alive S x f).exists_max_image (quotient x f g) hh
  let a := quotient x f g i
  let u := quotient x f g j
  have hi' := (mem_filter.mp hi).1
  rcases (hl j hj).eq_or_lt with he|he
  · have ha : a ≠ 0 := div_ne_zero (mt (at_zero hi').mp (mem_filter.mp hi).2) (mem_filter.mp hi).2
    apply hbad.not_ge
    apply proportional (g := g) ha _ (h _ (filter_subset _ _) hc)
    intro k hk
    by_cases hn : eval (x k) f = 0
    · rw [hg k hk hn,hn,mul_zero]
    have hv : k ∈ alive S x f := mem_filter.mpr ⟨hk,hn⟩
    exact (ratio_eq hk hg).trans (congrArg (· * eval (x k) f)
      (le_antisymm ((hr k hv).trans_eq he.symm) (hl k hv)))
  have hmin (q : ℝ[X]) (hq : q.natDegree ≤ d) (ht : (alive S x q).card < (alive S x f).card) :
      score S x c b q ≤ 0 := by
    by_contra! hz
    exact (ht.trans_eq hsize).not_ge (Nat.find_min' hw ⟨q,hq,hz,rfl⟩)
  have h₁ := hmin (g - C a * f) ((natDegree_sub_le _ _).trans
    (max_le hd ((natDegree_C_mul_le _ _).trans hf))) (smaller hi hg fun k _ => by
      rw [eval_sub,eval_mul,eval_C,sub_eq_zero])
  have h₂ := hmin (C u * f - g) ((natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans hf) hd)) (smaller hj hg fun k _ => by
      rw [eval_sub,eval_mul,eval_C,sub_eq_zero,eq_comm])
  have hs := add_nonpos h₁ h₂
  rw [split_score c b hg (fun k hk => ⟨hl k hk,hr k hk⟩)] at hs
  exact (mul_pos (sub_pos.mpr he) hbad).not_ge hs

theorem tests_iff : Tests S x c b d ↔ ∀ f : ℝ[X], f.natDegree ≤ d → score S x c b f ≤ 0 := by
  refine ⟨fun h _ hf => h.all hf,fun h T _ hc => ?_⟩
  exact ⟨h _ ((degree T).le.trans hc),h _ (by rw [natDegree_neg,degree]; exact hc)⟩

end

end HeckeShadow.Ray
end

section
/-! Every dual direction on one residue class comes from a polynomial.
Conversely its monomial identities test every polynomial in the degree range. -/

namespace HeckeShadow.Ray

open Module Polynomial Finset

noncomputable section

abbrev Vec (d : ℕ) := Fin (d+1) → ℝ

def row (x w : ℕ → ℝ) (d i : ℕ) (k : Fin (d+1)) := w i * x i ^ k.val

def place (a : Fin 30) (d : ℕ) : Vec d →ₗ[ℝ] (Fin 30 × Fin (d+1) → ℝ) where
  toFun u j := if a.val = j.1.val then u j.2 else 0
  map_add' := by intro u v; ext j; simp; split <;> simp
  map_smul' := by intro c u; ext j; simp

variable {d : ℕ} {S : Finset ℕ} {x w : ℕ → ℝ}

theorem dual_row (x w : ℕ → ℝ) (f : Dual ℝ (Vec d)) :
    ∃ q : ℝ[X], q.natDegree ≤ d ∧ ∀ i, f (row x w d i) = w i * eval (x i) q := by
  let e := Pi.basisFun ℝ (Fin (d+1))
  refine ⟨∑ k : Fin (d+1), C (f (e k)) * X ^ k.val,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)
  intro i
  have he := congrArg f (e.sum_repr (row x w d i))
  rw [← he,map_sum,eval_finsetSum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [e,map_smul,smul_eq_mul,Pi.basisFun_repr,eval_mul,eval_C,eval_pow,eval_X,row]
  ring

theorem dual_part (S : Finset ℕ) (a : Fin 30) (f : Dual ℝ (Fin 30 × Fin (d+1) → ℝ)) :
    ∃ q : ℝ[X], q.natDegree ≤ d ∧ ∀ i ∈ part S a, f (features d i) = wt i * eval (val i) q := by
  obtain ⟨q,hq,he⟩ := dual_row val wt (f.comp (place a d))
  refine ⟨q,hq,fun i hi => ?_⟩
  rw [← he i,LinearMap.comp_apply]
  apply congrArg f
  ext j
  simp only [features,(mem_filter.mp hi).2,place,LinearMap.coe_mk,AddHom.coe_mk,row]

theorem test_extend {h : ℕ → ℝ}
    (hm : ∀ k ≤ d, (∑ i ∈ S, h i * w i * x i ^ k) = ∑ i ∈ S, w i * x i ^ k)
    {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    (∑ i ∈ S, h i * w i * eval (x i) q) = ∑ i ∈ S, w i * eval (x i) q := by
  have he := q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)
  conv_lhs => arg 2; ext; rw [he]
  conv_rhs => arg 2; ext; rw [he]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,mul_sum]
  rw [sum_comm,sum_comm (s := S)]
  refine sum_congr rfl fun k hk => ?_
  convert congrArg (q.coeff k * ·) (hm k (Nat.le_of_lt_succ (mem_range.mp hk))) using 1 <;>
    rw [mul_sum] <;> exact sum_congr rfl fun i hi => by ring

end

end HeckeShadow.Ray
end

section
/-! Exact computation of the influence predicate using products of
distances to subsets of the observed normalized coefficients. -/

namespace HeckeShadow.Ray

open Module Polynomial Finset Balance

noncomputable section

def total (S : Finset ℕ) (q : ℝ[X]) := ∑ j ∈ S, wt j * |eval (val j) q|

def amplitude (T : Finset ℝ) (i : ℕ) := wt i * ∏ z ∈ T, |val i-z|

def spike (S : Finset ℕ) (i d K : ℕ) :=
  ∃ T ⊆ S.image val, T.card ≤ d ∧ (∑ j ∈ S, amplitude T j) < K * amplitude T i

variable {S : Finset ℕ} {i d K : ℕ} {q : ℝ[X]}

def charge (i K j : ℕ) := (if j = i then (K:ℝ)*wt i else 0) - wt j

theorem charge_eq (hi : i ∈ S) (K : ℕ) (q : ℝ[X]) :
    score S val (fun _ => 0) (charge i K) q =
      K * (wt i * |eval (val i) q|) - total S q := by
  simp only [score,charge,zero_mul,zero_add,sub_mul,ite_mul,Finset.sum_sub_distrib,
    total,sum_ite_eq',hi,↓reduceIte,mul_assoc]

theorem amplitude_eq (T : Finset ℝ) (i : ℕ) :
    wt i * |eval (val i) (poly T)| = amplitude T i := by
  rw [amplitude,at_point,abs_prod]

theorem spike_iff (hi : i ∈ S) :
    spike S i d K ↔ ∃ q : ℝ[X], q.natDegree ≤ d ∧ total S q < K * (wt i * |eval (val i) q|) := by
  constructor
  · rintro ⟨T,_,ht,h⟩
    exact ⟨poly T,(degree T).le.trans ht,by simpa only [total,amplitude_eq]⟩
  rintro ⟨q,hq,h⟩
  by_contra hn
  have ht : Tests S val (fun _ => 0) (charge i K) d := by
    intro T hT hd
    have hh := le_of_not_gt (fun h => hn ⟨T,hT,hd,h⟩)
    rw [charge_eq hi,charge_eq hi]
    simp only [total,eval_neg,abs_neg,amplitude_eq,sub_nonpos]
    exact ⟨hh,hh⟩
  have hle := ht.all hq
  rw [charge_eq hi,sub_nonpos] at hle
  exact h.not_ge hle

def query (q : ℝ[X]) (a : Fin 30) (d : ℕ) : Dual ℝ (Fin 30 × Fin (d+1) → ℝ) where
  toFun u := ∑ k : Fin (d+1), q.coeff k.val * u (a,k)
  map_add' := by intro u v; simp [mul_add,sum_add_distrib]
  map_smul' := by intro c u; simp [mul_sum,mul_left_comm]

theorem query_eval {a : Fin 30} {j : ℕ} (hq : q.natDegree ≤ d) :
    query q a d (features d j) =
      if j % 30 = a.val then wt j * eval (val j) q else 0 := by
  simp only [query,LinearMap.coe_mk,AddHom.coe_mk,features]
  split_ifs with ha
  · have he := q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)
    conv_rhs => rw [he,eval_finsetSum,Finset.sum_range,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [eval_mul,eval_C,eval_pow,eval_X]
    ring
  simp

theorem query_total (S : Finset ℕ) (a : Fin 30) (hq : q.natDegree ≤ d) :
    mass S (features d) (query q a d) = total (part S a) q := by
  rw [mass,total,part,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [query_eval hq]
  split
  · rw [abs_mul,abs_of_nonneg (show 0 ≤ wt j from Real.log_natCast_nonneg j)]
  exact abs_zero

theorem influence_iff :
    i ∈ influential S (features d) K ↔ i ∈ S ∧ spike (part S (tag i)) i d K := by
  rw [mem_influential]
  refine and_congr_right fun hi => ?_
  have hh : i ∈ part S (tag i) := mem_filter.mpr ⟨hi,rfl⟩
  rw [spike_iff hh]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨q,hq,he⟩ := dual_part S (tag i) f
    refine ⟨q,hq,?_⟩
    have hm : total (part S (tag i)) q = mass (part S (tag i)) (features d) f := by
      refine sum_congr rfl fun j hj => ?_
      rw [he _ hj,abs_mul,abs_of_nonneg (show 0 ≤ wt j from Real.log_natCast_nonneg j)]
    rw [he _ hh,abs_mul,abs_of_nonneg (show 0 ≤ wt i from Real.log_natCast_nonneg i)] at hf
    exact (hm.le.trans (mass_le (filter_subset _ _) _ _)).trans_lt hf
  rintro ⟨q,hq,h⟩
  refine ⟨query q (tag i) d,?_⟩
  rw [query_total _ _ hq,query_eval hq,ite_eq_left (show i % 30 = (tag i).val from rfl),
    abs_mul,abs_of_nonneg (show 0 ≤ wt i from Real.log_natCast_nonneg i)]
  exact h

end

end HeckeShadow.Ray
end

section
/-! Any failure forces two product inequalities, one in each reflected
class. The only exception is a corresponding single test at the midpoint. -/

namespace HeckeShadow.Ray

open Module Finset Balance

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {P : Finset ℕ} {n K L : ℕ} {v : ℕ → V}

omit [FiniteDimensional ℝ V] in
theorem light (h : 24 * P.card ≤ L) (hL : 0 < L)
    {Q : Finset ℕ} (hs : P ⊆ Q)
    (hl : ∀ i ∈ P, i ∉ influential Q v L)
    {f : Dual ℝ V} (hf : mass Q v f = 1) :
    mass P v f ≤ 1/24 := by
  have ht : (24:ℝ) * P.card ≤ L := by exact_mod_cast h
  have hu := low_total hs hl hf
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < L by positivity)
  linarith only [ht,hu]

theorem mirror (hp : ∀ i ∈ P, i ≤ n) (hK : 0 < K)
    (hr : 64 * finrank ℝ V ≤ K) (hL : 24 * (K * finrank ℝ V + 1) ≤ L)
    (h : ¬ Exact n P v) :
    (∃ i ∈ influential P v 24, i+i = n) ∨
    (∃ i ∈ influential P v K, ∃ j ∈ influential P v L, i ≠ j ∧ i+j = n) := by
  by_contra hn
  apply h
  apply small_partners hp hK hr
  intro f hf
  let D := forbidden n P (influential P v K)
  let F := fixedPoints n P
  have hs : D ⊆ P := filter_subset _ _
  have ht : F ⊆ D := fun i hi => mem_filter.mpr
    ⟨(mem_filter.mp hi).1,Or.inr (mem_filter.mp hi).2⟩
  have hc : 24 * (D \ F).card ≤ L := by
    refine le_trans (Nat.mul_le_mul_left 24 ?_) hL
    exact (card_le_card sdiff_subset).trans ((card_forbidden hp).trans
      (Nat.add_le_add_right (inf_card P v K) 1))
  have h₁ : mass (D \ F) v f ≤ 1/24 := by
    apply light hc (by omega) (sdiff_subset.trans hs) _ hf
    intro j hj hh
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    obtain ⟨hj,hjK⟩ := mem_filter.mp hj
    have he : j ≠ n-j := fun he => hj' (mem_filter.mpr ⟨hj,he⟩)
    exact hn (Or.inr ⟨n-j,hjK.resolve_right he,j,hh,Ne.symm he,Nat.sub_add_cancel (hp j hj)⟩)
  have h₂ : mass F v f ≤ 1/24 := by
    apply light (L := 24) (by simpa using fixed_card hp) (by decide) (ht.trans hs) _ hf
    intro i hi hh
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact hn (Or.inl ⟨i,hh,by have := hp _ hi; omega⟩)
  have he : mass (D \ F) v f + mass F v f = mass D v f := sum_sdiff ht
  change mass D v f ≤ 1/12
  linarith only [h₁,h₂,he]

def secondBound (d : ℕ) := 24 * (sensitivity d * (30 * (d+1)) + 1)

def peak (n K i : ℕ) := i ∈ primes n ∧ spike (part (primes n) (tag i)) i (order n) K

def obstruction (n : ℕ) : Prop :=
  (∃ i, peak n 24 i ∧ i+i = n) ∨
    ∃ i, peak n (sensitivity (order n)) i ∧
      ∃ j, peak n (secondBound (order n)) j ∧ i ≠ j ∧ i+j = n

theorem must_peak (h : ¬ goal n) : obstruction n := by
  let d := order n
  have he : finrank ℝ (Rows d) = 30 * (d+1) := by
    simp only [Rows,finrank_pi,Fintype.card_prod,Fintype.card_fin]
  have hr : 64 * finrank ℝ (Rows d) ≤ sensitivity d := by
    rw [he,sensitivity]; omega
  have hL : 24 * (sensitivity d * finrank ℝ (Rows d) + 1) ≤ secondBound d := by
    rw [he]; exact le_rfl
  have hv : ¬ Exact n (primes n) (features d) := fun hv => h (feature_goal le_rfl hv)
  have hh := mirror (fun _ hp => prime_le hp) (by unfold sensitivity; positivity) hr hL hv
  simpa only [influence_iff,obstruction,peak,d] using hh

end

end HeckeShadow.Ray
end
