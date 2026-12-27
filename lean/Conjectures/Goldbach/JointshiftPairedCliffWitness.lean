import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet
import Conjectures.Goldbach.RoughFifthJointExceptions
import Conjectures.Goldbach.RoughSiftedPrimeReflectionWithUniformSubtraction

-- Adapted from the second moment argument in Conjectures.Goldbach.FocusCommonCompositeShadows
-- by the Goldbach-Proofs contributors, Apache-2.0. Changed the window and constants for J10.
open Finset in
private theorem j10Overlap (n : ℕ) (hn : 0 < (n:ℝ)) (J : Finset ℕ)
    (A : ℕ → Finset ℕ) (t : ℝ) (ht : 0 < t) (hj : 4*t^2 ≤ (J.card:ℝ))
    (sub : ∀ i ∈ J, A i ⊆ range n)
    (big : ∀ i ∈ J, (n:ℝ) ≤ t * (A i).card) :
    ∃ j ∈ J, ∃ k ∈ J, j < k ∧ (n:ℝ) ≤ 4*t^2 * (A j ∩ A k).card := by
  classical
  let f := fun (x i : ℕ) => if x ∈ A i then (1:ℝ) else 0
  let w := fun x => ∑ i ∈ J, f x i
  have col (i) (hi : i ∈ J) : ∑ x ∈ range n, f x i = ((A i).card:ℝ) := by
    have h : (range n).filter (· ∈ A i) = A i := by
      ext x
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hx => sub i hi hx
    simp only [f, ← sum_filter, h, sum_const, nsmul_eq_mul, mul_one]
  have cross (i j) (hi : i ∈ J) :
      ∑ x ∈ range n, f x i * f x j = ((A i ∩ A j).card:ℝ) := by
    have h : (range n).filter (· ∈ A i ∩ A j) = A i ∩ A j := by
      ext x
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hx => sub i hi (mem_inter.mp hx).1
    have e (x) : f x i * f x j = if x ∈ A i ∩ A j then (1:ℝ) else 0 := by
      by_cases a : x ∈ A i <;> simp [f,a]
    simp only [e, ← sum_filter, h, sum_const, nsmul_eq_mul, mul_one]
  have lower : (J.card:ℝ) * n ≤ t * ∑ x ∈ range n, w x := by
    unfold w
    rw [sum_comm, mul_sum]
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s:=J) (fun i hi => (big i hi).trans_eq
        (congrArg (t * ·) (col i hi).symm)))
  have cs := sq_sum_le_card_mul_sum_sq (s := range n) (f := w)
  rw [card_range] at cs
  have dl : 4 * ((J.card:ℝ)*n)^2 ≤ n * (4*t^2 * ∑ x ∈ range n, w x ^ 2) := by
    calc
      _ ≤ 4 * (t * ∑ x ∈ range n, w x)^2 := by gcongr
      _ = 4*t^2 * (∑ x ∈ range n, w x)^2 := by ring
      _ ≤ 4*t^2 * (n * ∑ x ∈ range n, w x^2) := by gcongr
      _ = _ := by ring
  by_contra! hbad
  have bound (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj' : j ∈ J) :
      4*t^2 * (∑ x ∈ range n, f x i * f x j) ≤
        n + (if j=i then 4*t^2*(n:ℝ) else 0) := by
    rw [cross i j hi]
    by_cases e : j=i
    · subst j
      simp only [inter_self, ite_true]
      refine le_trans ?_ (le_add_of_nonneg_left hn.le)
      have hcard := card_le_card (sub i hi)
      rw [card_range] at hcard
      gcongr
    rw [ite_eq_right e, add_zero]
    rcases lt_or_gt_of_ne e with hij|hij
    · rw [inter_comm]
      exact (hbad j hj' i hi hij).le
    exact (hbad i hi j hj' hij).le
  have up : 4*t^2 * (∑ x ∈ range n, w x ^ 2) ≤
      J.card * ((J.card:ℝ) * n + 4*t^2*n) := by
    have h := sum_le_sum (s:=J) (fun i hi => sum_le_sum (s:=J) (bound i hi))
    have e : (∑ x ∈ range n, w x ^ 2) =
        ∑ i ∈ J, ∑ j ∈ J, ∑ x ∈ range n, f x i * f x j := by
      simp only [w, sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun i _ => sum_comm)
    rw [e]
    simp only [mul_sum] at h ⊢
    refine h.trans ?_
    have e' (i : ℕ) (hi : i ∈ J) :
        (∑ j ∈ J, ((n:ℝ) + (if j=i then 4*t^2*(n:ℝ) else 0))) =
          (J.card:ℝ) * n + 4*t^2*n := by simp [sum_add_distrib, hi]
    rw [sum_congr rfl e',sum_const,nsmul_eq_mul]
  have hm : 0 < (J.card:ℝ) := lt_of_lt_of_le (by positivity) hj
  have h := dl.trans (mul_le_mul_of_nonneg_left up hn.le)
  have h' := mul_le_mul_of_nonneg_right hj (show 0 ≤ (J.card:ℝ)*n^2 by positivity)
  nlinarith only [h,h',show 0 < ((J.card:ℝ)*n)^2 by positivity]


def j10Central (n : ℕ) := (Finset.range n).filter fun x =>
  x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ (n-x).Prime

theorem j10Pair (n : ℕ) (hn : 0 < (n:ℝ)) (hl : 0 < Real.log n)
    (hmiss : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q)
    (J : Finset ℕ) (hj : 10000 * Real.log n ^ 4 ≤ (J.card:ℝ))
    (hsmall : ∀ i ∈ J, 0 < i ∧ 4*i ≤ n)
    (hbig : ∀ i ∈ J, (n:ℝ) ≤ 50 * Real.log n ^ 2 * ((j10Central (n+2*i)).card:ℝ)) :
    ∃ j ∈ J, ∃ k ∈ J, j < k ∧
      let X := (j10Central (n+2*j) ∩ j10Central (n+2*k)).filter fun x =>
        ¬ (n-x).Prime ∧ (n-x).Coprime (2*j*k)
      (n:ℝ) ≤ 10000 * (X.card:ℝ) * (Real.log n)^4 := by
  classical
  let A := fun i : ℕ => j10Central (n+2*i)
  have sub (i : ℕ) (hi : i ∈ J) : A i ⊆ Finset.range n := by
    intro x hx
    have hu := (Finset.mem_filter.mp hx).2.2.2.1
    have hi' := (hsmall i hi).2
    exact Finset.mem_range.mpr (by omega)
  have hj' : 4 * (50 * Real.log n ^ 2)^2 ≤ (J.card:ℝ) := by
    convert hj using 1
    ring
  obtain ⟨j,hjJ,k,hkJ,hjk,hcard⟩ :=
    j10Overlap n hn J A _ (by positivity) hj' sub hbig
  refine ⟨j, hjJ, k, hkJ, hjk, ?_⟩
  have filt (x : ℕ) (hx : x ∈ A j ∩ A k) :
      ¬ (n-x).Prime ∧ (n-x).Coprime (2*j*k) := by
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hx
    have hxn := Finset.mem_range.mp (sub j hjJ h1)
    obtain ⟨_,hxP,_,_,hjp⟩ := Finset.mem_filter.mp h1
    have hkp := (Finset.mem_filter.mp h2).2.2.2.2
    have cop (i : ℕ) (wi : i ∈ J) (pi : (n+2*i-x).Prime) :
        (n-x).Coprime (2*i) := by
      have hi := (hsmall i wi).1
      apply Nat.coprime_self_add_right.mp
      rw [show n-x+2*i = n+2*i-x by omega]
      exact (pi.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
        (by omega : 0 < n-x) (by omega))).symm
    refine ⟨?_, (cop j hjJ hjp).mul_right ((cop k hkJ hkp).of_dvd_right (dvd_mul_left k 2))⟩
    intro hnx
    exact hmiss ⟨x,n-x,hxP,hnx,by omega⟩
  change (n:ℝ) ≤ 10000 * (((A j ∩ A k).filter _).card:ℝ) * Real.log n ^ 4
  rw [Finset.filter_true_of_mem filt]
  exact hcard.trans_eq (by ring)

open Filter in
theorem j10Large :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧
      20001 * Real.log n ^ 4 ≤ (n:ℝ)^(1/5:ℝ) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (4:ℝ) (by norm_num : (0:ℝ) < 1/5)).bound
    (by norm_num : (0:ℝ) < 1/20001)
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,
    hl.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with n h l hn
  refine ⟨l, ?_⟩
  have h₀ : 0 ≤ (n:ℝ) := by positivity
  change ‖(Real.log n)^(4:ℝ)‖ ≤ (1/20001:ℝ)*‖(n:ℝ)^(1/5:ℝ)‖ at h
  rw [Real.rpow_ofNat, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at h
  linarith

theorem j10WindowSize (n q m : ℕ) (hn : 4 ≤ n) (hl : 1 ≤ Real.log n)
    (hp : 20001 * Real.log n ^ 4 ≤ (n:ℝ)^(1/5:ℝ))
    (hq : 0 < q) (hqn : (q:ℝ)^30 ≤ n)
    (hm : ⌊(n:ℝ)^(2/5:ℝ)⌋₊ ≤ 2*q*m) :
    4 * ⌊(n:ℝ)^(2/5:ℝ)⌋₊ ≤ n ∧ 10000 * Real.log n ^ 4 ≤ (m:ℝ) := by
  let x := (n:ℝ)^(1/5:ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : 20001 ≤ x := by
    exact (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hl)).trans hp
  have h1 : 1 ≤ x := by linarith
  have h5 : x^5 = (n:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast hn'.le]
    norm_num
  have h2 : x^2 = (n:ℝ)^(2/5:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast hn'.le]
    norm_num
  have hxq : (q:ℝ) ≤ x := by
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hq5 := (pow_le_pow_right₀ hq' (show 5 ≤ (30:ℕ) by decide)).trans hqn
    rw [← h5] at hq5
    exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by linarith) hq5
  rw [← h2] at hm ⊢
  constructor
  · have h3 : 4 ≤ x ^ 3 := by
      exact (show 4 ≤ x by linarith).trans (le_self_pow₀ h1 (by decide))
    have hf := Nat.floor_le (sq_nonneg x)
    have hr : (4:ℝ)*⌊x^2⌋₊ ≤ n := by
      calc
        _ ≤ x^3 * x^2 := by gcongr
        _ = x^5 := by ring
        _ = _ := h5
    exact_mod_cast hr
  · have hm' : (⌊x^2⌋₊:ℝ) ≤ 2*q*m := by exact_mod_cast hm
    have hf := Nat.lt_floor_add_one (x^2)
    have ha := one_le_pow₀ hl (n:=4)
    have hx' : 20001 * Real.log n ^ 4 ≤ x := hp
    apply le_of_mul_le_mul_left _ (show 0 < 2*x by linarith)
    have hb := mul_le_mul_of_nonneg_right hxq (Nat.cast_nonneg (α:=ℝ) m)
    have hc := mul_le_mul_of_nonneg_right hx' (show 0 ≤ x by linarith)
    have hd := one_le_mul_of_one_le_of_one_le h1 ha
    linarith only [hb, hc, hd, hf, hm']

-- The telescoping identity is adapted from focusSing in FocusCommonCompositeShadows.
-- Goldbach-Proofs contributors, Apache-2.0. Its lower bound holds on any finite set of primes.
noncomputable def j10Scale (n : ℕ) := 2 * (∏' p : Nat.Primes,
    if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2

theorem j10Twin : (1:ℝ) ≤ 2 * (∏' p : Nat.Primes,
    if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) := by
  classical
  let f := fun p : ℕ => 1 - 1 / (((p:ℝ)-1)^2)
  let g := fun p : Nat.Primes => if 2 < p.1 then f p.1 else 1
  change (1:ℝ) ≤ 2 * ∏' p, g p
  by_cases hp : Multipliable g
  · have h := hp.hasProd
    have hh : Filter.Tendsto (fun s : Finset Nat.Primes => 2 * ∏ p ∈ s, g p)
        Filter.atTop (nhds (2 * ∏' p, g p)) := Filter.Tendsto.const_mul 2 h
    apply ge_of_tendsto hh
    apply Filter.Eventually.of_forall
    intro s
    let P := s.sup Subtype.val
    have ht (m : ℕ) (hm : 2 ≤ m) :
        2 * (∏ p ∈ Finset.Icc 3 m, f p) * ((m:ℝ)-1) = m := by
      induction m, hm using Nat.le_induction with
      | base => norm_num [Finset.Icc_eq_empty_of_lt (by decide : 2 < (3:ℕ))]
      | succ m hm ih =>
        rw [Finset.prod_Icc_succ_top (by omega)]
        have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        rw [show f (m+1) = 1-1/(m:ℝ)^2 by simp [f], Nat.cast_add, Nat.cast_one]
        calc
          _ = (2 * (∏ p ∈ Finset.Icc 3 m, f p) * ((m:ℝ)-1)) * ((m+1)/m) := by
            field_simp
            ring
          _ = _ := by rw [ih]; field_simp
    have h1 : (1:ℝ) ≤ 2 * ∏ p ∈ Finset.Icc 3 P, f p := by
      by_cases hp : 2 ≤ P
      · have hp' : (2:ℝ) ≤ P := by exact_mod_cast hp
        apply le_of_mul_le_mul_right _ (by linarith : 0 < (P:ℝ)-1)
        rw [ht P hp]
        linarith
      · rw [Finset.Icc_eq_empty_of_lt (by omega : P < 3)]
        norm_num
    let S := (s.filter fun p => 2 < p.1).image (fun p : Nat.Primes => p.1)
    have hs : S ⊆ Finset.Icc 3 P := by
      intro i hi
      obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hm,hm'⟩ := Finset.mem_filter.mp hp'
      exact Finset.mem_Icc.mpr ⟨hm', Finset.le_sup (f:=Subtype.val) hm⟩
    have he : (∏ p ∈ s, g p) = ∏ p ∈ S, f p := by
      unfold S
      have hi : Function.Injective (fun p : Nat.Primes => p.1) := by
        intro a b hab
        exact Subtype.ext hab
      exact (Finset.prod_filter (s:=s) (fun p : Nat.Primes => 2 < p.1)
        (fun p => f p.1)).symm.trans
        (Finset.prod_image (s:=s.filter (fun p => 2 < p.1))
          (g:=fun p : Nat.Primes => p.1) (f:=f) hi.injOn).symm
    rw [he]
    apply h1.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.prod_le_prod_of_subset_of_le_one₀ hs
    · intro p hp'
      have hp'' : (3:ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp').1
      exact sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith) (by positivity))
    · intro p _ _
      exact sub_le_self _ (by positivity)
  · rw [tprod_eq_one_of_not_multipliable hp]
    norm_num

theorem j10ScaleLower (m : ℕ) : (m:ℝ)/(Real.log m)^2 ≤ j10Scale m := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply le_mul_of_one_le_left (Nat.cast_nonneg _)
  apply one_le_mul_of_one_le_of_one_le j10Twin
  apply Finset.one_le_prod₀
  intro p hp
  have hp' : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact (le_div_iff₀ (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)

theorem j10Big (n m : ℕ) (hn : 4 ≤ n) (hlo : n ≤ m) (hhi : m ≤ 2*n)
    (h : 999/3000 * j10Scale m ≤ ((j10Central m).card:ℝ)) :
    (n:ℝ) ≤ 50 * Real.log n ^ 2 * ((j10Central m).card:ℝ) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast hlo
  have hmn : (m:ℝ) ≤ 2*n := by exact_mod_cast hhi
  have hl := Real.log_pos (show (1:ℝ) < m by linarith)
  have hu : Real.log m ≤ 2 * Real.log n := by
    have hv := Real.log_le_log (by linarith : (0:ℝ) < m)
      (show (m:ℝ) ≤ (n:ℝ)^2 by nlinarith)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hv
  have h₁ : (999/3000:ℝ) * ((m:ℝ) / Real.log m^2) ≤ (j10Central m).card :=
    (mul_le_mul_of_nonneg_left (j10ScaleLower m) (by norm_num)).trans h
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hu 2)
    (Nat.cast_nonneg (α:=ℝ) (j10Central m).card)
  nlinarith only [h₁,h₂,hnm,hn']

private theorem j10Energy (A B T : Finset ℕ) (hT : ∀ a ∈ A, ∀ b ∈ B, a+b ∈ T) :
    let r (x : ℕ) := ((A ×ˢ B).filter (fun ab => ab.1 + ab.2 = x)).card
    (∑ x ∈ T, r x) = A.card * B.card ∧
    (∑ x ∈ T, (r x)^2) = A.card * B.card +
      ∑ a ∈ A, ∑ b ∈ A.erase a,
        ((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card := by
  intro r
  have hw (w : ℕ → ℕ) : (∑ x ∈ T, r x * w x) =
      ∑ z ∈ A ×ˢ B, w (z.1 + z.2) := by
    simp only [r, Finset.card_filter, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
    rw [Finset.sum_ite_eq, ite_eq_left (hT z.1 ha z.2 hb)]
  constructor
  · simpa [Finset.card_product] using hw (fun _ => 1)
  let D (a b : ℕ) := ((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card
  have diag (a : ℕ) : D a a = B.card := by
    simp only [D, Finset.card_filter, Finset.sum_product, Nat.add_right_cancel_iff]
    calc
      _ = ∑ _u ∈ B, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.sum_ite_eq _ _ (fun _ => 1), ite_eq_left hu]
      _ = B.card := by simp
  have row (a : ℕ) : (∑ u ∈ B, r (a+u)) = ∑ b ∈ A, D a b := by
    simp only [r, D, Finset.card_filter, Finset.sum_product]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> omega
  simp only [pow_two]
  rw [hw r, Finset.sum_product]
  change (∑ a ∈ A, ∑ u ∈ B, r (a+u)) = A.card * B.card + ∑ a ∈ A, ∑ b ∈ A.erase a, D a b
  rw [show A.card * B.card = ∑ _a ∈ A, B.card by simp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [row, ← Finset.add_sum_erase A (D a) ha, diag]

private theorem j10Algebra (N a B Y F : ℝ) (hN : 0 < N) (ha : 0 ≤ a)
    (hB : 0 ≤ B) (hM : 10 * N ≤ a * Y) (hF : N * F ≤ (6352452/1000000:ℝ) * (a * Y)^2)
    (hCS : (a * B)^2 ≤ (101/100) * N * (a*B + F)) :
    0 < Y ∧ (B/Y)^2 ≤ 101/100 * (6352452/1000000 + B/Y/10) ∧ B/Y < 259695/100000 := by
  have hAY : 0 < a * Y := lt_of_lt_of_le (by positivity) hM
  have hY := pos_of_mul_pos_right hAY ha
  have hAB : B/Y * (a*Y) = a*B := by field_simp
  have hb : 0 ≤ B/Y := by positivity
  have hc : (B/Y)^2 ≤ 101/100 * (6352452/1000000 + B/Y/10) := by
    apply le_of_mul_le_mul_right _ (pow_pos hAY 2)
    calc
      _ = (a * B)^2 := by rw [← mul_pow, hAB]
      _ ≤ (101/100) * N * (a*B + F) := hCS
      _ = (101/100) * ((10*N) * (a*B) / 10 + N * F) := by ring
      _ ≤ (101/100) * ((a*Y) * (a*B) / 10 + (6352452/1000000:ℝ) * (a * Y)^2) := by gcongr
      _ = _ := by rw [← hAB]; ring
  refine ⟨hY,hc,?_⟩
  by_contra! h
  nlinarith [sq_nonneg (B/Y-259695/100000)]

private theorem j10Necessary (N : ℕ) (hN : 0 < N) (A B : Finset ℕ) (Y : ℝ)
    (hA : ∀ a ∈ A, 100 * a ≤ N) (hB : ∀ b ∈ B, b < N)
    (hM : 10 * (N : ℝ) ≤ (A.card:ℝ) * Y) :
  let F := fun (A : Finset ℕ) =>
      ∑ a ∈ A, ∑ b ∈ A.erase a,
        (((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card : ℝ)
  (N:ℝ) * F A ≤ (6352452/1000000:ℝ) * ((A.card:ℝ) * Y)^2 →
    0 < Y ∧ ((B.card:ℝ)/Y)^2 ≤ 101/100 * (6352452/1000000 + (B.card:ℝ)/Y/10) ∧
      (B.card:ℝ)/Y < 259695/100000 := by
  intro F hF
  let T := Finset.range (N + N / 100)
  have hT : ∀ a ∈ A, ∀ b ∈ B, a+b ∈ T := by
    intro a ha b hb
    apply Finset.mem_range.mpr
    have := hA a ha
    have := hB b hb
    omega
  have hl : (T.card : ℝ) ≤ 101 / 100 * (N:ℝ) := by
    have h : 100 * T.card ≤ 101*N := by
      rw [show T = Finset.range _ from rfl, Finset.card_range]
      omega
    have h' : 100 * (T.card:ℝ) ≤ 101 * (N:ℝ) := by exact_mod_cast h
    linarith
  apply j10Algebra _ _ _ _ _ (by positivity) (by positivity) (by positivity) hM hF
  have hne : 0 ≤ F A :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hne))
  let r := fun x : ℕ => ((A ×ˢ B).filter (fun ab => ab.1 + ab.2 = x)).card
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := r)
  obtain ⟨h1,h2⟩ := j10Energy A B T hT
  unfold r at hcs
  rw [h1,h2] at hcs
  unfold F
  exact_mod_cast hcs

theorem j10Cheap (N : ℕ) (hN : 0 < N) (B : Finset ℕ) (Y : ℝ)
    (hB : ∀ b ∈ B, b < N)
    (hcheap : ∃ A : Finset ℕ, (∀ a ∈ A, 100 * a ≤ N) ∧
      10 * (N:ℝ) ≤ (A.card:ℝ) * Y ∧
      (N:ℝ) * (∑ a ∈ A, ∑ b ∈ A.erase a,
        (((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card : ℝ)) ≤
        (6352452/1000000:ℝ) * ((A.card:ℝ) * Y)^2) :
    (B.card:ℝ)/Y < 259695/100000 := by
  obtain ⟨A,hA,hM,hF⟩ := hcheap
  exact (j10Necessary N hN A B Y hA hB hM hF).2.2

private theorem j10Miss (href : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let L := Real.log (N:ℝ)
    let Y := 2 * (∏' p : Nat.Primes, if 2 < p.1 then
      1-1/((p.1:ℝ)-1)^2 else 1) *
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
      (N:ℝ)/L^2
    let z := (N:ℝ) ^ (50/309:ℝ)
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let D : Finset ℕ := R.filter (fun d : ℕ => (d:ℝ) * z ≤ (N:ℝ))
    let G := (((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card:ℝ)
    0 < Y ∧ ∀ c : ℝ, 0 ≤ c →
      ((3266958/1000000 - ε)*Y - G)*L ≤
        (∑ n ∈ R, (Real.log n - ArithmeticFunction.vonMangoldt n) *
            ((if (N-n).Prime then (1:ℝ) else 0)-c)) +
        (1+ε)*c*(N:ℝ)*(∑ d ∈ D, 1/(d:ℝ)))) : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  exact ∀ ε : ℝ, 0 < ε → Ev fun n => miss n → 0 < Y n ∧ 3266958/1000000 - ε ≤ b n) := by
  classical
  dsimp only
  intro ε he
  obtain ⟨N₀, hN₀, h⟩ := href ε he
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN heven hmiss
  have hh := h N hN heven
  dsimp only at hh
  obtain ⟨hy,hl⟩ := hh
  refine ⟨hy, (le_div_iff₀ hy).mpr ?_⟩
  have hG : ((Finset.range N).filter fun p => p.Prime ∧ (N-p).Prime) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr ?_
    intro p hp hpair
    exact hmiss ⟨p,N-p,hpair.1,hpair.2,(Nat.add_sub_of_le (Finset.mem_range.mp hp).le).symm⟩
  specialize hl 0 le_rfl
  simp only [hG, Finset.card_empty, Nat.cast_zero, sub_zero, mul_zero, zero_mul, add_zero] at hl
  have lp : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  apply le_of_mul_le_mul_right _ lp
  apply hl.trans
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun u hu => ?_
  have hr := Finset.mem_Ico.mp hu
  by_cases hp : u.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  by_cases hq : (N-u).Prime
  · simp only [hp, hq, not_false_eq_true, and_self, and_true, ite_true, mul_one]
    split
    · exact (sub_le_self (Real.log u) (ArithmeticFunction.vonMangoldt_nonneg (n := u))).trans
        (Real.log_le_log (by exact_mod_cast (show 0 < u by omega))
          (show (u:ℝ) ≤ (N:ℝ) by exact_mod_cast hr.2.le))
    · exact le_rfl
  · simp [hq]

section
open scoped Classical
open Finset

private theorem j10WindowScale (C : ℝ) (_hc : 0 < C) :
    ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ q : ℕ, 0 < q → (q:ℝ)^30 ≤ n →
      ∀ E : ℕ, (E:ℝ) ≤ C * ((3*n:ℕ) : ℝ)^(7/20:ℝ) →
        2*q*(E+1) ≤ ⌊(n:ℝ)^(2/5:ℝ)⌋₊ := by
  let K := C * (3:ℝ)^(7/20:ℝ) + 1
  have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ)^(1/60:ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/60)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_ge_atTop (2*K)))
  refine ⟨max 4 N, le_max_left _ _, ?_⟩
  intro n hn q hq hq' E hE
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : (0:ℝ) < n := zero_lt_one.trans_le hn1
  have hs : 2*K ≤ (n:ℝ)^(1/60:ℝ) := hN n (by omega)
  have hq1 : (q:ℝ) ≤ (n:ℝ)^(1/30:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hq' (by norm_num : (0:ℝ) ≤ 1/30)
    rw [← Real.rpow_natCast_mul (by positivity)] at h
    norm_num at h
    exact h
  have hE1 : (E:ℝ)+1 ≤ K * (n:ℝ)^(7/20:ℝ) := by
    push_cast at hE
    rw [Real.mul_rpow (by norm_num) hp.le, ← mul_assoc] at hE
    unfold K
    rw [add_mul, one_mul]
    exact add_le_add hE (Real.one_le_rpow hn1 (by norm_num))
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ 2 * (n:ℝ)^(1/30:ℝ) * (K * (n:ℝ)^(7/20:ℝ)) := by gcongr
    _ = 2*K * ((n:ℝ)^(1/30:ℝ) * (n:ℝ)^(7/20:ℝ)) := by ring
    _ ≤ (n:ℝ)^(1/60:ℝ) * ((n:ℝ)^(1/30:ℝ) * (n:ℝ)^(7/20:ℝ)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num

private theorem j10WindowProgression (good : ℕ → Prop) [DecidablePred good] (n H q a : ℕ)
    (hn : 4 ≤ n) (he : Even n) (hH : H ≤ n) (hq : 0 < q) (ha : a < q)
    (hb : 2*q*(((Finset.Icc 4 (3*n)).filter (fun N => Even N ∧ ¬ good N)).card+1) ≤ H) :
    H ≤ 2*q*((Finset.Icc 1 H).filter fun h => h % q = a ∧ good (n+2*h)).card := by
  let B := (Finset.Icc 4 (3*n)).filter (fun N => Even N ∧ ¬ good N)
  let S := (Finset.Icc 1 H).filter fun h => h % q = a
  let J := (Finset.Icc 1 H).filter fun h => h % q = a ∧ good (n+2*h)
  let D := S.filter fun h => ¬ good (n+2*h)
  let r := if a = 0 then q else a
  have hr : 1 ≤ r ∧ r ≤ q ∧ r % q = a := by
    by_cases h : a = 0
    · simpa [r,h] using (show 1 ≤ q from hq)
    · exact ⟨by simp [r,h]; omega, by simp [r,h]; omega, by simp [r,h,Nat.mod_eq_of_lt ha]⟩
  have hS : H / q ≤ S.card := by
    rw [← Finset.card_range (H/q)]
    apply Finset.card_le_card_of_injOn (fun i => r + q*i)
    · intro i hi
      have h : i+1 ≤ H/q := Finset.mem_range.mp hi
      have h' := (Nat.le_div_iff_mul_le hq).mp h
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm i q] at h'
      change r + q * i ∈ S
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      simpa using hr.2.2
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hij)
  have hD : D.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun h => n+2*h)
    · intro h hh
      obtain ⟨hs, hbad⟩ := Finset.mem_filter.mp hh
      have hh' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
      change n + 2 * h ∈ B
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
        he.add (even_two_mul _), hbad⟩
    · intro i _ j _ hij
      dsimp at hij
      omega
  have hsub : S ⊆ J ∪ D := by
    intro h hh
    by_cases hg : good (n+2*h)
    · obtain ⟨hm,hr'⟩ := Finset.mem_filter.mp hh
      exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hm,hr',hg⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hh,hg⟩))
  have hx : H/q ≤ J.card+B.card :=
    hS.trans ((Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hD _)))
  have hy : H < q*(J.card+B.card+1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hq]
    omega
  change 2*q*(B.card+1) ≤ H at hb
  change H ≤ 2*q*J.card
  nlinarith

private theorem j10WindowUnion (P Q good : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred good]
    (hP : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Icc 4 X).filter (fun N => Even N ∧ ¬ P N)).card:ℝ) ≤ C * (X:ℝ)^(7/20:ℝ))
    (hQ : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Icc 4 X).filter (fun N => Even N ∧ ¬ Q N)).card:ℝ) ≤ C * (X:ℝ)^(7/20:ℝ))
    (htrans : ∀ N : ℕ, P N → Q N → good N) :
    ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → ∀ q : ℕ, 0 < q → (q:ℝ)^30 ≤ n → ∀ a < q,
    let H := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
    H ≤ 2*q*((Finset.Icc 1 H).filter fun h => h % q = a ∧ good (n+2*h)).card := by
  obtain ⟨C,hc,hC⟩ := hP
  obtain ⟨D,hd,hD⟩ := hQ
  have hbad (X : ℕ) (hx : 1 ≤ X) :
      (((Icc 4 X).filter (fun N => Even N ∧ ¬ good N)).card:ℝ) ≤ (C+D) * (X:ℝ)^(7/20:ℝ) := by
    rw [add_mul]
    apply le_trans _ (add_le_add (hC X hx) (hD X hx))
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro N hN
    obtain ⟨hI,he,hnot⟩ := mem_filter.mp hN
    by_cases hp : P N
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hI,he,fun hq => hnot (htrans N hp hq)⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hI,he,hp⟩))
  let H (n : ℕ) := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
  obtain ⟨n₀,h₀,hs⟩ := j10WindowScale (C+D) (add_pos hc hd)
  refine ⟨n₀,h₀,?_⟩
  intro n hn he q hq hq' a ha
  have hl : H n ≤ n := by
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
        (show (2/5:ℝ) ≤ 1 by norm_num)
  exact j10WindowProgression good n (H n) q a (h₀.trans hn) he hl hq ha
    (hs n hn q hq hq' _ (hbad (3*n) (by omega)))

private theorem j10ShortWindow : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  let F (n : ℕ) (A : Finset ℕ) := ∑ a ∈ A, ∑ c ∈ A.erase a,
    ((((B n) ×ˢ (B n)).filter fun uv => uv.1+a = uv.2+c).card:ℝ)
  let ok (n : ℕ) (A : Finset ℕ) := (∀ a ∈ A, 100*a ≤ n) ∧ 10*(n:ℝ) ≤ (A.card:ℝ)*Y n
  let cheap (n : ℕ) (t : ℝ) := ∃ A : Finset ℕ, ok n A ∧ (n:ℝ)*F n A ≤ t*((A.card:ℝ)*Y n)^2
  let H (n : ℕ) := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
  let W (n : ℕ) := Finset.Icc 1 (H n)
  let central (n : ℕ) := (Finset.range n).filter fun x => x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ (n-x).Prime
  let good (n : ℕ) := cheap n (6352452/1000000) ∧ 999/3000 * Y n ≤ ((central n).card:ℝ)
  exact Ev fun n => ∀ q : ℕ, 0 < q → (q:ℝ)^30 ≤ n → ∀ a < q,
    let J := (W n).filter fun h => h % q = a ∧ good (n+2*h)
    H n ≤ 2*q*J.card) := by
  classical
  intro Ev miss Y B b F ok cheap H W central good
  let P : ℕ → Prop := fun N =>
    let L := Real.log (N:ℝ)
    let Y := 2 * (∏' p : Nat.Primes, if 2 < p.1 then
      1-1/((p.1:ℝ)-1)^2 else 1) *
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
      (N:ℝ)/L^2
    let z := (N:ℝ) ^ (50/309:ℝ)
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let B := R.filter (fun n => ¬ n.Prime ∧ (N-n).Prime)
    let F := fun (A : Finset ℕ) =>
      ∑ a ∈ A, ∑ b ∈ A.erase a,
        (((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card : ℝ)
    ∃ A : Finset ℕ, (∀ a ∈ A, 100 * a ≤ N) ∧
      10 * (N:ℝ) ≤ (A.card:ℝ) * Y ∧
      (N:ℝ) * F A ≤ (6352452/1000000:ℝ) * ((A.card:ℝ) * Y)^2
  let Q : ℕ → Prop := fun N =>
    let C := (Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3*p ∧
      3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    let S := (C.card : ℝ)
    let P := ((C.filter (fun p => Nat.Prime (N-p))).card : ℝ)
    let J := C.sum (fun p => (ArithmeticFunction.liouville (N-p) : ℝ))
    let U := 2 * (∏' r : Nat.Primes, if 2 < r.1 then
      1 - 1 / ((r.1 : ℝ) - 1)^2 else 1) *
      (∏ r ∈ N.primeFactors.filter (fun r => 2 < r), ((r : ℝ)-1)/((r : ℝ)-2)) *
      (N : ℝ) / (Real.log (N : ℝ))^2 / 3
    0 < S ∧ S ≤ (311/100)*U ∧ (999/1000)*U ≤ P ∧ J ≤ (2/5-1/25)*S
  have hP : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Icc 4 X).filter (fun N => Even N ∧ ¬ P N)).card:ℝ) ≤ C * (X:ℝ)^(7/20:ℝ) := by
    rw [show (7/20:ℝ) = 1/3 + 1/60 by norm_num]
    exact Conjectures.Goldbach.RoughShiftExceptionalSet (1/60) (by norm_num)
  have hQ : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Icc 4 X).filter (fun N => Even N ∧ ¬ Q N)).card:ℝ) ≤ C * (X:ℝ)^(7/20:ℝ) :=
    Conjectures.Goldbach.RoughFifthJointExceptions (7/20) (by norm_num)
  have htrans (N : ℕ) (hp : P N) (hq : Q N) : good N := by
    constructor
    · obtain ⟨A,ha,hk,hb⟩ := hp
      refine ⟨A,⟨ha,hk⟩,?_⟩
      simp only [Finset.filter_filter] at hb
      exact hb
    · have hv := hq.2.2.1
      rw [show (999/3000:ℝ) * Y N = (999/1000:ℝ) * (Y N / 3) by ring]
      apply hv.trans
      apply Nat.cast_le.mpr
      apply card_le_card
      intro x hx
      obtain ⟨hh,hprime⟩ := mem_filter.mp hx
      obtain ⟨hr,hp,hl,hu,_⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨hr,hp,hl,hu,hprime⟩
  exact j10WindowUnion P Q good hP hQ htrans

end

set_option maxHeartbeats 1000000 in
private theorem j10Join (hw : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  let F (n : ℕ) (A : Finset ℕ) := ∑ a ∈ A, ∑ c ∈ A.erase a,
    ((((B n) ×ˢ (B n)).filter fun uv => uv.1+a = uv.2+c).card:ℝ)
  let ok (n : ℕ) (A : Finset ℕ) := (∀ a ∈ A, 100*a ≤ n) ∧ 10*(n:ℝ) ≤ (A.card:ℝ)*Y n
  let cheap (n : ℕ) (t : ℝ) := ∃ A : Finset ℕ, ok n A ∧ (n:ℝ)*F n A ≤ t*((A.card:ℝ)*Y n)^2
  let H (n : ℕ) := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
  let W (n : ℕ) := Finset.Icc 1 (H n)
  let central (n : ℕ) := (Finset.range n).filter fun x => x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ (n-x).Prime
  let good (n : ℕ) := cheap n (6352452/1000000) ∧ 999/3000 * Y n ≤ ((central n).card:ℝ)
  exact Ev fun n => ∀ q : ℕ, 0 < q → (q:ℝ)^30 ≤ n → ∀ a < q,
    let J := (W n).filter fun h => h % q = a ∧ good (n+2*h)
    H n ≤ 2*q*J.card)) (hm : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  exact ∀ ε : ℝ, 0 < ε → Ev fun n => miss n → 0 < Y n ∧ 3266958/1000000 - ε ≤ b n)) : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  let F (n : ℕ) (A : Finset ℕ) := ∑ a ∈ A, ∑ c ∈ A.erase a,
    ((((B n) ×ˢ (B n)).filter fun uv => uv.1+a = uv.2+c).card:ℝ)
  let ok (n : ℕ) (A : Finset ℕ) := (∀ a ∈ A, 100*a ≤ n) ∧ 10*(n:ℝ) ≤ (A.card:ℝ)*Y n
  let cheap (n : ℕ) (t : ℝ) := ∃ A : Finset ℕ, ok n A ∧ (n:ℝ)*F n A ≤ t*((A.card:ℝ)*Y n)^2
  let H (n : ℕ) := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
  let W (n : ℕ) := Finset.Icc 1 (H n)
  let central (n : ℕ) := (Finset.range n).filter fun x => x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ (n-x).Prime
  let good (n : ℕ) := cheap n (6352452/1000000) ∧ 999/3000 * Y n ≤ ((central n).card:ℝ)
  exact Ev fun n => miss n → ∀ q : ℕ, 0 < q → (q:ℝ)^30 ≤ n →
    ∃ h ∈ W n, ∃ k ∈ W n, h < k ∧ q ∣ h ∧ q ∣ k ∧
      good (n+2*h) ∧ good (n+2*k) ∧ b (n+2*h) + 67/100 < b n ∧ b (n+2*k) + 67/100 < b n ∧
      let X := (central (n+2*h) ∩ central (n+2*k)).filter fun x => ¬ (n-x).Prime ∧ (n-x).Coprime (2*h*k)
      (n:ℝ) ≤ 10000 * (X.card:ℝ) * (Real.log n)^4) := by
  classical
  intro Ev miss Y B b F ok cheap H W central good
  obtain ⟨N₁,h₁,hm'⟩ := hm (1/1000000) (by norm_num)
  obtain ⟨N₂,h₂,hw'⟩ := hw
  obtain ⟨N₃,hg⟩ := Filter.eventually_atTop.mp j10Large
  refine ⟨max (max N₁ N₂) N₃, by omega, ?_⟩
  intro n hn he hmiss q hq hqn
  have hn4 : 4 ≤ n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlow : (3266958/1000000:ℝ) - 1/1000000 ≤ b n :=
    (hm' n (by omega) he hmiss).2
  let J := (W n).filter fun h => h % q = 0 ∧ good (n+2*h)
  have hc : H n ≤ 2*q*J.card := hw' n (by omega) he q hq hqn 0 hq
  obtain ⟨hl, hpow⟩ := hg n (by omega)
  obtain ⟨hwid, hj⟩ := j10WindowSize n q J.card hn4 hl hpow hq hqn hc
  have hs (i : ℕ) (hi : i ∈ J) : 0 < i ∧ 4*i ≤ n := by
    obtain ⟨h₀, h₁⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
    change i ≤ ⌊(n:ℝ)^(2/5:ℝ)⌋₊ at h₁
    omega
  have big (i : ℕ) (hi : i ∈ J) :
      (n:ℝ) ≤ 50 * Real.log n ^ 2 * ((j10Central (n+2*i)).card:ℝ) := by
    have hwid' := hs i hi
    exact j10Big n (n+2*i) hn4 (by omega) (by omega) (Finset.mem_filter.mp hi).2.2.2
  have drop (i : ℕ) (hi : i ∈ J) : b (n+2*i) + 67/100 < b n := by
    have hhi : b (n+2*i) < 259695/100000 := by
      apply j10Cheap (n+2*i) (by omega) (B (n+2*i)) (Y (n+2*i))
      · intro u hu
        exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).2
      · obtain ⟨A,⟨hA,hM⟩,hF⟩ := (Finset.mem_filter.mp hi).2.2.1
        exact ⟨A,hA,hM,hF⟩
    linarith only [hlow,hhi]
  obtain ⟨j,hj',k,hk,hjk,hh⟩ :=
    j10Pair n hn' (by linarith) hmiss J hj hs big
  obtain ⟨wj,jdiv,gj⟩ := Finset.mem_filter.mp hj'
  obtain ⟨wk,kdiv,gk⟩ := Finset.mem_filter.mp hk
  exact ⟨j,wj,k,wk,hjk,Nat.dvd_of_mod_eq_zero jdiv,Nat.dvd_of_mod_eq_zero kdiv,
    gj,gk,drop j hj',drop k hk,hh⟩

theorem Conjectures.Goldbach.JointshiftPairedCliffWitness : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  let F (n : ℕ) (A : Finset ℕ) := ∑ a ∈ A, ∑ c ∈ A.erase a,
    ((((B n) ×ˢ (B n)).filter fun uv => uv.1+a = uv.2+c).card:ℝ)
  let ok (n : ℕ) (A : Finset ℕ) := (∀ a ∈ A, 100*a ≤ n) ∧ 10*(n:ℝ) ≤ (A.card:ℝ)*Y n
  let cheap (n : ℕ) (t : ℝ) := ∃ A : Finset ℕ, ok n A ∧ (n:ℝ)*F n A ≤ t*((A.card:ℝ)*Y n)^2
  let H (n : ℕ) := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
  let W (n : ℕ) := Finset.Icc 1 (H n)
  let central (n : ℕ) := (Finset.range n).filter fun x => x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ (n-x).Prime
  let good (n : ℕ) := cheap n (6352452/1000000) ∧ 999/3000 * Y n ≤ ((central n).card:ℝ)
  exact Ev fun n => miss n → ∀ q : ℕ, 0 < q → (q:ℝ)^30 ≤ n →
    ∃ h ∈ W n, ∃ k ∈ W n, h < k ∧ q ∣ h ∧ q ∣ k ∧
      good (n+2*h) ∧ good (n+2*k) ∧ b (n+2*h) + 67/100 < b n ∧ b (n+2*k) + 67/100 < b n ∧
      let X := (central (n+2*h) ∩ central (n+2*k)).filter fun x => ¬ (n-x).Prime ∧ (n-x).Coprime (2*h*k)
      (n:ℝ) ≤ 10000 * (X.card:ℝ) * (Real.log n)^4) := by
  exact j10Join j10ShortWindow (j10Miss Conjectures.Goldbach.RoughSiftedPrimeReflectionWithUniformSubtraction)
