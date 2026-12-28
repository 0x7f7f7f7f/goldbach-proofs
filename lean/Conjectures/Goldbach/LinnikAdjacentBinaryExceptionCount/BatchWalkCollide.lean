import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.WalkFinite
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitOrthogonal

section FileWalkCollide

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

lemma step_nonneg (n : ℤ) (d : ℕ) : 0 ≤ step n d := by unfold step;split <;> norm_num
lemma step_le (n : ℤ) (d : ℕ) : step n d ≤ 1 := by unfold step;split <;> norm_num
lemma step_of_dvd {n : ℤ} {d : ℕ} (h : (d:ℤ) ∣ n) : step n d = 1 := ite_eq_left h
lemma dvd_of_step {n : ℤ} {d : ℕ} (h : step n d ≠ 0) : (d:ℤ) ∣ n :=
  of_not_not fun hh => h (ite_eq_right hh)

lemma step_mul_le (n : ℤ) (r l : ℕ) : step n (r*l) ≤ step n r * step n l := by
  by_cases h : (↑(r*l:ℕ):ℤ) ∣ n
  · rw [Nat.cast_mul] at h
    rw [step_of_dvd ((dvd_mul_right _ _).trans h),step_of_dvd ((dvd_mul_left _ _).trans h),mul_one]
    exact step_le n _
  rw [step,ite_eq_right h]
  exact mul_nonneg (step_nonneg _ _) (step_nonneg _ _)

lemma step_sum (L : Finset ℕ) {n : ℤ} (hn : n ≠ 0) :
    ∑ l ∈ L, step n l ≤ (n.natAbs.divisors.card:ℝ) := by
  simp only [step,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact divisor_count L hn

namespace Pane
variable {P : Pane} {D R L : Finset ℕ} {d r l l' f : ℕ} {Y V B : ℝ}

structure Regular (P : Pane) (f : ℕ) (Y : ℝ) : Prop where
  one : 1 ≤ Y
  n0 : ∀ n ∈ P.span, n ≠ 0
  nf : ∀ n ∈ P.span, n-f ≠ 0
  div : ∀ n ∈ P.span, (n.natAbs.divisors.card:ℝ) ≤ Y
  shift : ∀ n ∈ P.span, ((n-f).natAbs.divisors.card:ℝ) ≤ Y

lemma paired_nn (P : Pane) (d e f : ℕ) : 0 ≤ P.paired d e f :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (P.nn _) (step_nonneg _ _)) (step_nonneg _ _)

lemma Regular.paired_total (h : Regular P f Y) (D R L : Finset ℕ) :
    (∑ d ∈ D, ∑ r ∈ R, ∑ l ∈ L, P.paired d (r*l) f) ≤ (P.span.card:ℝ)*Y^3 := by
  unfold paired
  simp_rw [sum_comm (s := L) (t := P.span),sum_comm (s := R) (t := P.span)]
  rw [sum_comm]
  apply le_trans (b := ∑ _n ∈ P.span, Y^3)
  · apply sum_le_sum
    intro n hn
    have hy : 0 ≤ Y := by linarith [h.one]
    have hu : ∀ T : Finset ℕ, ∑ l ∈ T, step (n-f) l ≤ Y :=
      fun T => (step_sum T (h.nf _ hn)).trans (h.shift _ hn)
    have hd := (step_sum D (h.n0 _ hn)).trans (h.div _ hn)
    calc
      _ ≤ ∑ d ∈ D, ∑ r ∈ R, ∑ l ∈ L, step n d * (step (n-f) r * step (n-f) l) := by
        apply sum_le_sum;intro d _
        apply sum_le_sum;intro r _
        apply sum_le_sum;intro l _
        exact mul_le_mul (mul_le_of_le_one_left (step_nonneg _ _) (P.cap _))
          (step_mul_le _ _ _) (step_nonneg _ _) (step_nonneg _ _)
      _ = (∑ d ∈ D, step n d) * ((∑ r ∈ R, step (n-f) r)*(∑ l ∈ L, step (n-f) l)) := by
        rw [sum_mul];simp_rw [sum_mul (s := R),mul_sum]
      _ ≤ Y * (Y * Y) := mul_le_mul hd
          (mul_le_mul (hu R) (hu L) (sum_nonneg fun _ _ => step_nonneg _ _) hy)
          (mul_nonneg (sum_nonneg fun _ _ => step_nonneg _ _)
            (sum_nonneg fun _ _ => step_nonneg _ _)) hy
      _ = Y^3 := by ring
  rw [sum_const,nsmul_eq_mul]

lemma span_gap {n m : ℤ} (hn : n ∈ P.span) (hm : m ∈ P.span) :
    |n-m| < (P.span.card:ℤ) := by
  simp only [span,mem_Icc] at hn hm
  rw [span,Int.card_Icc,abs_lt]
  omega


lemma collision {n m : ℤ} {p : ℕ} (hn : n ∈ P.span) (hm : m ∈ P.span)
    (hd : d.Coprime (r*l)) (hp : p ∣ l) (hp' : p ∣ l')
    (hh : (P.span.card:ℝ) ≤ d * (r * (p:ℝ)))
    (hnd : (d:ℤ) ∣ n) (hnl : (↑(r*l:ℕ):ℤ) ∣ n-f)
    (hmd : (d:ℤ) ∣ m) (hml : (↑(r*l':ℕ):ℤ) ∣ m-f) : n = m := by
  have h1 : r*p ∣ r*l := Nat.mul_dvd_mul_left _ hp
  have h2 : r*p ∣ r*l' := Nat.mul_dvd_mul_left _ hp'
  have h3 : (↑(r*p:ℕ):ℤ) ∣ n-m := by
    simpa using dvd_sub ((Int.natCast_dvd_natCast.mpr h1).trans hnl)
      ((Int.natCast_dvd_natCast.mpr h2).trans hml)
  have h4 := (hd.of_dvd_right h1).isCoprime.mul_dvd (dvd_sub hnd hmd) h3
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd h4
    ((span_gap hn hm).trans_le (by exact_mod_cast hh)))

lemma paired_point {c : ℕ → ℝ} {C : ℝ} (hl : Rows L c V C B)
    (hd : d.Coprime (r*l)) (hh : (P.span.card:ℝ) ≤ d * (r * B))
    (hn : P.paired d (r*l) f ≠ 0) :
    ∃ n ∈ P.span, ∀ l' ∈ L, ¬ l.Coprime l' → P.paired d (r*l') f ≤ step (n-f) l' := by
  obtain ⟨n,hn,hnd,hnl⟩ : ∃ n ∈ P.span, (d:ℤ) ∣ n ∧ (↑(r*l:ℕ):ℤ) ∣ n-f := by
    by_contra! h
    apply hn
    apply sum_eq_zero
    intro n hn
    by_cases h1 : (d:ℤ) ∣ n
    · simp only [step,h n hn h1,↓reduceIte,mul_zero]
    · simp [step,h1]
  refine ⟨n,hn,?_⟩
  intro l' hl' hb
  obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
  have hs : (P.span.card:ℝ) ≤ d * (r * (p:ℝ)) := by
    apply hh.trans
    gcongr
    exact (hl.rough _ hl' _ hp h2).le
  unfold paired
  rw [sum_eq_single_of_mem n hn]
  · have hh := step_mul_le (n-f) r l'
    apply (mul_le_of_le_one_left (step_nonneg _ _)
      ((mul_le_of_le_one_left (step_nonneg _ _) (P.cap _)).trans (step_le _ _))).trans
    exact hh.trans (mul_le_of_le_one_left (step_nonneg _ _) (step_le _ _))
  intro m hm hmn
  by_contra hm'
  obtain ⟨h1',h2'⟩ := mul_ne_zero_iff.mp hm'
  exact hmn (collision hn hm hd h1 h2 hs hnd hnl
    (dvd_of_step (mul_ne_zero_iff.mp h1').2) (dvd_of_step h2')).symm

lemma Regular.shared_positive (h : Regular P f Y)
    {c : ℕ → ℝ} {C : ℝ} (hl : Rows L c V C B)
    (hd : d.Coprime (r*l)) (hh : (P.span.card:ℝ) ≤ d * (r * B)) :
    P.paired d (r*l) f * (∑ l' ∈ L with ¬ l.Coprime l', P.paired d (r*l') f) ≤
      P.paired d (r*l) f * Y := by
  by_cases h0 : P.paired d (r*l) f = 0
  · simp only [h0,zero_mul,le_refl]
  obtain ⟨n,hn,he⟩ := paired_point hl hd hh h0
  apply mul_le_mul_of_nonneg_left _ (paired_nn _ _ _ _)
  exact (sum_le_sum fun l' hl' => he l' (mem_filter.mp hl').1 (mem_filter.mp hl').2).trans
    ((step_sum _ (h.nf _ hn)).trans (h.shift _ hn))


lemma bad_swap (T : Finset ℕ) (a b : ℕ → ℝ) :
    (∑ l ∈ T, ∑ l' ∈ T with ¬ l.Coprime l', a l * b l') =
      ∑ l ∈ T, ∑ l' ∈ T with ¬ l.Coprime l', b l * a l' := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro l' _
  simp only [Nat.coprime_comm (n := l),mul_comm (b l)]

lemma bad_product (T : Finset ℕ) (a b : ℕ → ℝ)
    (ha : ∀ l ∈ T, 0 ≤ a l) (hb : ∀ l ∈ T, 0 ≤ b l)
    (h1 : ∀ l ∈ T, a l * (∑ l' ∈ T with ¬ l.Coprime l', a l') ≤ a l * Y)
    (h2 : ∀ l ∈ T, (∑ l' ∈ T with ¬ l.Coprime l', b l') ≤ 1) :
    (∑ l ∈ T, ∑ l' ∈ T with ¬ l.Coprime l', |a l - b l| * |a l' - b l'|) ≤
      (∑ l ∈ T, a l) * (Y+2) + ∑ l ∈ T, b l := by
  have h (l : ℕ) (hl : l ∈ T) : |a l - b l| ≤ a l + b l :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (ha l hl),abs_of_nonneg (hb l hl)])
  apply le_trans (b := ∑ l ∈ T, ∑ l' ∈ T with ¬ l.Coprime l',
      (a l + b l) * (a l' + b l'))
  · apply sum_le_sum
    intro l hl
    exact sum_le_sum fun l' hl' => mul_le_mul (h _ hl) (h _ (mem_filter.mp hl').1)
      (abs_nonneg _) (add_nonneg (ha _ hl) (hb _ hl))
  simp only [add_mul,mul_add,sum_add_distrib]
  rw [bad_swap T b a]
  simp only [← mul_sum,← sum_add_distrib,sum_mul]
  apply sum_le_sum
  intro l hl
  have hu := mul_le_mul_of_nonneg_left (h2 l hl) (ha l hl)
  have hv := mul_le_mul_of_nonneg_left (h2 l hl) (hb l hl)
  linarith [h1 l hl]

def expected (P : Pane) (d e : ℕ) : ℝ :=
  (∑ n ∈ P.span, P.w n)/((d:ℝ)*e)

lemma expected_nn (P : Pane) (d e : ℕ) : 0 ≤ P.expected d e :=
  div_nonneg (sum_nonneg fun _ _ => P.nn _) (by positivity)

lemma expected_bound {d e : ℕ} {H : ℝ} (hh : 0 < H) (he : H ≤ d * (e:ℝ)) :
    P.expected d e ≤ (P.span.card:ℝ)/H := by
  apply div_le_div₀ (by positivity) _ hh he
  exact (sum_le_sum fun n _ => P.cap n).trans_eq (by simp)




lemma Regular.shared_cost (h : Regular P f Y)
    {c : ℕ → ℝ} {C μ : ℝ} (hl : Rows L c V C B)
    (hp : 0 < B) (hd : ∀ l ∈ L, d.Coprime (r*l)) (hh : (P.span.card:ℝ) ≤ d * (r * B))
    (he : ∀ l ∈ L, P.expected d (r*l) ≤ μ)
    (ht : ∀ l ∈ L, (l.divisors.card:ℝ) ≤ Y) (hm : 0 ≤ μ) (hs : Y*(4*V/B)*μ ≤ 1) :
    (∑ l ∈ L, ∑ l' ∈ L with ¬ l.Coprime l',
      |P.missing d (r*l) f| * |P.missing d (r*l') f|) ≤
        (∑ l ∈ L, P.paired d (r*l) f) * (Y+2) + (L.card:ℝ) * μ := by
  apply (bad_product L (fun l => P.paired d (r*l) f) (fun l => P.expected d (r*l))
      (fun _ _ => paired_nn _ _ _ _) (fun _ _ => expected_nn _ _ _)
      (fun l hl' => h.shared_positive hl (hd l hl') hh) ?_).trans
  · exact add_le_add le_rfl ((sum_le_sum he).trans_eq (by rw [sum_const,nsmul_eq_mul]))
  intro l hl'
  apply (sum_le_sum (s := L.filter fun l' => ¬ l.Coprime l') fun l' h' =>
    he l' (mem_filter.mp h').1).trans
  rw [sum_const,nsmul_eq_mul]
  have hv := hl.pos
  apply le_trans _ hs
  exact mul_le_mul_of_nonneg_right ((hl.exclude hp (hl.dpos hl')).trans
    (mul_le_mul_of_nonneg_right (ht _ hl') (by positivity))) hm

lemma Regular.shared_total (h : Regular P f Y)
    {c : ℕ → ℝ} {C μ : ℝ} (hl : Rows L c V C B)
    (D R : Finset ℕ) (S : ℕ → ℕ → Finset ℕ)
    (hp : 0 < B) (hsub : ∀ d ∈ D, ∀ r ∈ R, S d r ⊆ L)
    (hd : ∀ d ∈ D, ∀ r ∈ R, ∀ l ∈ S d r, d.Coprime (r*l))
    (hh : ∀ d ∈ D, ∀ r ∈ R, (P.span.card:ℝ) ≤ d * (r * B))
    (he : ∀ d ∈ D, ∀ r ∈ R, ∀ l ∈ L, P.expected d (r*l) ≤ μ)
    (ht : ∀ l ∈ L, (l.divisors.card:ℝ) ≤ Y) (hm : 0 ≤ μ) (hs : Y*(4*V/B)*μ ≤ 1) :
    (∑ d ∈ D, ∑ r ∈ R, ∑ l ∈ S d r, ∑ l' ∈ S d r with ¬ l.Coprime l',
      |P.missing d (r*l) f| * |P.missing d (r*l') f|) ≤
        P.span.card*Y^3*(Y+2) + (D.card:ℝ) * R.card * L.card * μ := by
  have hy : 0 ≤ Y := by linarith [h.one]
  apply le_trans (b := ∑ d ∈ D, ∑ r ∈ R,
    ((∑ l ∈ L, P.paired d (r*l) f) * (Y+2) + (L.card:ℝ)*μ))
  · apply sum_le_sum;intro d hd'
    apply sum_le_sum;intro r hr'
    have h' := hsub d hd' r hr'
    apply (h.shared_cost (hl.sub h') hp (hd d hd' r hr') (hh d hd' r hr')
      (fun l hl' => he d hd' r hr' l (h' hl')) (fun l hl' => ht l (h' hl')) hm hs).trans
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg h' (fun _ _ _ => paired_nn _ _ _ _)) (by positivity)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card h')) hm
  simp only [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (h.paired_total D R L) (by positivity)
  · exact le_of_eq (by ring)


lemma abs_missing_le (P : Pane) (d e f : ℕ) :
    |P.missing d e f| ≤ P.paired d e f + P.expected d e :=
  (abs_sub (P.paired d e f) (P.expected d e)).trans_eq (by rw [abs_of_nonneg (P.paired_nn _ _ _),
    abs_of_nonneg (P.expected_nn _ _)])

lemma Regular.missing_total (h : Regular P f Y)
    {μ : ℝ} (D R L : Finset ℕ)
    (he : ∀ d ∈ D, ∀ r ∈ R, ∀ l ∈ L, P.expected d (r*l) ≤ μ) :
    (∑ d ∈ D, ∑ r ∈ R, ∑ l ∈ L, |P.missing d (r*l) f|) ≤
      P.span.card*Y^3 + (D.card:ℝ) * R.card * L.card * μ := by
  apply le_trans (b := ∑ d ∈ D, ∑ r ∈ R, ∑ l ∈ L, (P.paired d (r*l) f + μ))
  · exact sum_le_sum fun d hd => sum_le_sum fun r hr => sum_le_sum fun l hl =>
      (P.abs_missing_le _ _ _).trans (add_le_add le_rfl (he d hd r hr l hl))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (h.paired_total D R L) (le_of_eq (by ring))

end Pane
end
end AdjacentPair.Long

end FileWalkCollide

section FileWalkFibre

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

def fibre (L : Finset ℕ) (d r f : ℕ) : Finset ℕ :=
  L.filter fun l => d.Coprime (r*l) ∧ f.Coprime l

lemma fibre_sub (L : Finset ℕ) (d r f : ℕ) : fibre L d r f ⊆ L := filter_subset _ _

lemma fibre_mem {L : Finset ℕ} {d r f l : ℕ} : l ∈ fibre L d r f ↔
    l ∈ L ∧ d.Coprime (r*l) ∧ f.Coprime l := mem_filter

structure Frame where
  D : Finset ℕ
  R : Finset ℕ
  w : ℕ → ℕ → ℝ
  nn : ∀ d ∈ D, ∀ r ∈ R, 0 ≤ w d r
  cap : ∀ d ∈ D, ∀ r ∈ R, w d r ≤ 1024

def Frame.Covers (W : Frame) (D R : Finset ℕ) :=
  D ⊆ W.D ∧ R ⊆ W.R ∧ ∀ d ∈ D, ∀ r ∈ R, 1 ≤ W.w d r

def Frame.weigh (W : Frame) (g : ℕ → ℕ → ℝ) :=
  ∑ d ∈ W.D, ∑ r ∈ W.R, W.w d r * g d r

structure Distribution (F : Finset ℕ) (ω : ℕ → ℝ) : Prop where
  nn : ∀ f ∈ F, 0 ≤ ω f
  mass : ∑ f ∈ F, ω f ≤ 1

lemma Distribution.cauchy {F : Finset ℕ} {ω : ℕ → ℝ}
    (h : Distribution F ω) (g : ℕ → ℝ) :
    (∑ f ∈ F, ω f * g f)^2 ≤ ∑ f ∈ F, ω f * g f ^ 2 := by
  have he : (∑ f ∈ F, ω f * g f) =
      ∑ f ∈ F, Real.sqrt (ω f) * (Real.sqrt (ω f)*g f) := by
    exact sum_congr rfl fun f hf => by rw [← mul_assoc,← sq,Real.sq_sqrt (h.nn _ hf)]
  rw [he]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  have ha : (∑ f ∈ F, (Real.sqrt (ω f))^2) ≤ 1 :=
    (sum_congr rfl (fun f hf => Real.sq_sqrt (h.nn _ hf))).le.trans h.mass
  apply (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) ha).trans_eq
  exact sum_congr rfl fun f hf => by rw [mul_pow,Real.sq_sqrt (h.nn _ hf)]

lemma Frame.Covers.cauchy {W : Frame} {D R : Finset ℕ}
    (h : W.Covers D R) {A B : ℝ} {a b : ℕ → ℝ}
    (ha : ∀ d ∈ D, |a d| ≤ A) (hb : ∀ r ∈ R, |b r| ≤ B)
    (g : ℕ → ℕ → ℝ) (ok : ℕ → ℕ → Prop) [DecidableRel ok] :
    (∑ d ∈ D, a d * ∑ r ∈ R, b r * (if ok d r then g d r else 0))^2 ≤
      (D.card:ℝ) * R.card * (A*B)^2 * W.weigh (fun d r => (g d r)^2) := by
  have hg : ∀ d ∈ W.D, ∀ r ∈ W.R, 0 ≤ W.w d r * g d r ^ 2 :=
    fun d hd r hr => mul_nonneg (W.nn _ hd _ hr) (sq_nonneg _)
  have hw : (∑ d ∈ D, ∑ r ∈ R, W.w d r * g d r^2) ≤ W.weigh (fun d r => g d r^2) := by
    apply le_trans (b := ∑ d ∈ D, ∑ r ∈ W.R, W.w d r * g d r^2)
    · exact sum_le_sum fun d hd => sum_le_sum_of_subset_of_nonneg h.2.1
        (fun r hr _ => hg d (h.1 hd) r hr)
    exact sum_le_sum_of_subset_of_nonneg h.1 fun d hd _ => sum_nonneg (hg d hd)
  let z (d r : ℕ) := a d * (b r * if ok d r then g d r else 0)
  have hz (d : ℕ) (hd : d ∈ D) (r : ℕ) (hr : r ∈ R) :
      (z d r)^2 ≤ (A*B)^2 * (W.w d r * g d r ^ 2) := by
    unfold z
    rw [← mul_assoc,mul_pow]
    have h1 : (a d*b r)^2 ≤ (A*B)^2 := by
      rw [← sq_abs (a d*b r),abs_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul (ha _ hd) (hb _ hr)
        (abs_nonneg _) ((abs_nonneg _).trans (ha _ hd))) _
    apply mul_le_mul h1 _ (sq_nonneg _) (sq_nonneg _)
    split
    · exact le_mul_of_one_le_left (sq_nonneg _) (h.2.2 _ hd _ hr)
    rw [zero_pow (by decide : 2 ≠ 0)]
    exact hg _ (h.1 hd) _ (h.2.1 hr)
  simp_rw [mul_sum]
  apply sq_sum_le_card_mul_sum_sq.trans
  calc
    _ ≤ (D.card:ℝ) * ∑ d ∈ D, (R.card:ℝ) * ∑ r ∈ R, (A*B)^2 * (W.w d r * g d r^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun d hd => sq_sum_le_card_mul_sum_sq.trans
        (mul_le_mul_of_nonneg_left (sum_le_sum (hz d hd)) (by positivity))
    _ = (D.card:ℝ) * R.card * (A*B)^2 * ∑ d ∈ D, ∑ r ∈ R, W.w d r * g d r^2 := by
      simp only [← mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

namespace Pane

def row (P : Pane) (L : Finset ℕ) (c : ℕ → ℝ) (f d r : ℕ) : ℝ :=
  ∑ l ∈ fibre L d r f, c l * P.missing d (r*l) f

def energy (P : Pane) (W : Frame) (L : Finset ℕ) (c : ℕ → ℝ) (f : ℕ) : ℝ :=
  W.weigh fun d r => P.row L c f d r ^ 2

def total (P : Pane) (D : Finset ℕ) (a : ℕ → ℝ) (f : ℕ) : ℝ :=
  ∑ n ∈ P.span, P.w n * residual D a f n

lemma total_eq (P : Pane) (D : Finset ℕ) (a : ℕ → ℝ) (f : ℕ) :
    P.total D a f = ∑ d ∈ D, a d *
      ∑ e ∈ D, a e * (if (d*f).Coprime e then P.missing d e f else 0) := by
  unfold total
  simp_rw [residual_sum,mul_sum,sum_comm (s := P.span) (t := D)]
  apply sum_congr rfl;intro d _
  apply sum_congr rfl;intro e _
  unfold missing paired
  rw [sum_div]
  simp_rw [← sum_sub_distrib]
  by_cases h : (d*f).Coprime e
  · simp only [ite_eq_left h,mul_sum]
    apply sum_congr rfl
    intro n _
    ring
  simp only [ite_eq_right h,mul_zero,sum_const_zero]

lemma total_rows (P : Pane) (R L : Finset ℕ) (b c : ℕ → ℝ) (f : ℕ) :
    P.total (products R L) (coeff R L b c) f =
      ∑ d ∈ products R L, coeff R L b c d *
        ∑ r ∈ R, b r * (if (d*f).Coprime r then P.row L c f d r else 0) := by
  rw [total_eq]
  apply sum_congr rfl
  intro d _
  have hh := regroup R L b c (fun e => if (d*f).Coprime e then P.missing d e f else 0)
    (RingHom.id ℝ)
  simp only [RingHom.id_apply] at hh
  rw [hh]
  congr 1
  apply sum_congr rfl
  intro r _
  by_cases h : (d*f).Coprime r
  · have hd := (Nat.coprime_mul_iff_left.mp h).1
    rw [ite_eq_left h,row,fibre,sum_filter,mul_sum]
    apply sum_congr rfl;intro l _
    have ht : (d*f).Coprime (r*l) ↔ d.Coprime (r*l) ∧ f.Coprime l := by
      rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_left (k := l)]
      tauto
    simp only [ht,mul_ite,mul_zero,mul_assoc]
  simp [Nat.coprime_mul_iff_right,h]

lemma total_cauchy {W : Frame} {R L F : Finset ℕ} {b c ω : ℕ → ℝ} {A B : ℝ}
    (P : Pane) (h : W.Covers (products R L) R)
    (ha : ∀ d ∈ products R L, |coeff R L b c d| ≤ A) (hb : ∀ r ∈ R, |b r| ≤ B)
    (hω : Distribution F ω) :
    (∑ f ∈ F, ω f * P.total (products R L) (coeff R L b c) f)^2 ≤
      (↑(products R L).card:ℝ) * R.card * (A*B)^2 *
        ∑ f ∈ F, ω f * P.energy W L c f := by
  apply (hω.cauchy _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro f hf
  rw [mul_left_comm (_ * (A*B)^2),total_rows]
  exact mul_le_mul_of_nonneg_left (h.cauchy ha hb (P.row L c f) (fun d r => (d*f).Coprime r))
    (hω.nn _ hf)

end Pane

/-- A two-axis identity. The axes are extended from relatively prime partners
to the whole set, paying only partners excluded by a common factor. -/
lemma split_axes (T : Finset ℕ) (a b : ℕ → ℝ) :
    (∑ l ∈ T, a l)^2 =
      (∑ l ∈ T, ∑ l' ∈ T with l.Coprime l',
        ((a l+b l)*(a l'+b l') - b l*b l')) -
      2*(∑ l ∈ T, a l * ∑ l' ∈ T with l.Coprime l', b l') +
      ∑ l ∈ T, ∑ l' ∈ T with ¬ l.Coprime l', a l * a l' := by
  have h : (∑ l ∈ T, ∑ l' ∈ T with l.Coprime l', b l * a l') =
      ∑ l ∈ T, ∑ l' ∈ T with l.Coprime l', a l * b l' := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro l' _
    simp only [Nat.coprime_comm (n := l),mul_comm (b l')]
  have hh : (∑ l ∈ T, a l)^2 =
      (∑ l ∈ T, ∑ l' ∈ T with l.Coprime l', a l * a l') +
      ∑ l ∈ T, ∑ l' ∈ T with ¬ l.Coprime l', a l * a l' := by
    rw [← sum_add_distrib,sq,sum_mul]
    apply sum_congr rfl
    intro l _
    rw [mul_sum,sum_filter_add_sum_filter_not]
  rw [hh]
  simp only [add_mul,mul_add,add_sub_assoc,sub_self,add_zero,sum_add_distrib,
    mul_sum (s := T.filter _),h]
  ring

namespace Pane
variable {P : Pane} {d r l l' f : ℕ} {L : Finset ℕ} {c : ℕ → ℝ} {V Y B C μ : ℝ}

def tile (P : Pane) (f d r l l' : ℕ) :=
  P.paired d (r*l) f * P.paired d (r*l') f - P.expected d (r*l) * P.expected d (r*l')

def joined (P : Pane) (L : Finset ℕ) (c : ℕ → ℝ) (f d r : ℕ) : ℝ :=
  ∑ l ∈ fibre L d r f, ∑ l' ∈ fibre L d r f with l.Coprime l',
    c l * c l' * P.tile f d r l l'

def horiz (P : Pane) (L : Finset ℕ) (c : ℕ → ℝ) (f d r : ℕ) : ℝ :=
  P.row L c f d r * ∑ l' ∈ L, c l' * P.expected d (r*l')

def collisionCost (P : Pane) (L : Finset ℕ) (f d r : ℕ) : ℝ :=
  ∑ l ∈ fibre L d r f, ∑ l' ∈ fibre L d r f with ¬ l.Coprime l',
    |P.missing d (r*l) f| * |P.missing d (r*l') f|

def axisCost (P : Pane) (L : Finset ℕ) (f d r : ℕ) : ℝ :=
  ∑ l ∈ L, |P.missing d (r*l) f|

lemma axis_tail (hl : Rows L c V C B) (hd : d.Coprime r)
    (hB : 0 < B) (hp : 0 < d*f*l)
    (ht : ((d*f*l).divisors.card:ℝ) ≤ Y) (hm : 0 ≤ μ)
    (hs : Y*(4*V/B)*μ ≤ 1)
    (he : ∀ l' ∈ L, P.expected d (r*l') ≤ μ) :
    |(∑ l' ∈ L, c l' * P.expected d (r*l')) -
      (∑ l' ∈ fibre L d r f with l.Coprime l', c l' * P.expected d (r*l'))| ≤ C := by
  have h (l' : ℕ) : (d*f*l).Coprime l' ↔ (d.Coprime (r*l') ∧ f.Coprime l') ∧ l.Coprime l' := by
    rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
    tauto
  let g (l' : ℕ) := c l' * P.expected d (r*l')
  have h' : ((fibre L d r f).filter (l.Coprime)) = L.filter ((d*f*l).Coprime) := by
    ext l'
    rw [mem_filter,mem_filter,fibre_mem,h,and_assoc]
  rw [h',← sum_filter_add_sum_filter_not L ((d*f*l).Coprime) g,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _i ∈ L with ¬ (d*f*l).Coprime _i, C*μ)
  · apply sum_le_sum
    intro i hi
    rw [abs_mul,abs_of_nonneg (expected_nn _ _ _)]
    exact mul_le_mul (hl.bound _ (mem_filter.mp hi).1) (he _ (mem_filter.mp hi).1)
      (expected_nn _ _ _) hl.nn
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  apply mul_le_of_le_one_right hl.nn
  have hv := hl.pos
  exact (mul_le_mul_of_nonneg_right ((hl.exclude hB hp).trans
      (mul_le_mul_of_nonneg_right ht (by positivity))) hm).trans hs

end Pane

end
end AdjacentPair.Long

end FileWalkFibre

section FileWalkSplit

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

def cutoff : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def chi (x : ℝ) : ℂ := cutoff x

lemma chi_one {x : ℝ} (h : |x| ≤ 1) : chi x = 1 := by
  rw [chi,cutoff.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero];exact h),Complex.ofReal_one]

lemma chi_norm (x : ℝ) : ‖chi x‖ ≤ 1 := by
  rw [chi,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cutoff.nonneg)]
  exact cutoff.le_one

lemma chi_off (x : ℝ) (h : x ∉ Set.Icc (-2) 2) : chi x = 0 := by
  rw [chi,cutoff.zero_of_le_dist (by
    rw [Real.dist_eq,sub_zero]
    exact le_of_not_ge fun he => h (abs_le.mp he)),Complex.ofReal_zero]

lemma chi_jet (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, Jet k chi x C := by
  apply jet_compact _ (Complex.ofRealCLM.contDiff.comp cutoff.contDiff) (A := 2)
  exact fun x h => chi_off _ (fun hx => h.not_ge (abs_le.mpr hx))

@[simp] lemma chi_star (x : ℝ) : star (chi x) = chi x := by simp [chi]

namespace Series

variable {U : ℕ} {t a : ℤ} {z N : ℝ}

def modulus (U : ℕ) := 8*U
def samples (U : ℕ) := band (2*U)
def coeff (U : ℕ) (a : ℤ) (z : ℝ) :=
  (∑ b ∈ samples U, chi (b/U) * wave (-(b:ℝ)*(a/(modulus U:ℝ) - z))) /
    (modulus U:ℂ)

lemma orthogonal (hU : 0 < U) (ht : |(t:ℝ)| ≤ U) {b : ℤ} (hb : b ∈ samples U) :
    (∑ a ∈ centered (modulus U), wave (((t:ℝ)-b) * a / modulus U)) =
      if b = t then (modulus U:ℂ) else 0 := by
  have hq : NeZero (modulus U) := ⟨by unfold modulus;positivity⟩
  have hs := sum_wave (modulus U) (t-b)
  rw [Int.cast_sub] at hs
  rw [hs]
  have h : (↑(modulus U):ℤ) ∣ t-b ↔ b = t := by
    constructor
    · intro hd
      refine (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd ?_)).symm
      have h1 : |t| ≤ (U:ℤ) := by exact_mod_cast ht
      have h2 : |b| ≤ 2*(U:ℤ) := by
        exact_mod_cast (mem_band (by positivity : (0:ℝ) ≤ 2*U)).mp hb
      unfold modulus
      exact (abs_sub _ _).trans_lt (by omega)
    · rintro rfl
      simp
  simp only [h]


lemma reconstruct (hU : 0 < U) (ht : |(t:ℝ)| ≤ U) (z : ℝ) :
    ∑ a ∈ centered (modulus U), coeff U a z * wave ((t:ℝ)*a/modulus U) =
      wave (t*z) := by
  have hq : 0 < modulus U := by unfold modulus;positivity
  have hs : t ∈ samples U := (mem_band (by positivity)).mpr (by linarith)
  unfold coeff
  simp_rw [div_mul_eq_mul_div,sum_mul,← sum_div]
  rw [sum_comm]
  have he (b : ℤ) (hb : b ∈ samples U) :
      (∑ a ∈ centered (modulus U),
        chi (b/U) * wave (-(b:ℝ)*(a/(modulus U:ℝ) - z)) * wave ((t:ℝ)*a/modulus U)) =
      chi (b/U) * wave (b*z) * (if b = t then (modulus U:ℂ) else 0) := by
    rw [← orthogonal hU ht hb,mul_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_assoc,mul_assoc,← wave_add,← wave_add]
    congr 2
    ring
  rw [sum_congr rfl he,sum_eq_single_of_mem t hs]
  · have hm : |(t:ℝ)/U| ≤ 1 := by
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < U),div_le_one (by positivity)]
      exact ht
    rw [ite_eq_left rfl,chi_one hm,one_mul,mul_div_cancel_right₀ _ (by exact_mod_cast hq.ne')]
  exact fun b _ h => by rw [ite_eq_right h,mul_zero]

lemma nearest (h : |z| ≤ 3/4) :
    ∃ t : ℝ, |t| ≤ 1/2 ∧ |z|/3 ≤ |t| ∧ ∀ b : ℤ, wave (-(b:ℝ)*z) = wave (-(b:ℝ)*t) := by
  rw [abs_le] at h
  by_cases ht : |z| ≤ 1/2
  · exact ⟨z,ht,by linarith [abs_nonneg z],fun _ => rfl⟩
  rw [abs_le,not_and_or] at ht
  rcases ht with ha|ha
  · refine ⟨z+1,abs_le.mpr ⟨by linarith,by linarith⟩,?_,fun b => ?_⟩
    · rw [abs_of_neg (by linarith : z < 0),abs_of_nonneg (by linarith : 0 ≤ z+1)]
      linarith
    rw [mul_add,wave_add,mul_one,← Int.cast_neg,wave_int,mul_one]
  · refine ⟨z-1,abs_le.mpr ⟨by linarith,by linarith⟩,?_,fun b => ?_⟩
    · rw [abs_of_pos (by linarith : 0 < z),abs_of_nonpos (by linarith : z-1 ≤ 0)]
      linarith
    rw [mul_sub,mul_one,sub_neg_eq_add,wave_add,wave_int,mul_one]

lemma tail {k : ℕ} {D : ℝ} (hU : 0 < U) (hk : (k:ℝ) ≤ 2*U)
    (hjet : ∀ x, Jet k chi x D) (hN : 0 < N) (hq : 2*N < modulus U)
    (hz : (modulus U:ℝ)*|z| ≤ N/2) (ha : a ∈ centered (modulus U)) (ha' : a ∉ band N) :
    ‖coeff U a z‖ ≤ 5*D*(48/N)^k := by
  have hp : 0 < modulus U := by unfold modulus;positivity
  have hp' : (0:ℝ) < modulus U := by positivity
  have h1 : |(a:ℝ)/(modulus U:ℝ)| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']
    have h2 : 2*|(a:ℝ)| ≤ modulus U := by exact_mod_cast centered_size ha
    linarith
  have hz' : |z| ≤ 1/4 := by rw [← mul_le_mul_iff_right₀ hp'];linarith
  obtain ⟨t,ht,ht',he⟩ := nearest ((abs_sub _ _).trans (by linarith : |(a:ℝ)/(modulus U:ℝ)|+|z| ≤ 3/4))
  have h2 : N < |(a:ℝ)| := not_le.mp (fun h => ha' ((mem_band hN.le).mpr h))
  have h3 : N ≤ 48 * U * |t| := by
    have h4 := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub ((a:ℝ)/(modulus U:ℝ)) z) hp'.le
    rw [abs_div,abs_of_pos hp',mul_sub,mul_div_cancel₀ _ hp'.ne'] at h4
    have h5 := mul_le_mul_of_nonneg_left ht' hp'.le
    rw [show (↑(modulus U):ℝ) = 8*U by simp [modulus]] at h4 h5 hz
    linarith
  have ht0 : 0 < |t| := pos_of_mul_pos_right (hN.trans_le h3) (by positivity)
  have hdiv : 1 / ((U:ℝ)*|t|) ≤ 48/N := by
    rw [div_le_div_iff₀ (by positivity) hN]
    linarith
  have hd := (hjet 0).cost
  rw [coeff,norm_div,Complex.norm_natCast,div_le_iff₀ hp']
  simp_rw [he]
  apply (truncate (H := (U:ℝ)) (by positivity) (R := 2) (by norm_num)
    (by exact_mod_cast (show 1 ≤ 2*U by omega)) hk (hjet 0).smooth
    (fun x => (hjet x).bound k le_rfl) chi_off ht0 ht).trans
  apply le_trans (b := 20*2*(U:ℝ)*D*(48/N)^k)
  · gcongr
  unfold modulus
  push_cast
  exact le_of_eq (by ring)


lemma series {k : ℕ} {D : ℝ} (hU : 0 < U) (hk : (k:ℝ) ≤ 2*U)
    (hjet : ∀ x, Jet k chi x D) (hN : 0 < N) (hq : 2*N < modulus U)
    (hz : (modulus U:ℝ)*|z| ≤ N/2) (ht : |(t:ℝ)| ≤ U) :
    ‖wave (t*z) - ∑ a ∈ band N, coeff U a z * wave ((t:ℝ)*a/modulus U)‖ ≤
      (modulus U:ℝ) * (5*D*(48/N)^k) := by
  rw [← reconstruct hU ht,← sum_sdiff_eq_sub (band_sub_centered hN.le hq)]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _a ∈ centered (modulus U) \ band N, 5*D*(48/N)^k)
  · apply sum_le_sum
    intro a ha
    rw [norm_mul,wave_norm,mul_one]
    exact tail hU hk hjet hN hq hz (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2
  rw [sum_const,nsmul_eq_mul]
  have hd := (hjet 0).cost
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card sdiff_subset).trans_eq (centered_card _))) (by positivity)

end Series
end
end AdjacentPair.Long

end FileWalkSplit

section FileWalkJets

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

def flank : ContDiffBump (5/2:ℝ) := ⟨3/2,2,by norm_num,by norm_num⟩

def side (x : ℝ) : ℂ := flank x

lemma flank_one {x : ℝ} (h : x ∈ Set.Icc 1 4) : flank x = 1 := by
  apply flank.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
  change -(3/2:ℝ) ≤ _ ∧ _ ≤ 3/2
  constructor <;> linarith [h.1,h.2]

lemma flank_support {x : ℝ} (h : flank x ≠ 0) : x ∈ Set.Icc (1/2) 5 := by
  have ht : |x-5/2| < 2 := by
    by_contra! hn
    exact h (flank.zero_of_le_dist (by rw [Real.dist_eq];exact hn))
  rw [abs_lt] at ht
  exact ⟨by linarith,by linarith⟩

lemma side_norm (x : ℝ) : ‖side x‖ ≤ 1 := by
  rw [side,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg flank.nonneg]
  exact flank.le_one

lemma side_off (x : ℝ) (h : x ∉ Set.Icc (1/2) 5) : side x = 0 := by
  rw [side,show flank x = 0 by exact of_not_not (fun hn => h (flank_support hn)),Complex.ofReal_zero]

lemma side_jet (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, Jet k side x C := by
  apply jet_compact _ (Complex.ofRealCLM.contDiff.comp flank.contDiff) (A := 5)
  exact fun x hx => side_off _ (fun h => hx.not_ge (abs_le.mpr ⟨by linarith [h.1],h.2⟩))

def bend (α x : ℝ) := side x * wave (α * safeInv x)
def twist (β x : ℝ) := chi x * wave (β*x)

lemma bend_off (α x : ℝ) (h : x ∉ Set.Icc (1/2) 5) : bend α x = 0 := by
  rw [bend,side_off _ h,zero_mul]

lemma twist_off (β x : ℝ) (h : x ∉ Set.Icc (-2) 2) : twist β x = 0 := by
  rw [twist,chi_off _ h,zero_mul]

lemma jet_scale {k : ℕ} {C B β : ℝ} {g : ℝ → ℂ} (hg : ∀ x, Jet k g x C)
    (hb : |β| ≤ B) (hB : 1 ≤ B) (x : ℝ) :
    Jet k (fun z => g (β*z)) x (k.factorial*C*B^k) := by
  let f (z : ℝ) := z-x
  let G (z : ℝ) := g (z+β*x)
  have hf : Jet k f x 1 := by
    refine ⟨contDiff_id.sub contDiff_const,fun j hj => ?_⟩
    have hh := (jet_id k (show |(0:ℝ)| ≤ 1 by norm_num) le_rfl).bound _ hj
    have he := congrFun (iteratedDeriv_comp_add_const j (fun t : ℝ => t) (-x)) x
    simp only [add_neg_cancel] at he
    simpa only [f,sub_eq_add_neg,he] using hh
  have hG (w : ℝ) : Jet k G w C := by
    refine ⟨(hg 0).smooth.comp (contDiff_id.add contDiff_const),fun j hj => ?_⟩
    unfold G
    rw [iteratedDeriv_comp_add_const]
    exact (hg _).bound _ hj
  have hu := hf.const_mul (show ‖β‖ ≤ B from hb)
  rw [mul_one] at hu
  have hh := (hG _).comp hu hB
  exact (show (fun z => G (β*f z)) = (fun z => g (β*z)) by
    funext z;unfold G f;congr 1;ring) ▸ hh

namespace Series

def response (U : ℕ) (a : ℤ) (ρ A x : ℝ) :=
  side (ρ*x) * coeff U a (A * safeInv x)

lemma response_off {ρ : ℝ} (hρ : ρ ∈ Set.Icc (1/4) 1) (U : ℕ) (a : ℤ) (A x : ℝ)
    (h : x ∉ Set.Icc (1/4) 64) : response U a ρ A x = 0 := by
  rw [response,side_off,zero_mul]
  intro hx
  apply h
  have hp : 0 < ρ := by linarith [hρ.1]
  constructor <;> rw [← mul_le_mul_iff_right₀ hp] <;> linarith [hx.1,hx.2,hρ.1,hρ.2]


lemma jet_recip (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ B : ℝ, 1 ≤ B → ∀ α : ℝ, |α| ≤ B →
      ∀ x, Jet k (fun z => wave (α * safeInv z)) x (C * B^k) := by
  obtain ⟨D,hD,h⟩ := jet_safeInv k
  obtain ⟨F,hF,hf⟩ := jet_wave k
  refine ⟨max 1 (k.factorial*F*D^k),le_max_left _ _,?_⟩
  intro B hB α ha x
  have hp := one_le_mul_of_one_le_of_one_le hB hD
  have ha' : ‖α‖ ≤ B := ha
  apply ((hf _).comp ((h x).const_mul ha') hp).raise
  rw [mul_pow]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity))

lemma coeff_jet {U : ℕ} {a : ℤ} {k : ℕ} {A C B : ℝ}
    (hU : 0 < U) (hA : 2*U*|A| ≤ B)
    (h : ∀ α : ℝ, |α| ≤ B → ∀ x, Jet k (fun z => wave (α * safeInv z)) x C)
    (x : ℝ) :
    Jet k (fun z => coeff U a (A * safeInv z)) x C := by
  let g (b : ℤ) (z : ℝ) := chi (b/U) * wave (-(b:ℝ)*(a/(modulus U:ℝ) - A * safeInv z))
  have hh (b : ℤ) (hb : b ∈ samples U) : Jet k (g b) x C := by
    have hu : |(b:ℝ)| ≤ 2*U := (mem_band (by positivity)).mp hb
    have hα : |(b:ℝ)*A| ≤ B := by rw [abs_mul];exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans hA
    have hn : ‖chi (b/U)*wave (-(b:ℝ)*(a/(modulus U:ℝ)))‖ ≤ 1 := by
      rw [norm_mul,wave_norm,mul_one];exact chi_norm _
    have hi := (h _ hα x).const_mul hn
    rw [one_mul] at hi
    have he : g b = (fun z => chi (b/U)*wave (-(b:ℝ)*(a/(modulus U:ℝ))) *
        wave (b*A*safeInv z)) := by
      funext z;unfold g;rw [mul_assoc,← wave_add];congr 2;ring
    rw [he]
    exact hi
  have hu : 0 < modulus U := by unfold modulus;positivity
  have hc := (hh 0 ((mem_band (by positivity)).mpr (by simp))).cost
  have hn : ((samples U).card:ℝ) ≤ (modulus U:ℝ) := by
    apply (card_band (by positivity : (0:ℝ) ≤ 2*U)).trans
    simp only [modulus,Nat.cast_mul,Nat.cast_ofNat]
    linarith [show (1:ℝ) ≤ U by exact_mod_cast hU]
  have hs := jet_sum (w := fun _ => C) _ hh
  rw [sum_const,nsmul_eq_mul] at hs
  have hj := hs.mul_const (le_refl ‖(modulus U:ℂ)⁻¹‖)
  simp only [norm_inv,Complex.norm_natCast] at hj
  simp only [coeff,div_eq_mul_inv (b := (modulus U:ℂ))]
  apply hj.raise
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity : (0:ℝ) < modulus U),mul_comm C]
  exact mul_le_mul_of_nonneg_right hn hc


structure Budget (k : ℕ) (C : ℝ) : Prop where
  large : 1 ≤ C
  basic : ∀ x, Jet k chi x C
  linear : ∀ B : ℝ, 1 ≤ B → ∀ β : ℝ, |β| ≤ B → ∀ x, Jet k (twist β) x (C * B^k)
  reciprocal : ∀ B : ℝ, 1 ≤ B → ∀ β : ℝ, |β| ≤ B → ∀ x, Jet k (bend β) x (C * B^k)
  modulated : ∀ B : ℝ, 1 ≤ B → ∀ U : ℕ, 0 < U → ∀ (a : ℤ) (ρ A : ℝ),
    ρ ∈ Set.Icc (1/4) 1 → 2*U*|A| ≤ B → ∀ x, Jet k (response U a ρ A) x (C * B^k)

lemma budget (k : ℕ) : ∃ C : ℝ, Budget k C := by
  obtain ⟨D,hD,hd⟩ := chi_jet k
  obtain ⟨E,hE,he⟩ := side_jet k
  obtain ⟨F,hF,hf⟩ := jet_wave k
  obtain ⟨G,hG,hg⟩ := jet_recip k
  let C := D + 2^k*D*(k.factorial*F) + 2^k*E*G + 2^k*(k.factorial*E)*G
  have h1 : 0 ≤ (2:ℝ)^k*D*(k.factorial*F) := by positivity
  have h2 : 0 ≤ (2:ℝ)^k*E*G := by positivity
  have h3 : 0 ≤ (2:ℝ)^k*(k.factorial*E)*G := by positivity
  have hc : D ≤ C := by unfold C;linarith
  refine ⟨C,hD.trans hc,fun x => (hd x).raise hc,?_,?_,?_⟩
  · intro B hB β hβ x
    apply ((hd x).mul (jet_scale hf hβ hB x)).raise
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold C;linarith) (by positivity)
  · intro B hB β hβ x
    apply ((he x).mul (hg B hB β hβ x)).raise
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold C;linarith) (by positivity)
  intro B hB U hU a ρ A hρ hA x
  have hc' : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith [hρ.1],hρ.2⟩
  have hs := jet_scale he hc' le_rfl x
  rw [one_pow,mul_one] at hs
  apply (hs.mul (coeff_jet (a := a) hU hA (hg B hB) x)).raise
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold C;linarith) (by positivity)

lemma make_smooth {X k : ℕ} {ε a b C : ℝ} {g : ℝ → ℂ}
    (hx : 1 ≤ (X:ℝ)) (he : 0 ≤ ε) (hc : C ≤ (X:ℝ)^ε)
    (h : ∀ x, Jet k g x C) (ho : ∀ x, x ∉ Set.Icc a b → g x = 0) :
    Smooth X k ε a b g := by
  refine ⟨(h 0).smooth,fun i hi x => ((h x).bound i hi).trans (hc.trans ?_),ho⟩
  exact Real.rpow_le_rpow_of_exponent_le hx (le_mul_of_one_le_right he
    (by linarith [Nat.cast_nonneg (α := ℝ) i]))

end Series
end
end AdjacentPair.Long

end FileWalkJets

section FileWalkPay

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

namespace Pane
variable {P : Pane} {d r l l' f : ℕ} {L : Finset ℕ} {c : ℕ → ℝ} {V Y B C μ : ℝ}

lemma row_error (hl : Rows L c V C B) (hB : 0 < B)
    (hp : ∀ l ∈ L, 0 < d*f*l) (ht : ∀ l ∈ L, ((d*f*l).divisors.card:ℝ) ≤ Y)
    (hm : 0 ≤ μ) (hs : Y*(4*V/B)*μ ≤ 1) (he : ∀ l ∈ L, P.expected d (r*l) ≤ μ) :
    P.row L c f d r ^ 2 ≤ P.joined L c f d r - 2 * P.horiz L c f d r +
      C^2 * (P.collisionCost L f d r + 2 * P.axisCost L f d r) := by
  let T := fibre L d r f
  let a (l : ℕ) := c l * P.missing d (r*l) f
  let b (l : ℕ) := c l * P.expected d (r*l)
  have hsub := fibre_sub L d r f
  have hj : (∑ l ∈ T, ∑ l' ∈ T with l.Coprime l',
      ((a l+b l)*(a l'+b l') - b l*b l')) = P.joined L c f d r := by
    apply sum_congr rfl;intro l _
    apply sum_congr rfl;intro l' _
    have ha (l : ℕ) : a l + b l = c l * P.paired d (r*l) f := by
      unfold a b missing expected
      ring
    rw [ha,ha]
    unfold b tile
    ring
  have he1 (l : ℕ) (hl' : l ∈ T) : |a l| ≤ C * |P.missing d (r*l) f| := by
    unfold a
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hl.bound l (hsub hl')) (abs_nonneg _)
  have h1 : (∑ l ∈ T, ∑ l' ∈ T with ¬ l.Coprime l', a l*a l') ≤
      C^2*P.collisionCost L f d r := by
    unfold collisionCost
    simp_rw [mul_sum]
    apply sum_le_sum;intro l hl'
    apply sum_le_sum;intro i hi
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul (he1 _ hl') (he1 _ (mem_filter.mp hi).1) (abs_nonneg _)
      (mul_nonneg hl.nn (abs_nonneg _))).trans_eq (by ring)
  have h2 : P.horiz L c f d r -
      (∑ l ∈ T, a l * ∑ l' ∈ T with l.Coprime l', b l') ≤
        C^2 * P.axisCost L f d r := by
    have h3 : (∑ l ∈ T, |P.missing d (r*l) f|) ≤ P.axisCost L f d r :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    apply le_trans _ (mul_le_mul_of_nonneg_left h3 (sq_nonneg C))
    change (∑ l ∈ T, a l) * (∑ i ∈ L, b i) - _ ≤ _
    rw [sum_mul,← sum_sub_distrib,mul_sum]
    apply sum_le_sum;intro l hl'
    rw [← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul]
    have hm' := hsub hl'
    have hd := (Nat.coprime_mul_iff_right.mp (fibre_mem.mp hl').2.1).1
    exact (mul_le_mul (he1 l hl') (axis_tail hl hd hB (hp _ hm') (ht _ hm') hm hs he)
      (abs_nonneg _) (mul_nonneg hl.nn (abs_nonneg _))).trans_eq (by ring)
  change (∑ l ∈ T, a l)^2 ≤ _
  rw [split_axes T a b,hj]
  linarith

def nuisance (P : Pane) (W : Frame) (L : Finset ℕ) (Y μ : ℝ) :=
  (P.span.card:ℝ)*Y^3*(Y+4) + 3*W.D.card*W.R.card*L.card*μ

lemma Regular.energy_le (h : Regular P f Y) (W : Frame)
    (hl : Rows L c V C B) (hB : 0 < B)
    (hp : ∀ d ∈ W.D, ∀ l ∈ L, 0 < d*f*l)
    (ht : ∀ d ∈ W.D, ∀ l ∈ L, ((d*f*l).divisors.card:ℝ) ≤ Y)
    (ht' : ∀ l ∈ L, (l.divisors.card:ℝ) ≤ Y)
    (hm : 0 ≤ μ) (hs : Y*(4*V/B)*μ ≤ 1)
    (hh : ∀ d ∈ W.D, ∀ r ∈ W.R, (P.span.card:ℝ) ≤ d * (r * B))
    (he : ∀ d ∈ W.D, ∀ r ∈ W.R, ∀ l ∈ L, P.expected d (r*l) ≤ μ) :
    P.energy W L c f ≤ W.weigh (P.joined L c f) - 2 * W.weigh (P.horiz L c f) +
      1024 * C^2 * P.nuisance W L Y μ := by
  have h1 : (∑ d ∈ W.D, ∑ r ∈ W.R, P.collisionCost L f d r) ≤
      P.span.card*Y^3*(Y+2) + (W.D.card:ℝ)*W.R.card*L.card*μ :=
    h.shared_total hl W.D W.R (fun d r => fibre L d r f) hB
      (fun d _ r _ => fibre_sub _ d r f)
      (fun _ _ _ _ _ hl' => (fibre_mem.mp hl').2.1) hh he ht' hm hs
  have h2 := h.missing_total W.D W.R L he
  have h3 : (∑ d ∈ W.D, ∑ r ∈ W.R, (P.collisionCost L f d r + 2*P.axisCost L f d r)) ≤
      P.nuisance W L Y μ := by
    simp only [sum_add_distrib,← mul_sum,axisCost,nuisance]
    linarith
  apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h3 (by positivity)))
  unfold energy Frame.weigh
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum;intro d hd
  apply sum_le_sum;intro r hr
  have ht0 : 0 ≤ C^2 * (P.collisionCost L f d r + 2 * P.axisCost L f d r) := by
    unfold collisionCost axisCost
    positivity
  apply (mul_le_mul_of_nonneg_left (row_error hl hB (hp d hd) (ht d hd) hm hs
    (he d hd r hr)) (W.nn d hd r hr)).trans
  linarith [mul_le_mul_of_nonneg_right (W.cap d hd r hr) ht0]

end Pane
def slab (H : ℝ) := (Icc (1:ℕ) ⌊64*H⌋₊).filter fun d : ℕ => (d:ℝ)/H ∈ Set.Icc (1/2) 5

lemma slab_mem {H : ℝ} {d : ℕ} (hH : 0 < H) :
    d ∈ slab H ↔ (d:ℝ)/H ∈ Set.Icc (1/2) 5 := by
  rw [slab,mem_filter,and_iff_right_iff_imp]
  intro h
  have hp : (0:ℝ) < d := by linarith [(le_div_iff₀ hH).mp h.1]
  exact mem_Icc.mpr ⟨Nat.cast_pos.mp hp,Nat.le_floor (by linarith [(div_le_iff₀ hH).mp h.2])⟩

lemma slab_bounds {H : ℝ} {d : ℕ} (hH : 0 < H) (hd : d ∈ slab H) :
    H/2 ≤ d ∧ (d:ℝ) ≤ 5*H := by
  have hm := (slab_mem hH).mp hd
  exact ⟨by linarith [(le_div_iff₀ hH).mp hm.1],(div_le_iff₀ hH).mp hm.2⟩

lemma slab_pos {H : ℝ} {d : ℕ} (hd : d ∈ slab H) : 0 < d :=
  (mem_Icc.mp (mem_filter.mp hd).1).1

lemma slab_card {H : ℝ} (hH : 0 < H) : ((slab H).card:ℝ) ≤ 5*H := by
  simpa using mult_count (D := slab H) (p := 1) (by decide) (H := 5*H)
    (by positivity) (fun _ hd => ⟨slab_pos hd,(slab_bounds hH hd).2⟩)

def panel (H P : ℝ) : Frame where
  D := slab H
  R := slab P
  w d r := flank (d/H) * flank (r/P) * (d/H)^2 * (r/P)^2
  nn _ _ _ _ := mul_nonneg (mul_nonneg (mul_nonneg flank.nonneg flank.nonneg)
    (sq_nonneg _)) (sq_nonneg _)
  cap d hd r hr := by
    obtain ⟨hl,hu⟩ := (mem_filter.mp hd).2
    obtain ⟨hl',hu'⟩ := (mem_filter.mp hr).2
    have ht : 0 ≤ (d:ℝ)/H := by linarith
    have ht' : 0 ≤ (r:ℝ)/P := by linarith
    have hfl : 0 ≤ flank (r/P) := flank.nonneg
    have hfd : 0 ≤ flank (d/H) := flank.nonneg
    apply le_trans (b := (1:ℝ)*1*5^2*5^2)
    · gcongr <;> exact flank.le_one
    norm_num

lemma panel_covers {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {D R : Finset ℕ} (hd : ∀ d ∈ D, H ≤ d ∧ (d:ℝ) ≤ 4*H)
    (hr : ∀ r ∈ R, P ≤ r ∧ (r:ℝ) ≤ 4*P) :
    (panel H P).Covers D R := by
  have h {S : ℝ} (hs : 0 < S) {n : ℕ} (hn : S ≤ n ∧ (n:ℝ) ≤ 4*S) :
      (n:ℝ)/S ∈ Set.Icc 1 4 := ⟨(one_le_div hs).mpr hn.1,(div_le_iff₀ hs).mpr hn.2⟩
  have hs : Set.Icc (1:ℝ) 4 ⊆ Set.Icc (1/2) 5 := Set.Icc_subset_Icc (by norm_num) (by norm_num)
  refine ⟨fun d hd' => (slab_mem hH).mpr (hs (h hH (hd d hd'))),
    fun r hr' => (slab_mem hP).mpr (hs (h hP (hr r hr'))),?_⟩
  intro d hd' r hr'
  have h1 := h hH (hd d hd')
  have h2 := h hP (hr r hr')
  simp only [panel,flank_one h1,flank_one h2,one_mul]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1.1) (one_le_pow₀ h2.1)

lemma slab_as_band {H : ℝ} {g : ℝ → ℂ}
    (hH : 0 < H) (ho : ∀ x, x ∉ Set.Icc (1/2) 5 → g x = 0) (t : ℝ) :
    (∑ d ∈ slab H, g (d/H) * wave (-(d:ℝ)*t)) =
      ∑ d ∈ band (5*H), g (d/H) * wave (-(d:ℝ)*t) := by
  let T := (band (5*H)).filter fun d : ℤ => (d:ℝ)/H ∈ Set.Icc (1/2) 5
  rw [← sum_subset (show T ⊆ band (5*H) from filter_subset _ _)]
  · apply sum_bij (fun (d : ℕ) _ => (d:ℤ))
    · intro d hd
      apply mem_filter.mpr
      rw [mem_band (by positivity),Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg d)]
      exact ⟨(slab_bounds hH hd).2,(slab_mem hH).mp hd⟩
    · exact fun _ _ _ _ h => Int.ofNat_inj.mp h
    · intro d hd
      obtain ⟨h1,h2⟩ := (mem_filter.mp hd).2
      have hd0 : 0 ≤ d := by
        have hh := (le_div_iff₀ hH).mp h1
        exact_mod_cast (show (0:ℝ) ≤ d by linarith)
      refine ⟨d.toNat,(slab_mem hH).mpr ?_,Int.toNat_of_nonneg hd0⟩
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hd0]
      exact ⟨h1,h2⟩
    · intro d _;rw [Int.cast_natCast]
  intro d hd hn
  rw [ho _ (fun h => hn (mem_filter.mpr ⟨hd,h⟩)),zero_mul]

lemma bend_decay {k : ℕ} {C B H α t : ℝ}
    (hc : Series.Budget k C) (hB : 1 ≤ B) (ha : |α| ≤ B) (hh : 1 ≤ H)
    (hk : (k:ℝ) ≤ 5*H) (ht : 0 < |t|) (ht' : |t| ≤ 1/2) :
    ‖∑ d ∈ slab H, bend α (d/H) * wave (-(d:ℝ)*t)‖ ≤
      100*H*C*(B/(H*|t|))^k := by
  have hH : 0 < H := zero_lt_one.trans_le hh
  rw [slab_as_band hH (bend_off α)]
  have hs := hc.reciprocal B hB α ha
  apply (truncate hH (R := 5) (by norm_num) (by linarith) hk (hs 0).smooth
    (fun x => (hs x).bound k le_rfl)
    (fun x hx => bend_off α x (fun h => hx ⟨by linarith [h.1],h.2⟩)) ht ht').trans_eq
  rw [div_pow,div_pow,one_pow]
  ring

end
end AdjacentPair.Long

end FileWalkPay

section FileWalkSites

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

structure Grid where
  P : ℝ
  V : ℝ
  J : ℝ
  L : Finset ℕ
  F : Finset ℕ
  M : Finset ℤ
  c : ℕ → ℕ → ℂ
  ω : ℕ → ℂ

namespace Grid

abbrev Function := ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → ℕ → ℂ

def I (g : Grid) := band (2*g.J)

def visit (g : Grid) (φ : Function) :=
  ∑ l ∈ g.L, ∑ l' ∈ g.L with l.Coprime l',
    ∑ f ∈ g.F with f.Coprime (l*l'), ∑ m ∈ g.M, ∑ i ∈ g.I,
      ∑ j ∈ g.I with det l l' i j ≠ 0, ∑ r ∈ slab g.P, φ l l' f m i j r

def Uniform (g : Grid) (φ : Function) (B : ℝ) :=
  ∀ l ∈ g.L, ∀ l' ∈ g.L, l.Coprime l' → ∀ f ∈ g.F, f.Coprime (l*l') →
    ∀ m ∈ g.M, ∀ i ∈ g.I, ∀ j ∈ g.I, det l l' i j ≠ 0 → ∀ r ∈ slab g.P,
      ‖φ l l' f m i j r‖ ≤ B

def volume (g : Grid) :=
  (g.L.card:ℝ) * (g.L.card * (g.F.card * (g.M.card * (g.I.card * (g.I.card * (slab g.P).card:ℝ)))))

variable {g : Grid} {φ : Function} {B : ℝ}

lemma sum_major {α : Type*} (s : Finset α) {b : ℝ} (hb : 0 ≤ b)
    {f : α → ℂ} {u : Finset α} (hu : u ⊆ s) (h : ∀ i ∈ u, ‖f i‖ ≤ b) :
    ‖∑ i ∈ u, f i‖ ≤ s.card * b := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hu)) hb

lemma Uniform.total (h : g.Uniform φ B) (hb : 0 ≤ B) :
    ‖g.visit φ‖ ≤ g.volume * B := by
  unfold volume visit
  simp only [mul_assoc]
  apply sum_major _ (by positivity) Subset.rfl;intro l hl
  apply sum_major _ (by positivity) (filter_subset _ _);intro l' hl'
  apply sum_major _ (by positivity) (filter_subset _ _);intro f hf
  apply sum_major _ (by positivity) Subset.rfl;intro m hm
  apply sum_major _ (by positivity) Subset.rfl;intro i hi
  apply sum_major _ (by positivity) (filter_subset _ _);intro j hj
  exact sum_major _ hb Subset.rfl (h l hl l' (mem_filter.mp hl').1 (mem_filter.mp hl').2
    f (mem_filter.mp hf).1 (mem_filter.mp hf).2 m hm i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2)

lemma visit_sub (g : Grid) (φ ψ : Function) :
    g.visit φ - g.visit ψ =
      g.visit (fun l l' f m i j r => φ l l' f m i j r - ψ l l' f m i j r) := by
  simp only [visit,sum_sub_distrib]

lemma visit_sum {ι : Type*} (g : Grid) (s : Finset ι) (ψ : ι → Function) :
    (∑ t ∈ s, g.visit (ψ t)) =
      g.visit (fun l l' f m i j r => ∑ t ∈ s, ψ t l l' f m i j r) := by
  unfold visit
  rw [sum_comm]
  apply sum_congr rfl;intro l _
  rw [sum_comm]
  apply sum_congr rfl;intro l' _
  rw [sum_comm]
  apply sum_congr rfl;intro f _
  rw [sum_comm]
  apply sum_congr rfl;intro m _
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  exact sum_comm

def geom (g : Grid) (a : ℤ → ℂ) (w₁ w₂ ψ : ℕ → ℕ → ℝ → ℂ) :=
  geometric g.P g.V g.J g.L g.F g.M g.c g.ω a w₁ w₂ ψ

def modulusArg (g : Grid) (l l' r : ℕ) : ℝ := (r:ℝ)*(l*l') / (g.P*g.V^2)

def kernel (g : Grid) : Function := fun l l' f m i j r =>
  g.c l l' * g.ω f * (kl (r*(l*l')) m (f*det l l' i j) / (↑(r*(l*l'):ℕ):ℂ))

structure Shape (g : Grid) : Prop where
  p : 0 < g.P
  v : 0 < g.V
  j : 0 < g.J
  box : ∀ l ∈ g.L, g.V ≤ l ∧ (l:ℝ) ≤ 2*g.V
  cp : ∀ l ∈ g.L, ∀ l' ∈ g.L, l.Coprime l' → ‖g.c l l'‖ ≤ 1
  wt : ∀ f ∈ g.F, ‖g.ω f‖ ≤ 1

lemma Shape.lp (h : g.Shape) {l : ℕ} (hl : l ∈ g.L) : 0 < l :=
  Nat.cast_pos.mp (h.v.trans_le (h.box l hl).1)

lemma Shape.ratio (h : g.Shape) {l l' : ℕ} (hl : l ∈ g.L) (hl' : l' ∈ g.L) :
    g.V^2 / ((l:ℝ)*l') ∈ Set.Icc (1/4) 1 := by
  have hv := h.v
  obtain ⟨ha,hb⟩ := h.box l hl
  obtain ⟨hc,hd⟩ := h.box l' hl'
  have hp : 0 < (l:ℝ)*l' := mul_pos (hv.trans_le ha) (hv.trans_le hc)
  rw [Set.mem_Icc,le_div_iff₀ hp,div_le_one hp]
  constructor
  · nlinarith [mul_le_mul hb hd (by positivity) (by positivity)]
  · rw [sq];gcongr

lemma Shape.cancel (h : g.Shape) {l l' : ℕ} (hl : l ∈ g.L) (hl' : l' ∈ g.L) (r : ℕ) :
    g.V^2 / ((l:ℝ)*l') * g.modulusArg l l' r = r/g.P := by
  have hv := h.v
  have hp := h.p
  have ha := h.lp hl
  have hb := h.lp hl'
  unfold modulusArg
  field_simp


lemma kl_basic (q : ℕ) (m n : ℤ) : ‖kl q m n / (q:ℂ)‖ ≤ 1 := by
  by_cases h : q = 0
  · simp [h]
  have hn : NeZero q := ⟨h⟩
  have hc (a : ZMod q) : ‖ZMod.stdAddChar a‖ = 1 := by
    have ht := wave_residue q (a.val:ℤ)
    rw [Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val] at ht
    rw [← ht,wave_norm]
  rw [norm_div,Complex.norm_natCast,div_le_one (by positivity),kl_units]
  apply (norm_sum_le _ _).trans
  simp only [hc,sum_const,nsmul_eq_mul,mul_one,card_univ]
  exact_mod_cast (Fintype.card_le_of_injective (fun u : (ZMod q)ˣ => (u:ZMod q))
    (fun _ _ hu => Units.ext hu)).trans_eq (ZMod.card q)

lemma Shape.kernel_bound (h : g.Shape) : g.Uniform g.kernel 1 := by
  intro l hl l' hl' hll f hf _ m _ i _ j _ _ r _
  unfold kernel
  rw [norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (kl_basic _ _ _)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (h.wt _ hf)).trans (h.cp _ hl _ hl' hll))

def mode (g : Grid) (a : ℤ → ℂ) (w₁ w₂ ψ : ℕ → ℕ → ℝ → ℂ) : Function :=
  fun l l' f m i j r => g.kernel l l' f m i j r *
    (a m * w₁ l l' (i/g.J) * w₂ l l' (j/g.J) * ψ l l' (g.modulusArg l l' r))

lemma Shape.geom_eq (_h : g.Shape)
    (a : ℤ → ℂ) (w₁ w₂ ψ : ℕ → ℕ → ℝ → ℂ)
    (ho : ∀ l ∈ g.L, ∀ l' ∈ g.L, ∀ r : ℕ, r ∉ slab g.P → ψ l l' (g.modulusArg l l' r) = 0) :
    g.geom a w₁ w₂ ψ = g.visit (g.mode a w₁ w₂ ψ) := by
  unfold geom geometric visit I
  simp only [mul_sum]
  apply sum_congr rfl;intro l hl
  apply sum_congr rfl;intro l' hl'
  apply sum_congr rfl;intro f _
  apply sum_congr rfl;intro m _
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  rw [← sum_subset (show slab g.P ⊆ Icc (1:ℕ) ⌊64*g.P⌋₊ from filter_subset _ _)]
  · apply sum_congr rfl;intro r _
    unfold mode kernel modulusArg
    ring
  intro r _ hr
  have hh := ho l hl l' (mem_filter.mp hl').1 r hr
  unfold modulusArg at hh
  simp only [hh,mul_zero]


open Series

def numer (n n' : ℤ) (l l' : ℕ) (i j : ℤ) : ℤ := n' * l * j - n * l' * i

def turn (n n' : ℤ) (d l l' : ℕ) (m i j : ℤ) : ℤ :=
  numer n n' l l' i j - (d:ℤ)^2 * m

def speed (g : Grid) (d : ℕ) := ((d:ℝ)*g.P*g.V^2)⁻¹

def linear (g : Grid) (n : ℤ) (U : ℕ) (a : ℤ) (l : ℕ) :=
  (n:ℝ)*l*g.J*a/modulus U

def tone (d U : ℕ) (a m : ℤ) := wave (-((d:ℝ)^2)*m*a/modulus U)

def first (g : Grid) (n : ℤ) (U : ℕ) (a : ℤ) (_l l' : ℕ) :=
  twist (-(g.linear n U a l'))

def second (g : Grid) (n' : ℤ) (U : ℕ) (a : ℤ) (l _l' : ℕ) :=
  twist (g.linear n' U a l)

def modulation (g : Grid) (d U : ℕ) (a : ℤ) (l l' : ℕ) :=
  response U a (g.V^2/((l:ℝ)*l')) (g.speed d)

def modulated (g : Grid) (n n' : ℤ) (d U : ℕ) (a : ℤ) : Function :=
  g.mode (tone d U a) (g.first n U a) (g.second n' U a) (g.modulation d U a)

def amplitude (g : Grid) : Function := fun l l' f m i j r =>
  g.kernel l l' f m i j r * chi (i/g.J) * chi (j/g.J) * side (r/g.P)

def direct (g : Grid) (n n' : ℤ) (d : ℕ) : Function := fun l l' f m i j r =>
  g.amplitude l l' f m i j r *
    wave ((turn n n' d l l' m i j:ℝ) * (g.speed d * safeInv (g.modulusArg l l' r)))

lemma Shape.modulated_geom (h : g.Shape) (n n' : ℤ) (d U : ℕ) (a : ℤ) :
    g.visit (g.modulated n n' d U a) =
      g.geom (tone d U a) (g.first n U a) (g.second n' U a) (g.modulation d U a) := by
  symm
  apply h.geom_eq
  intro l hl l' hl' r hr
  rw [modulation,response,h.cancel hl hl',side_off _ (fun ht => hr ((slab_mem h.p).mpr ht)),zero_mul]

lemma Shape.modulated_eq (h : g.Shape) (n n' : ℤ) (d U : ℕ) (a : ℤ)
    {l l' : ℕ} (hl : l ∈ g.L) (hl' : l' ∈ g.L) (f : ℕ) (m i j : ℤ) (r : ℕ) :
    g.modulated n n' d U a l l' f m i j r =
      g.amplitude l l' f m i j r *
        (Series.coeff U a (g.speed d * safeInv (g.modulusArg l l' r)) *
          wave ((turn n n' d l l' m i j:ℝ) * a / modulus U)) := by
  have hj := h.j
  have ht : wave ((turn n n' d l l' m i j:ℝ) * a / modulus U) =
      tone d U a m * wave (-(g.linear n U a l')*(i/g.J)) * wave (g.linear n' U a l*(j/g.J)) := by
    rw [tone,← wave_add,← wave_add,turn,numer,linear,linear]
    congr 1
    push_cast
    field_simp
    ring
  unfold modulated mode first second twist modulation amplitude
  rw [response,h.cancel hl hl',ht]
  ring

lemma Shape.amplitude_bound (h : g.Shape) : g.Uniform g.amplitude 1 := by
  intro l hl l' hl' hc f hf hfc m hm i hi j hj hn r hr
  unfold amplitude
  rw [norm_mul,norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (side_norm _)).trans
    ((mul_le_of_le_one_right (by positivity) (chi_norm _)).trans
      ((mul_le_of_le_one_right (by positivity) (chi_norm _)).trans
        (h.kernel_bound l hl l' hl' hc f hf hfc m hm i hi j hj hn r hr)))


structure Fit (g : Grid) (n n' : ℤ) (d U : ℕ) (N : ℝ) : Prop where
  shape : g.Shape
  pos : 0 < U
  large : 1 ≤ N
  room : 2*N < modulus U
  slow : (modulus U:ℝ)*|g.speed d| ≤ N/8
  front : ∀ l ∈ g.L, |(n:ℝ)| *l*g.J ≤ U/8
  back : ∀ l ∈ g.L, |(n':ℝ)| *l*g.J ≤ U/8
  last : ∀ m ∈ g.M, (d:ℝ)^2*|(m:ℝ)| ≤ U/2

variable {n n' : ℤ} {d U : ℕ} {N : ℝ}

lemma Fit.turn_le (h : g.Fit n n' d U N) {l l' : ℕ} (hl : l ∈ g.L) (hl' : l' ∈ g.L)
    {m i j : ℤ} (hm : m ∈ g.M) (hi : i ∈ g.I) (hj : j ∈ g.I) :
    |(turn n n' d l l' m i j:ℝ)| ≤ U := by
  have hp := h.shape.j
  have he {b t : ℤ} {s : ℕ} (ht : t ∈ g.I) (hb : |(b:ℝ)| *s*g.J ≤ U/8) :
      |(b:ℝ)*s*t| ≤ U/4 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
    have ht' := (mem_band (by positivity : (0:ℝ) ≤ 2*g.J)).mp ht
    linarith [mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ |(b:ℝ)| *s)]
  unfold turn numer
  push_cast
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) (le_refl _)).trans
  rw [abs_mul ((d:ℝ)^2),abs_of_nonneg (sq_nonneg (d:ℝ))]
  linarith [he hi (h.front _ hl'),he hj (h.back _ hl),h.last m hm]

lemma Fit.phase_le (h : g.Fit n n' d U N) {l l' r : ℕ} (hl : l ∈ g.L) (hl' : l' ∈ g.L)
    (hr : r ∈ slab g.P) :
    (modulus U:ℝ)*|g.speed d * safeInv (g.modulusArg l l' r)| ≤ N/2 := by
  have ht := (slab_mem h.shape.p).mp hr
  have ha := h.shape.ratio hl hl'
  have hv : 1/2 ≤ g.modulusArg l l' r := by
    have ho : 0 < g.modulusArg l l' r := by
      have h1 := h.shape.lp hl
      have h2 := h.shape.lp hl'
      have h3 := slab_pos hr
      have h4 := h.shape.p
      have h5 := h.shape.v
      unfold modulusArg
      positivity
    have hh := (h.shape.cancel hl hl' r)
    linarith [ht.1,mul_le_of_le_one_left ho.le ha.2]
  have hx : 1/4 ≤ |g.modulusArg l l' r| := by linarith [le_abs_self (g.modulusArg l l' r)]
  rw [abs_mul,← mul_assoc,safeInv_eq hx,abs_inv,← div_eq_mul_inv,div_le_iff₀ (by linarith)]
  have hh := h.large
  nlinarith [h.slow]

lemma Fit.linear_le (h : g.Fit n n' d U N) {b a : ℤ} {l : ℕ}
    (ha : a ∈ band N) (hl : |(b:ℝ)| *l*g.J ≤ U/8) :
    |g.linear b U a l| ≤ N := by
  have hn := h.large
  have hu := h.pos
  have hh : 0 < modulus U := by unfold modulus;positivity
  unfold linear
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < modulus U),div_le_iff₀ (by positivity),
    abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg l : (0:ℝ) ≤ l),abs_of_pos h.shape.j]
  have ha' := (mem_band (by linarith : 0 ≤ N)).mp ha
  apply (mul_le_mul hl ha' (abs_nonneg _) (by positivity)).trans
  unfold modulus
  push_cast
  nlinarith

def Estimate (g : Grid) (X K : ℕ) (ε E : ℝ) : Prop :=
  ∀ (a : ℤ → ℂ) (w₁ w₂ ψ : ℕ → ℕ → ℝ → ℂ),
    (∀ m ∈ g.M, ‖a m‖ ≤ 1) →
    (∀ l ∈ g.L, ∀ l' ∈ g.L, l.Coprime l' →
      ‖g.c l l'‖ ≤ 1 ∧ Smooth X K ε (-2) 2 (w₁ l l') ∧
      Smooth X K ε (-2) 2 (w₂ l l') ∧ Smooth X K ε (1/4) 64 (ψ l l')) →
    ‖g.geom a w₁ w₂ ψ‖ ≤ E

lemma Fit.one_mode (h : g.Fit n n' d U N) {X K : ℕ} {ε E C : ℝ}
    (hx : 1 ≤ (X:ℝ)) (he : 0 ≤ ε) (hc : Budget K C) (hcost : C*N^K ≤ (X:ℝ)^ε)
    (hg : g.Estimate X K ε E) {a : ℤ} (ha : a ∈ band N) :
    ‖g.visit (g.modulated n n' d U a)‖ ≤ E := by
  rw [h.shape.modulated_geom]
  apply hg
  · intros;rw [tone,wave_norm]
  intro l hl l' hl' hp
  have hb := h.large
  have hρ := h.shape.ratio hl hl'
  have hv : 2*U*|g.speed d| ≤ N := by
    have hs := h.slow
    unfold modulus at hs
    push_cast at hs
    linarith
  exact ⟨h.shape.cp _ hl _ hl' hp,
    make_smooth hx he hcost
      (hc.linear N hb _ ((abs_neg _).le.trans (h.linear_le ha (h.front _ hl')))) (twist_off _),
    make_smooth hx he hcost
      (hc.linear N hb _ (h.linear_le ha (h.back _ hl))) (twist_off _),
    make_smooth hx he hcost
      (hc.modulated N hb U h.pos a _ _ hρ hv) (response_off hρ _ _ _)⟩


lemma Fit.direct_le (h : g.Fit n n' d U N)
    {X k K : ℕ} {ε E C D : ℝ}
    (hx : 1 ≤ (X:ℝ)) (he : 0 ≤ ε) (hc : Budget K C) (hcost : C*N^K ≤ (X:ℝ)^ε)
    (hg : g.Estimate X K ε E) (hD : Budget k D) (hk : (k:ℝ) ≤ 2*U) :
    ‖g.visit (g.direct n n' d)‖ ≤ (band N).card * E +
      g.volume * ((modulus U:ℝ) * (5*D*(48/N)^k)) := by
  let Q := g.modulated n n' d U
  have hh := sum_major (band N) (b := max 0 E) (le_max_left _ _) (f := fun a => g.visit (Q a))
    Subset.rfl (fun a ha => (h.one_mode hx he hc hcost hg ha).trans (le_max_right _ _))
  have h0 : (0:ℝ) ≤ E := (norm_nonneg _).trans (h.one_mode hx he hc hcost hg
    (a := 0) (mem_Icc.mpr ⟨by simp,by simp⟩))
  rw [max_eq_right h0,visit_sum] at hh
  apply le_trans (norm_le_norm_add_norm_sub _ _) (add_le_add hh ?_)
  rw [visit_sub]
  apply Uniform.total
  · intro l hl l' hl' hll f hf hfc m hm i hi j hj hn r hr
    unfold direct Q
    simp_rw [h.shape.modulated_eq n n' d U _ hl hl' f m i j r,← mul_sum]
    rw [← mul_sub,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _)
      (h.shape.amplitude_bound l hl l' hl' hll f hf hfc m hm i hi j hj hn r hr)).trans
    rw [norm_sub_rev]
    exact Series.series (U := U) (k := k) (N := N) (D := D) (t := turn n n' d l l' m i j)
      (z := g.speed d * safeInv (g.modulusArg l l' r)) h.pos hk hD.basic (zero_lt_one.trans_le h.large) h.room
      (h.phase_le hl hl' hr) (h.turn_le hl hl' hm hi hj)
  have hd := hD.large
  have hn := h.large
  positivity

lemma Shape.speed_eq (h : g.Shape) {l l' r : ℕ} (hl : l ∈ g.L) (hl' : l' ∈ g.L)
    (hr : r ∈ slab g.P) (d : ℕ) :
    g.speed d * safeInv (g.modulusArg l l' r) = ((d:ℝ)*(r*(l*l')))⁻¹ := by
  have ht := (slab_mem h.p).mp hr
  have ha := h.ratio hl hl'
  have ho : 0 < g.modulusArg l l' r := by
    have h1 := h.lp hl
    have h2 := h.lp hl'
    have h3 := slab_pos hr
    have h4 := h.p
    have h5 := h.v
    unfold modulusArg
    positivity
  have hh := h.cancel hl hl' r
  have hx : 1/4 ≤ |g.modulusArg l l' r| := by
    linarith [ht.1,mul_le_of_le_one_left ho.le ha.2,le_abs_self (g.modulusArg l l' r)]
  rw [speed,safeInv_eq hx,← mul_inv]
  congr 1
  have hv := h.v
  have hp := h.p
  unfold modulusArg
  field_simp


def source (H : ℝ) (q : ℕ) (b : ℤ) := (b:ℝ)/(H*q)

def oscillation (H : ℝ) (q : ℕ) (b : ℤ) (d : ℕ) := bend (source H q b) (d/H)

def dualTerm (H : ℝ) (q : ℕ) (b v m : ℤ) : ℂ :=
  kl q m v / (q:ℂ) * ∑ d ∈ slab H, oscillation H q b d * wave (-(d:ℝ)*(m/q))

def dual (M : Finset ℤ) (H : ℝ) (q : ℕ) (b v : ℤ) : ℂ :=
  ∑ m ∈ M, dualTerm H q b v m

def weigh (g : Grid) (k : ℕ → ℕ → ℕ → ℤ → ℤ → ℕ → ℂ) :=
  ∑ l ∈ g.L, ∑ l' ∈ g.L with l.Coprime l', g.c l l' *
    ∑ f ∈ g.F with f.Coprime (l*l'), g.ω f *
      ∑ i ∈ g.I, chi (i/g.J) *
        ∑ j ∈ g.I with det l l' i j ≠ 0, chi (j/g.J) *
          ∑ r ∈ slab g.P, side (r/g.P) * k l l' f i j r

def dualSum (g : Grid) (n n' : ℤ) (H : ℝ) :=
  g.weigh fun l l' f i j r =>
    dual g.M H (r*(l*l')) (numer n n' l l' i j) (f*det l l' i j)

lemma oscillation_eq {H : ℝ} (hH : 0 < H) (hd : d ∈ slab H) (q : ℕ) (b : ℤ) :
    oscillation H q b d = side (d/H) * wave (b/((d:ℝ)*q)) := by
  have hm := ((slab_mem hH).mp hd).1
  have hp := slab_pos hd
  rw [oscillation,bend,source,safeInv_eq (by linarith [le_abs_self ((d:ℝ)/H)])]
  congr 2
  field_simp

lemma Shape.direct_eq (h : g.Shape) (n n' : ℤ) {H : ℝ} (hH : 0 < H) (hd : d ∈ slab H)
    {l l' : ℕ} (hl : l ∈ g.L) (hl' : l' ∈ g.L) (f : ℕ) (m i j : ℤ)
    {r : ℕ} (hr : r ∈ slab g.P) :
    side (d/H) * g.direct n n' d l l' f m i j r =
      g.c l l' * (g.ω f * (chi (i/g.J) * (chi (j/g.J) * (side (r/g.P) *
        (kl (r*(l*l')) m (f*det l l' i j) / (↑(r*(l*l'):ℕ):ℂ) *
          (oscillation H (r*(l*l')) (numer n n' l l' i j) d *
            wave (-(d:ℝ)*(m/(↑(r*(l*l'):ℕ):ℝ))))))))) := by
  have hp := slab_pos hd
  rw [direct,h.speed_eq hl hl' hr,oscillation_eq hH hd]
  have he :
      (turn n n' d l l' m i j:ℝ) * ((d:ℝ)*(r*(l*l')))⁻¹ =
      (numer n n' l l' i j:ℝ)/((d:ℝ)*(↑(r*(l*l'):ℕ):ℝ)) + -(d:ℝ)*(m/(↑(r*(l*l'):ℕ):ℝ)) := by
    rw [turn]
    push_cast
    field_simp
    ring
  rw [he,wave_add,amplitude,kernel]
  ring

lemma Shape.dual_eq (h : g.Shape) (n n' : ℤ) {H : ℝ} (hH : 0 < H) :
    g.dualSum n n' H = ∑ d ∈ slab H, side (d/H) * g.visit (g.direct n n' d) := by
  unfold dualSum weigh dual dualTerm visit
  simp only [mul_sum]
  simp_rw [sum_comm (s := g.M) (t := slab H),sum_comm (s := slab g.P) (t := slab H),
    sum_comm (s := g.I.filter _) (t := slab H),sum_comm (s := g.I) (t := slab H),
    sum_comm (s := g.F.filter _) (t := slab H),sum_comm (s := g.L.filter _) (t := slab H),
    sum_comm (s := g.L) (t := slab H)]
  apply sum_congr rfl;intro d hd
  apply sum_congr rfl;intro l hl
  apply sum_congr rfl;intro l' hl'
  apply sum_congr rfl;intro f _
  rw [sum_comm (s := g.M)]
  apply sum_congr rfl;intro i _
  rw [sum_comm (s := g.M)]
  apply sum_congr rfl;intro j _
  rw [sum_comm (s := g.M)]
  apply sum_congr rfl;intro r hr
  apply sum_congr rfl;intro m _
  exact (h.direct_eq n n' hH hd hl (mem_filter.mp hl').1 f m i j hr).symm

end Grid
end
end AdjacentPair.Long

end FileWalkSites
