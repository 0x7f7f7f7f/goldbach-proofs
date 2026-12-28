import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.LongInput
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitPeriod
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitOrthogonal

section FileWalkGap

namespace AdjacentPair.Long
open Finset
open scoped Classical
noncomputable section

variable {X q : ℕ} {S : Finset ℤ} {lo hi : ℤ}

def center (R L : Finset ℕ) (b c : ℕ → ℝ) (n : ℤ) : ℝ :=
  expense 1 R L b c n - mainValue R L b c

def supported (q : ℕ) (lo hi : ℤ) (A : ℤ → ℝ) (n : ℤ) : ℝ :=
  if lo ≤ n ∧ n ≤ hi ∧ (q:ℤ) ∣ n then A (n/q) else 0

lemma error_eq (hq : 0 < q) (R L : Finset ℕ) (b c : ℕ → ℝ) (lo hi : ℤ) :
    error q R L b c lo hi = supported q lo hi (center R L b c) := by
  ext n
  have hp : (q:ℤ) ≠ 0 := by positivity
  by_cases h : (q:ℤ) ∣ n
  · obtain ⟨m,rfl⟩ := h
    have hh : expense q R L b c (q*m) = expense 1 R L b c m := by
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro l _
      simp only [Nat.cast_mul,one_mul,mul_assoc,mul_dvd_mul_iff_left hp]
    simp only [error,supported,center,dvd_mul_right,ite_true,and_true,
      Int.mul_ediv_cancel_left _ hp,hh]
  have hh : expense q R L b c n = 0 := by
    apply sum_eq_zero
    intro r _
    apply sum_eq_zero
    intro l _
    exact ite_eq_right fun ht => h (dvd_trans (by push_cast; rw [mul_assoc];exact dvd_mul_right _ _) ht)
  simp [supported,error,h,hh]

def useLo (q : ℕ) (lo : ℤ) := -((-lo) / (q:ℤ))
def useHi (q : ℕ) (hi : ℤ) := hi / (q:ℤ)
def trimmed (q : ℕ) (lo hi : ℤ) := Icc (useLo q lo) (useHi q hi)

lemma trim_mem (hq : 0 < q) (lo hi n : ℤ) :
    n ∈ trimmed q lo hi ↔ lo ≤ q*n ∧ q*n ≤ hi := by
  have hh : (0:ℤ) < q := by positivity
  rw [trimmed,mem_Icc,useLo,useHi,neg_le,Int.le_ediv_iff_mul_le hh,Int.le_ediv_iff_mul_le hh]
  rw [neg_mul,neg_le_neg_iff,mul_comm n]

def pair (X : ℕ) (G : ℤ → ℝ) (d e : ℤ) :=
  ∑ x ∈ Icc (-(6*(X:ℤ))) (6*(X:ℤ)), G (x-d) * G (x-e)

def corr (I : Finset ℤ) (A : ℤ → ℝ) (f : ℕ) :=
  ∑ n ∈ I, A n * A (n-f)

def wedge (q : ℕ) (lo hi : ℤ) (f : ℕ) :=
  (trimmed q lo hi).filter fun n : ℤ => n - f ∈ trimmed q lo hi

lemma pair_symm (X : ℕ) (G : ℤ → ℝ) (d e : ℤ) : pair X G d e = pair X G e d := by
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma pair_zero (X : ℕ) (A : ℤ → ℝ) {d e : ℤ} (h : ¬(q:ℤ) ∣ e-d) :
    pair X (supported q lo hi A) d e = 0 := by
  apply sum_eq_zero
  intro x _
  unfold supported
  split
  · rename_i hx
    split
    · rename_i hy
      exact (h ((show x-d-(x-e) = e-d by ring) ▸ dvd_sub hx.2.2 hy.2.2)).elim
    · exact mul_zero _
  · exact zero_mul _

lemma pair_wedge (hq : 0 < q) (hl : 0 ≤ lo) (hr : hi ≤ 4*X) (A : ℤ → ℝ)
    {d e : ℤ} (hd : |d| ≤ X) (f : ℕ) (hf : e-d = (q:ℤ)*f) :
    pair X (supported q lo hi A) d e = corr (wedge q lo hi f) A f := by
  let T := Icc (-(6*(X:ℤ))) (6*(X:ℤ))
  let U := T.filter (fun x => (lo ≤ x-d ∧ x-d ≤ hi ∧ (q:ℤ) ∣ x-d) ∧
    (lo ≤ x-e ∧ x-e ≤ hi ∧ (q:ℤ) ∣ x-e))
  have he : pair X (supported q lo hi A) d e =
      ∑ x ∈ U, A ((x-d)/q) * A ((x-e)/q) := by
    unfold U
    rw [sum_filter]
    exact sum_congr rfl fun x _ => by unfold supported;split_ifs <;> simp_all
  rw [he,corr]
  symm
  have eh (n : ℤ) : (q:ℤ)*n+d-e = (q:ℤ)*(n-f) := by rw [mul_sub,← hf];ring
  apply sum_bij (fun (n : ℤ) _ => (q:ℤ)*n+d)
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    rw [trim_mem hq] at h1 h2
    have hd' := abs_le.mp hd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rw [add_sub_cancel_right,eh]
    exact ⟨⟨h1.1,h1.2,dvd_mul_right _ _⟩,⟨h2.1,h2.2,dvd_mul_right _ _⟩⟩
  · intro n _ m _ h
    exact mul_left_cancel₀ (by positivity : (q:ℤ) ≠ 0) (add_right_cancel h)
  · intro x hx
    obtain ⟨_,⟨h1,h2,n,hn⟩,h3,h4,_⟩ := mem_filter.mp hx
    have hh : q*n+d = x := by omega
    rw [← hh,eh] at h3 h4
    rw [hn] at h1 h2
    exact ⟨n,mem_filter.mpr ⟨(trim_mem hq _ _ _).mpr ⟨h1,h2⟩,
      (trim_mem hq _ _ _).mpr ⟨h3,h4⟩⟩,hh⟩
  · intro n _
    rw [add_sub_cancel_right,eh,Int.mul_ediv_cancel_left _ (by positivity : (q:ℤ) ≠ 0),
      Int.mul_ediv_cancel_left _ (by positivity : (q:ℤ) ≠ 0)]

def gaps (q : ℕ) (S : Finset ℤ) : Finset (ℤ × ℤ) :=
  (S ×ˢ S).filter fun p => p.1 < p.2 ∧ (q:ℤ) ∣ p.2-p.1

def gap (q : ℕ) (p : ℤ × ℤ) := ((p.2-p.1)/(q:ℤ)).toNat

def shifts (q : ℕ) (S : Finset ℤ) := (gaps q S).image (gap q)

def freq (q : ℕ) (S : Finset ℤ) (f : ℕ) :=
  (((gaps q S).filter (fun p => gap q p = f)).card:ℝ) / (S.card:ℝ)^2

lemma gap_eq (hq : 0 < q) {p : ℤ × ℤ} (hp : p ∈ gaps q S) :
    p.2-p.1 = (q:ℤ)*gap q p := by
  obtain ⟨_,hlt,hd⟩ := mem_filter.mp hp
  rw [gap,Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr hlt.le) (by positivity))]
  exact (Int.mul_ediv_cancel' hd).symm

lemma shift_bounds (hq : 0 < q) {D : ℝ} (hs : ∀ d ∈ S, (|d|:ℝ) ≤ D)
    {f : ℕ} (hf : f ∈ shifts q S) :
    0 < f ∧ (q:ℝ)*f ≤ 2*D := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hf
  obtain ⟨hm,hlt,_⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  have he := gap_eq hq hp
  constructor
  · by_contra! h
    have hz : gap q p = 0 := by omega
    rw [hz,Nat.cast_zero,mul_zero] at he
    omega
  · have hh : ((p.2-p.1:ℤ):ℝ) = (q:ℝ)*gap q p := by exact_mod_cast he
    rw [← hh,two_mul,Int.cast_sub]
    have h1 : |(p.1:ℝ)| ≤ D := hs p.1 hx
    have h2 : |(p.2:ℝ)| ≤ D := hs p.2 hy
    linarith only [(abs_le.mp h1).1,(abs_le.mp h2).2]

lemma freq_cap (hq : 0 < q) (S : Finset ℤ) (f : ℕ) :
    0 ≤ freq q S f ∧ freq q S f ≤ 1/S.card := by
  have hc : ((gaps q S).filter (fun p => gap q p = f)).card ≤ S.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    intro p hp t ht he
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    obtain ⟨h3,h4⟩ := mem_filter.mp ht
    have ha := gap_eq hq h1
    have hb := gap_eq hq h3
    rw [h2] at ha
    rw [h4] at hb
    exact Prod.ext he (by omega)
  refine ⟨by unfold freq;positivity,?_⟩
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _)).trans_eq ?_
  by_cases h : (S.card:ℝ) = 0
  · simp [h]
  rw [sq,← div_div,div_self h]

lemma freq_mass (q : ℕ) (S : Finset ℤ) : ∑ f ∈ shifts q S, freq q S f ≤ 1 := by
  simp only [freq,← sum_div]
  have hh : ∑ f ∈ shifts q S, (((gaps q S).filter (fun p => gap q p = f)).card:ℝ) =
      ((gaps q S).card:ℝ) := by
    simpa using (sum_fiberwise_of_maps_to (s := gaps q S) (t := shifts q S)
      (g := gap q) (fun _ h => mem_image_of_mem _ h) (fun _ => (1:ℝ)))
  rw [hh]
  have hc : (gaps q S).card ≤ S.card^2 := by
    simpa [sq] using card_le_card (show gaps q S ⊆ S ×ˢ S from filter_subset _ _)
  exact div_le_one_of_le₀ (by exact_mod_cast hc) (sq_nonneg _)

lemma gap_sum (hq : 0 < q) (hl : 0 ≤ lo) (hr : hi ≤ 4*X) (A : ℤ → ℝ)
    (hs : ∀ d ∈ S, |d| ≤ X) :
    (∑ p ∈ gaps q S, pair X (supported q lo hi A) p.1 p.2) / (S.card:ℝ)^2 =
      ∑ f ∈ shifts q S, freq q S f * corr (wedge q lo hi f) A f := by
  rw [← sum_fiberwise_of_maps_to (s := gaps q S) (t := shifts q S) (g := gap q)
    (fun _ h => mem_image_of_mem _ h),sum_div]
  apply sum_congr rfl
  intro f _
  rw [freq,div_mul_eq_mul_div]
  congr 1
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro p hp
  obtain ⟨h,rfl⟩ := mem_filter.mp hp
  exact pair_wedge hq hl hr A (hs _ (mem_product.mp (mem_filter.mp h).1).1)
    _ (gap_eq hq h)

lemma split_diag (S : Finset ℤ) (p : ℤ → ℤ → ℝ) (h : ∀ d e, p d e = p e d)
    (hz : ∀ d e, ¬(q:ℤ) ∣ e-d → p d e = 0) :
    ∑ d ∈ S, ∑ e ∈ S, p d e =
      ∑ d ∈ S, p d d + 2 * ∑ t ∈ gaps q S, p t.1 t.2 := by
  let G (d e : ℤ) := if d < e ∧ (q:ℤ) ∣ e-d then p d e else 0
  have he : ∀ d e, p d e = (if d=e then p d d else 0) + G d e + G e d := by
    intro d e
    rcases lt_trichotomy d e with hd|rfl|hd
    · by_cases hu : (q:ℤ) ∣ e-d
      · simp [G,hd,hd.not_gt,hd.ne,hu]
      · simp [G,hd,hd.not_gt,hd.ne,hu,hz _ _ hu]
    · simp [G]
    by_cases hu : (q:ℤ) ∣ d-e
    · simp [G,hd,hd.not_gt,hd.ne',hu,h d e]
    · simp [G,hd,hd.not_gt,hd.ne',hu,h d e,hz _ _ hu]
  have hg : ∑ t ∈ gaps q S, p t.1 t.2 = ∑ d ∈ S, ∑ e ∈ S, G d e := by
    rw [gaps,sum_filter,sum_product]
  have hsum : ∑ d ∈ S, ∑ e ∈ S, p d e =
      ∑ d ∈ S, ∑ e ∈ S, ((if d=e then p d d else 0) + G d e + G e d) :=
    sum_congr rfl fun d _ => sum_congr rfl fun e _ => he d e
  rw [hsum,hg,two_mul]
  simp only [sum_add_distrib,sum_ite_eq]
  rw [show (∑ d ∈ S, if d ∈ S then p d d else 0) = ∑ d ∈ S, p d d from
    sum_congr rfl fun d hd => ite_eq_left hd]
  rw [add_assoc]
  congr 2
  exact sum_comm

def squareError (X : ℕ) (S : Finset ℤ) (G : ℤ → ℝ) :=
  ∑ x ∈ Icc (-(6 * (X : ℤ))) (6 * (X : ℤ)),
    ((∑ d ∈ S, G (x-d)) / (S.card : ℝ))^2

theorem gap_identity (hq : 0 < q) (hl : 0 ≤ lo) (hr : hi ≤ 4*X) (A : ℤ → ℝ)
    (hs : ∀ d ∈ S, |d| ≤ X) :
    squareError X S (supported q lo hi A) =
      corr (wedge q lo hi 0) A 0 / S.card +
      2 * ∑ f ∈ shifts q S, freq q S f * corr (wedge q lo hi f) A f := by
  let G := supported q lo hi A
  have hsq : squareError X S G = (∑ d ∈ S, ∑ e ∈ S, pair X G d e) / (S.card:ℝ)^2 := by
    unfold squareError pair
    simp only [div_pow,sq (∑ _d ∈ S, _),← sum_div,sum_mul,mul_sum]
    rw [sum_comm (s := Icc _ _)]
    congr 1
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have hh (d : ℤ) (hd : d ∈ S) : pair X G d d = corr (wedge q lo hi 0) A 0 :=
    pair_wedge hq hl hr A (hs d hd) 0 (by simp)
  rw [hsq,split_diag S _ (pair_symm X G) (fun d e h => pair_zero X A h),
    sum_congr rfl hh,sum_const,nsmul_eq_mul,add_div,mul_div_assoc 2]
  rw [← gap_sum hq hl hr A hs]
  congr 1
  by_cases h : (S.card:ℝ) = 0
  · simp [h]
  field_simp

lemma corr_same {I : Finset ℤ} {A : ℤ → ℝ} {B : ℝ}
    (ha : ∀ x ∈ I, |A x| ≤ B) : corr I A 0 ≤ I.card * B^2 := by
  unfold corr
  have h (x : ℤ) (hx : x ∈ I) : A x * A (x-(0:ℕ)) ≤ B^2 := by
    rw [Nat.cast_zero,sub_zero,← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha x hx) _
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul])

lemma corr_fringe {A : ℤ → ℝ} {B : ℝ} (f : ℕ)
    (ha : ∀ x ∈ trimmed q lo hi, |A x| ≤ B ∧ |A (x-f)| ≤ B) :
    |corr (wedge q lo hi f) A f - corr (trimmed q lo hi) A f| ≤ f * B^2 := by
  let I := trimmed q lo hi
  let T := wedge q lo hi f
  have ht : T ⊆ I := filter_subset _ _
  have hh : I \ T ⊆ Ico (useLo q lo) (useLo q lo + f) := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hl,hr⟩ := mem_Icc.mp hx
    exact mem_Ico.mpr ⟨hl,lt_of_not_ge fun h =>
      hn (mem_filter.mpr ⟨hx,mem_Icc.mpr ⟨by omega,by omega⟩⟩)⟩
  have hc : (I \ T).card ≤ f := by
    apply (card_le_card hh).trans
    rw [Int.card_Ico];omega
  rw [abs_sub_comm,corr,corr,← sum_sdiff_eq_sub ht]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _x ∈ I \ T, B^2)
  · apply sum_le_sum
    intro x hx
    obtain ⟨h1,h2⟩ := ha x (mem_sdiff.mp hx).1
    rw [abs_mul,sq]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _)

theorem gap_bound (hq : 0 < q) (hl : 0 ≤ lo) (hr : hi ≤ 4*X)
    (hs : ∀ d ∈ S, |d| ≤ X) {B D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ f ∈ shifts q S, (f:ℝ) ≤ D) (A : ℤ → ℝ)
    (ha : ∀ x ∈ trimmed q lo hi, |A x| ≤ B)
    (hb : ∀ x ∈ trimmed q lo hi, ∀ f ∈ shifts q S, |A (x-f)| ≤ B) :
    squareError X S (supported q lo hi A) ≤
      (trimmed q lo hi).card * B^2 / S.card +
      2 * ((∑ f ∈ shifts q S, freq q S f * corr (trimmed q lo hi) A f) + D * B^2) := by
  rw [gap_identity hq hl hr A hs]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact (corr_same (I := wedge q lo hi 0) (A := A) (B := B)
      (fun x hx => ha x (mem_filter.mp hx).1)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← sub_le_iff_le_add',← sum_sub_distrib]
  have h0 (f : ℕ) (hf : f ∈ shifts q S) :
      freq q S f * corr (wedge q lo hi f) A f - freq q S f * corr (trimmed q lo hi) A f ≤
      freq q S f * (D * B^2) := by
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (freq_cap hq S f).1
    exact (le_abs_self _).trans ((corr_fringe f (fun x hx => ⟨ha x hx,hb x hx f hf⟩)).trans
      (mul_le_mul_of_nonneg_right (hd _ hf) (sq_nonneg _)))
  apply (sum_le_sum h0).trans
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by positivity) (freq_mass _ _)

end
end AdjacentPair.Long

end FileWalkGap

section FileWalkRows

namespace AdjacentPair.Long
open Finset
open scoped Classical
noncomputable section

def products (R L : Finset ℕ) := (R ×ˢ L).image fun t => t.1 * t.2
def coeff (R L : Finset ℕ) (b c : ℕ → ℝ) (d : ℕ) :=
  ∑ t ∈ R ×ˢ L with t.1*t.2 = d, b t.1 * c t.2

def entry (D : Finset ℕ) (a : ℕ → ℝ) (n : ℤ) :=
  ∑ d ∈ D, if (d:ℤ) ∣ n then a d else 0

def mean (D : Finset ℕ) (a : ℕ → ℝ) :=
  ∑ d ∈ D, a d / d

theorem regroup {K : Type*} [Field K] (R L : Finset ℕ) (b c : ℕ → ℝ)
    (f : ℕ → K) (ι : ℝ →+* K) :
    ∑ d ∈ products R L, ι (coeff R L b c d) * f d =
    ∑ r ∈ R, ∑ l ∈ L, ι (b r*c l) * f (r*l) := by
  let E := R ×ˢ L
  let p : ℕ × ℕ → ℕ := fun t => t.1*t.2
  rw [← sum_product' (f := fun r l => ι (b r*c l) * f (r*l))]
  rw [← sum_fiberwise_of_maps_to (s := E) (t := products R L) (g := p)
    (fun _ h => mem_image_of_mem _ h)]
  apply sum_congr rfl
  intro d _
  rw [coeff,map_sum,sum_mul]
  exact sum_congr rfl fun t h => by rw [show t.1*t.2 = d from (mem_filter.mp h).2]

theorem center_eq (R L : Finset ℕ) (b c : ℕ → ℝ) :
    center R L b c = entry (products R L) (coeff R L b c) -
      fun _ => mean (products R L) (coeff R L b c) := by
  ext n
  have h1 := regroup R L b c (fun d => if (d:ℤ) ∣ n then (1:ℝ) else 0) (RingHom.id ℝ)
  have h2 := regroup R L b c (fun d => (d:ℝ)⁻¹) (RingHom.id ℝ)
  simp only [RingHom.id_apply,mul_ite,mul_one,mul_zero] at h1
  simp only [RingHom.id_apply,← div_eq_mul_inv,Nat.cast_mul] at h2
  simp only [center,expense,one_mul,mainValue,Pi.sub_apply,entry,mean,h1,h2]

variable {X : ℕ} {R L D : Finset ℕ} {a b c : ℕ → ℝ} {H A B P V : ℝ}

theorem coeff_bound {d : ℕ} (hd : d ≠ 0)
    (hb : ∀ r ∈ R, |b r| ≤ 625) (hc : ∀ l ∈ L, |c l| ≤ 625) :
    |coeff R L b c d| ≤ (d.divisors.card:ℝ) * (625*625) := by
  let T := (R ×ˢ L).filter fun t => t.1*t.2 = d
  have hcard : T.card ≤ d.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro t ht
      exact Nat.mem_divisors.mpr ⟨⟨t.2,(mem_filter.mp ht).2.symm⟩,hd⟩
    intro t ht s hs he
    have h1 : t.1*t.2 = d := (mem_filter.mp ht).2
    have h2 : s.1*s.2 = d := (mem_filter.mp hs).2
    have h0 : s.1 ≠ 0 := fun h => hd (by rw [← h2,h,zero_mul])
    exact Prod.ext he (mul_left_cancel₀ h0 (by rw [← he,h1,he,← h2]))
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _t ∈ T, (625:ℝ)*625)
  · apply sum_le_sum
    intro t ht
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp ht).1
    rw [abs_mul]
    exact mul_le_mul (hb _ h1) (hc _ h2) (abs_nonneg _) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

structure Rows (D : Finset ℕ) (a : ℕ → ℝ) (H A B : ℝ) : Prop where
  pos : 0 < H
  nn : 0 ≤ A
  size : ∀ d ∈ D, H ≤ d ∧ (d:ℝ) ≤ 4*H
  bound : ∀ d ∈ D, |a d| ≤ A
  rough : ∀ d ∈ D, ∀ p : ℕ, p.Prime → p ∣ d → B < p

theorem make_rows {u v s : ℝ} (hx : 0 < X)
    (hr : box X u R) (hl : box X v L) (hr' : coarse X s R) (hl' : coarse X s L)
    (hb : ∀ r ∈ R, |b r| ≤ 625) (hc : ∀ l ∈ L, |c l| ≤ 625)
    (hA : 0 ≤ A) (ht : ∀ d ∈ products R L, (d.divisors.card:ℝ) * (625*625) ≤ A) :
    Rows (products R L) (coeff R L b c) ((X:ℝ)^u * (X:ℝ)^v) A ((X:ℝ)^s) := by
  have hs (d : ℕ) (hd : d ∈ products R L) :
      (X:ℝ)^u * (X:ℝ)^v ≤ d ∧ (d:ℝ) ≤ 4*((X:ℝ)^u * (X:ℝ)^v) := by
    obtain ⟨⟨r,l⟩,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨h1,h2⟩ := mem_product.mp hm
    obtain ⟨hr1,hr2⟩ := hr _ h1
    obtain ⟨hl1,hl2⟩ := hl _ h2
    simp only [Nat.cast_mul]
    exact ⟨mul_le_mul hr1 hl1 (by positivity) (by positivity),
      (mul_le_mul hr2 hl2 (by positivity) (by positivity)).trans_eq (by ring)⟩
  refine ⟨by positivity,hA,hs,?_,?_⟩
  · intro d hd
    have h0 : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) (hs d hd).1
    exact (coeff_bound (Nat.cast_ne_zero.mp h0.ne') hb hc).trans (ht _ hd)
  intro d hd p hp hv
  obtain ⟨⟨r,l⟩,hm,rfl⟩ := mem_image.mp hd
  obtain ⟨h1,h2⟩ := mem_product.mp hm
  exact (hp.dvd_mul.mp hv).elim (hr' _ h1 _ hp) (hl' _ h2 _ hp)

theorem mult_count {p : ℕ} (hp : 0 < p) (hH : 0 ≤ H) (hd : ∀ d ∈ D, 0 < d ∧ (d:ℝ) ≤ H) :
    (((D.filter fun d => p ∣ d).card:ℝ)) ≤ H / p := by
  let T := D.filter fun d => p ∣ d
  by_cases hn : T.Nonempty
  · have hc : T.card ≤ ⌊H/p⌋₊ := by
      apply le_trans (b := (Icc 1 ⌊H/p⌋₊).card)
      · apply card_le_card_of_injOn (fun d : ℕ => d/p)
        · intro d h
          obtain ⟨hm,hp'⟩ := mem_filter.mp h
          obtain ⟨h0,h1⟩ := hd d hm
          have hh := Nat.div_mul_cancel hp'
          have hh' : ((d/p:ℕ):ℝ)*p = d := by exact_mod_cast hh
          exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by intro he;change d/p = 0 at he;rw [he,zero_mul] at hh; omega),
            (Nat.le_floor_iff (div_nonneg ((Nat.cast_nonneg _).trans h1) (by positivity))).mpr
              ((le_div_iff₀ (by positivity)).mpr (hh'.le.trans h1))⟩
        intro i hi j hj he
        have h1 := Nat.div_mul_cancel (mem_filter.mp hi).2
        have h2 := Nat.div_mul_cancel (mem_filter.mp hj).2
        change i/p = j/p at he
        rw [he,h2] at h1
        exact h1.symm
      · simp
    obtain ⟨d,hd'⟩ := hn
    have hh := (Nat.cast_nonneg d).trans (hd d (mem_filter.mp hd').1).2
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  rw [show D.filter (fun d => p ∣ d) = ∅ from not_nonempty_iff_eq_empty.mp hn]
  simp only [card_empty,Nat.cast_zero]
  positivity

variable (h : Rows D a H A B)
include h

theorem Rows.dpos {d : ℕ} (hd : d ∈ D) : 0 < d :=
  Nat.cast_pos.mp (h.pos.trans_le (h.size d hd).1)

theorem Rows.count : (D.card:ℝ) ≤ 4*H := by
  simpa using mult_count (D := D) (p := 1) (by decide) (H := 4*H) (by have := h.pos;positivity)
    (fun d hd => ⟨h.dpos hd,(h.size d hd).2⟩)

theorem Rows.one_mean {d : ℕ} (hd : d ∈ D) : |a d / d| ≤ A/H := by
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  exact (div_le_div_of_nonneg_right (h.bound _ hd) (Nat.cast_nonneg d)).trans
    (div_le_div_of_nonneg_left h.nn h.pos (h.size d hd).1)

theorem Rows.mean_le : |mean D a| ≤ 4*A := by
  have hp := h.pos
  have hn := h.nn
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun d hd => h.one_mean hd)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h.count (by positivity)).trans_eq (by field_simp)

omit h in
theorem divisor_count (D : Finset ℕ) {n : ℤ} (hn : n ≠ 0) :
    ((D.filter (fun d : ℕ => (d:ℤ) ∣ n)).card:ℝ) ≤ n.natAbs.divisors.card :=
  Nat.cast_le.mpr (card_le_card fun d hd =>
    Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (mem_filter.mp hd).2,by simpa⟩)

theorem Rows.entry_le {n : ℤ} (hn : n ≠ 0) :
    |entry D a n| ≤ n.natAbs.divisors.card * A := by
  rw [entry,← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun d hd =>
    h.bound d (mem_filter.mp hd).1)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (divisor_count _ hn) h.nn

omit h in
theorem cover_cost {ι : Type*} {T : Finset ι} {C : ℝ} (hc : 0 ≤ C)
    {f : ℕ} (hf : 0 < f) (E : ℕ → Finset ι)
    (he : ∀ p : ℕ, B < p → p ∣ f → (E p).card ≤ C)
    (ht : ∀ x ∈ T, ∃ p : ℕ, B < p ∧ p ∣ f ∧ x ∈ E p) :
    (T.card:ℝ) ≤ f.divisors.card * C := by
  let S := f.divisors.filter fun p : ℕ => B < p
  have hs : T ⊆ S.biUnion E := by
    intro x hx
    obtain ⟨p,hp,hd,hm⟩ := ht x hx
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hf.ne'⟩,hp⟩,hm⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply le_trans (b := ∑ _p ∈ S, C)
  · apply sum_le_sum
    intro p hp
    exact he p (mem_filter.mp hp).2 (Nat.dvd_of_mem_divisors (mem_filter.mp hp).1)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hc

theorem Rows.exclude (hB : 0 < B) {f : ℕ} (hf : 0 < f) :
    (((D.filter fun d => ¬ f.Coprime d).card):ℝ) ≤ f.divisors.card * (4*H/B) := by
  have hh := h.pos
  apply cover_cost (by positivity) hf (fun p => D.filter fun d => p ∣ d)
  · intro p hp _
    have hp' := Nat.cast_pos.mp (hB.trans hp)
    exact (mult_count hp' (by positivity : 0 ≤ 4*H)
      (fun d hd => ⟨h.dpos hd,(h.size d hd).2⟩)).trans
        (div_le_div_of_nonneg_left (by positivity) hB hp.le)
  intro d hd
  obtain ⟨hm,hn⟩ := mem_filter.mp hd
  obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact ⟨p,h.rough _ hm _ hp h2,h1,mem_filter.mpr ⟨hm,h2⟩⟩

theorem Rows.main_exclude (hB : 0 < B) {f : ℕ} (hf : 0 < f) :
    |mean D a - ∑ d ∈ D with f.Coprime d, a d / d| ≤ f.divisors.card * (4*A/B) := by
  have hp := h.pos
  have hn := h.nn
  rw [mean,← sum_filter_add_sum_filter_not D (fun d => f.Coprime d),add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (fun d hd => h.one_mean (mem_filter.mp hd).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (h.exclude hB hf) (by positivity)).trans_eq (by field_simp)

omit h in
theorem progression (p : ℕ) (hp : 0 < p) (lo hi t : ℤ) :
    |(((Icc lo hi).filter fun n : ℤ => (p:ℤ) ∣ n-t).card:ℝ) -
      (Icc lo hi).card / (p:ℝ)| ≤ 1 := by
  by_cases hle : lo ≤ hi
  · let a := (lo-1-t)/(p:ℤ)
    let b := (hi-t)/(p:ℤ)
    have hp' : (0:ℤ) < p := by positivity
    have hab : a ≤ b := Int.ediv_le_ediv hp' (by omega)
    have he : ((Icc lo hi).filter fun n : ℤ => (p:ℤ) ∣ n-t).card = (Ioc a b).card := by
      symm
      apply card_bij (fun (k : ℤ) _ => (p:ℤ)*k+t)
      · intro k hk
        obtain ⟨h1,h2⟩ := mem_Ioc.mp hk
        have hl : lo-1-t < k*p := (Int.ediv_lt_iff_lt_mul hp').mp h1
        have hu : k*p ≤ hi-t := (Int.le_ediv_iff_mul_le hp').mp h2
        rw [mul_comm k] at hl hu
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by rw [add_sub_cancel_right];exact dvd_mul_right _ _⟩
      · exact fun _ _ _ _ he => mul_left_cancel₀ hp'.ne' (add_right_cancel he)
      intro n hn
      obtain ⟨hm,k,hk⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hm
      refine ⟨k,mem_Ioc.mpr ⟨(Int.ediv_lt_iff_lt_mul hp').mpr ?_,(Int.le_ediv_iff_mul_le hp').mpr ?_⟩,
        by omega⟩ <;> rw [mul_comm k] <;> omega
    have h1 : (p:ℤ)*a ≤ lo-1-t := by rw [mul_comm];exact (Int.le_ediv_iff_mul_le hp').mp le_rfl
    have h2 : (p:ℤ)*b ≤ hi-t := by rw [mul_comm];exact (Int.le_ediv_iff_mul_le hp').mp le_rfl
    have h3 : lo-1-t < (p:ℤ)*(a+1) := by
      rw [mul_comm]
      exact (Int.ediv_lt_iff_lt_mul hp').mp (lt_add_one _)
    have h4 : hi-t < (p:ℤ)*(b+1) := by
      rw [mul_comm]
      exact (Int.ediv_lt_iff_lt_mul hp').mp (lt_add_one _)
    have h5 : |(b-a)*(p:ℤ)-(hi+1-lo)| ≤ p := by
      rw [abs_le]
      constructor <;> linarith
    rw [he,Int.card_Ioc,Int.card_Icc,← mul_div_cancel_right₀ ((b-a).toNat:ℝ)
      (by positivity : (p:ℝ) ≠ 0),← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p),
      div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show |((b-a).toNat:ℤ)*p-((hi+1-lo).toNat:ℤ)| ≤ p by
      rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
      exact h5)
  simp [Icc_eq_empty_of_lt (lt_of_not_ge hle)]

theorem Rows.total (lo hi t : ℤ) :
    |(∑ n ∈ Icc lo hi, entry D a (n-t)) - (Icc lo hi).card * mean D a| ≤ 4*H*A := by
  unfold entry mean
  rw [sum_comm,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _d ∈ D, A)
  · apply sum_le_sum
    intro d hd
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hh := abs_mul (((((Icc lo hi).filter fun n : ℤ => (d:ℤ) ∣ n-t).card:ℝ)) -
      (Icc lo hi).card / (d:ℝ)) (a d)
    rw [sub_mul,div_mul_eq_mul_div,mul_div_assoc] at hh
    rw [hh]
    exact (mul_le_of_le_one_left (abs_nonneg _) (progression d (h.dpos hd) lo hi t)).trans
      (h.bound d hd)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h.count h.nn

theorem Rows.corr_cost (lo hi : ℤ) (f : ℕ) :
    |corr (Icc lo hi) (entry D a - fun _ => mean D a) f -
      ((∑ n ∈ Icc lo hi, entry D a n * entry D a (n-f)) -
        (Icc lo hi).card * mean D a ^ 2)| ≤ 32*H*A^2 := by
  let I := Icc lo hi
  let M := mean D a
  let F (t : ℤ) := (∑ n ∈ I, entry D a (n-t)) - I.card * M
  have he : corr I (entry D a - fun _ => M) f -
      ((∑ n ∈ I, entry D a n * entry D a (n-f)) - I.card * M ^ 2) = -(F 0 + F f)*M := by
    simp only [F,corr,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib,sum_const,
      nsmul_eq_mul,← sum_mul,← mul_sum,sub_zero]
    ring
  rw [he,abs_mul,abs_neg]
  have hh := h.pos
  have ha := h.nn
  exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add (h.total lo hi 0) (h.total lo hi f)))
    h.mean_le (abs_nonneg _) (by positivity)).trans_eq (by ring)

end
end AdjacentPair.Long

end FileWalkRows

section FileWalkClean

namespace AdjacentPair.Long
open Finset
open scoped Classical
noncomputable section

def step (n : ℤ) (d : ℕ) : ℝ := if (d:ℤ) ∣ n then 1 else 0

def cross (D : Finset ℕ) (a : ℕ → ℝ) (f : ℕ) (n : ℤ) :=
  ∑ d ∈ D, (a d * step n d) * entry (D.filter ((d*f).Coprime)) a (n-f)

def ideal (D : Finset ℕ) (a : ℕ → ℝ) (f : ℕ) :=
  ∑ d ∈ D, (a d / d) * mean (D.filter ((d*f).Coprime)) a

def residual (D : Finset ℕ) (a : ℕ → ℝ) (f : ℕ) (n : ℤ) :=
  cross D a f n - ideal D a f

def shared (B : ℝ) (f : ℕ) (n : ℤ) := ∃ p : ℕ, B < p ∧ p ∣ f ∧ (p:ℤ) ∣ n

variable {D : Finset ℕ} {a : ℕ → ℝ} {H A B U : ℝ} {f : ℕ} {n lo hi : ℤ}
  (h : Rows D a H A B)

lemma entry_sum (D : Finset ℕ) (a : ℕ → ℝ) (n : ℤ) :
    entry D a n = ∑ d ∈ D, a d * step n d := by
  simp [entry,step,mul_ite]

lemma residual_sum (D : Finset ℕ) (a : ℕ → ℝ) (f : ℕ) (n : ℤ) :
    residual D a f n = ∑ d ∈ D, a d *
      ∑ e ∈ D, a e * (if (d*f).Coprime e then
        step n d * step (n-f) e - 1/((d:ℝ)*e) else 0) := by
  unfold residual cross ideal
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rw [entry_sum,mean,sum_filter,sum_filter,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  split <;> ring

lemma shared_card (hB : 0 < B) (hf : 0 < f) (lo hi : ℤ) :
    (((Icc lo hi).filter (shared B f)).card:ℝ) ≤
      f.divisors.card * ((Icc lo hi).card/B + 1) := by
  apply cover_cost (by positivity) hf (fun p => (Icc lo hi).filter fun n : ℤ => (p:ℤ) ∣ n)
  · intro p hp _
    have hp' := Nat.cast_pos.mp (hB.trans hp)
    have hh := (abs_le.mp (progression p hp' lo hi 0)).2
    simp only [sub_zero] at hh
    exact (sub_le_iff_le_add'.mp hh).trans
      (add_le_add (div_le_div_of_nonneg_left (by positivity) hB hp.le) le_rfl)
  intro x hx
  obtain ⟨hm,p,hp,hd,hn⟩ := mem_filter.mp hx
  exact ⟨p,hp,hd,mem_filter.mpr ⟨hm,hn⟩⟩

include h

lemma Rows.sub {T : Finset ℕ} (ht : T ⊆ D) : Rows T a H A B :=
  ⟨h.pos,h.nn,fun d hd => h.size d (ht hd),fun d hd => h.bound d (ht hd),
    fun d hd => h.rough d (ht hd)⟩

lemma Rows.cross_agree (hn : ¬ shared B f n) :
    cross D a f n = entry D a n * entry D a (n-f) := by
  unfold cross
  rw [entry_sum D a n,sum_mul]
  apply sum_congr rfl
  intro d hd
  by_cases hi : (d:ℤ) ∣ n
  · apply congrArg
    unfold entry
    rw [sum_filter]
    apply sum_congr rfl
    intro e he
    by_cases hv : (e:ℤ) ∣ n-f
    · have hc : (d*f).Coprime e := by
        by_contra hc
        obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
        have hs := h.rough e he p hp h2
        have h3 : (p:ℤ) ∣ n-f := (Int.natCast_dvd_natCast.mpr h2).trans hv
        rcases hp.dvd_mul.mp h1 with hm|hm
        · have hh : (p:ℤ) ∣ n := (Int.natCast_dvd_natCast.mpr hm).trans hi
          have hh' := dvd_sub hh h3
          rw [sub_sub_cancel] at hh'
          exact hn ⟨p,hs,Int.natCast_dvd_natCast.mp hh',hh⟩
        · have hh := dvd_add h3 (Int.natCast_dvd_natCast.mpr hm)
          rw [sub_add_cancel] at hh
          exact hn ⟨p,hs,hm,hh⟩
      simp [hc,hv]
    simp [hv]
  simp [step,hi]

lemma Rows.cross_bound (hn : n ≠ 0) (hf : n-f ≠ 0)
    (hu : (n.natAbs.divisors.card:ℝ) ≤ U) (hu' : ((n-f).natAbs.divisors.card:ℝ) ≤ U) :
    |cross D a f n| ≤ (U*A)^2 := by
  have hu0 := (Nat.cast_nonneg _).trans hu
  have ha := h.nn
  have he : cross D a f n = ∑ d ∈ D.filter (fun d : ℕ => (d:ℤ) ∣ n),
      a d * entry (D.filter ((d*f).Coprime)) a (n-f) := by
    rw [cross,sum_filter]
    simp [step,mul_ite,ite_mul]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _d ∈ D.filter (fun d : ℕ => (d:ℤ) ∣ n), A * (U*A))
  · apply sum_le_sum
    intro d hd
    rw [abs_mul]
    exact mul_le_mul (h.bound _ (mem_filter.mp hd).1) (((h.sub
      (filter_subset _ _)).entry_le hf).trans (mul_le_mul_of_nonneg_right hu' ha))
        (abs_nonneg _) ha
  rw [sum_const,nsmul_eq_mul,← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((divisor_count _ hn).trans hu) ha) (by positivity)

lemma Rows.ideal_bound (f : ℕ) :
    |ideal D a f| ≤ (4*A)^2 := by
  have hp := h.pos
  have hn := h.nn
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _d ∈ D, A/H * (4*A))
  · apply sum_le_sum
    intro d hd
    rw [abs_mul]
    exact mul_le_mul (h.one_mean hd) ((h.sub (filter_subset _ _)).mean_le)
      (abs_nonneg _) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h.count (by positivity)).trans_eq (by field_simp)

lemma Rows.ideal_error (hB : 0 < B) (hf : 0 < f)
    (ht : ∀ d ∈ D, ((d*f).divisors.card:ℝ) ≤ U) (hu : 0 ≤ U) :
    |(mean D a)^2 - ideal D a f| ≤ 16 * A^2 * U / B := by
  have hp := h.pos
  have hn := h.nn
  rw [sq,ideal,show mean D a * mean D a = ∑ d ∈ D, a d / d * mean D a from
    sum_mul D (fun d => a d / d) _,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _d ∈ D, A/H * (U * (4*A/B)))
  · apply sum_le_sum
    intro d hd
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (h.one_mean hd)
      ((h.main_exclude hB (Nat.mul_pos (h.dpos hd) hf)).trans
        (mul_le_mul_of_nonneg_right (ht d hd) (by positivity))) (abs_nonneg _) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h.count (by positivity)).trans_eq (by field_simp;ring)

lemma Rows.cross_error (hB : 0 < B) (hf : 0 < f)
    (ht : (f.divisors.card:ℝ) ≤ U)
    (hv : ∀ n ∈ Icc lo hi, n ≠ 0 ∧ n-f ≠ 0 ∧ (n.natAbs.divisors.card:ℝ) ≤ U ∧
      ((n-f).natAbs.divisors.card:ℝ) ≤ U) :
    |(∑ n ∈ Icc lo hi, entry D a n * entry D a (n-f)) -
      ∑ n ∈ Icc lo hi, cross D a f n| ≤
      U * ((Icc lo hi).card/B + 1) * (2 * (U*A)^2) := by
  have hu := (Nat.cast_nonneg _).trans ht
  have ha := h.nn
  rw [← sum_sub_distrib,← sum_filter_of_ne (p := shared B f)]
  · apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ _n ∈ Icc lo hi with shared B f _n, 2 * (U*A)^2)
    · apply sum_le_sum
      intro n hn
      obtain ⟨h1,h2,h3,h4⟩ := hv n (mem_filter.mp hn).1
      rw [two_mul]
      apply (abs_sub _ _).trans
      apply add_le_add _ (h.cross_bound h1 h2 h3 h4)
      rw [abs_mul,sq]
      exact mul_le_mul ((h.entry_le h1).trans (mul_le_mul_of_nonneg_right h3 ha))
        ((h.entry_le h2).trans (mul_le_mul_of_nonneg_right h4 ha)) (abs_nonneg _) (by positivity)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((shared_card hB hf lo hi).trans
      (mul_le_mul_of_nonneg_right ht (by positivity))) (by positivity)
  · intro n _ hn
    exact by_contra fun h' => hn (sub_eq_zero.mpr (h.cross_agree h').symm)

lemma Rows.reduce (hB : 0 < B) (hf : 0 < f)
    (ht : (f.divisors.card:ℝ) ≤ U)
    (he : ∀ d ∈ D, ((d*f).divisors.card:ℝ) ≤ U)
    (hv : ∀ n ∈ Icc lo hi, n ≠ 0 ∧ n-f ≠ 0 ∧ (n.natAbs.divisors.card:ℝ) ≤ U ∧
      ((n-f).natAbs.divisors.card:ℝ) ≤ U) :
    |corr (Icc lo hi) (entry D a - fun _ => mean D a) f -
      ∑ n ∈ Icc lo hi, residual D a f n| ≤
      32 * H * A^2 + U * ((Icc lo hi).card/B + 1) * (2 * (U*A)^2) +
      (Icc lo hi).card * (16 * A^2 * U / B) := by
  let I := Icc lo hi
  let M := mean D a
  let t := ∑ n ∈ I, entry D a n * entry D a (n-f)
  let g := corr I (entry D a - fun _ => M) f
  have h1 := h.corr_cost lo hi f
  have h2 := h.cross_error hB hf ht hv
  have h3 := h.ideal_error hB hf he ((Nat.cast_nonneg _).trans ht)
  have hh : g - (∑ n ∈ I, residual D a f n) =
      (g - (t - I.card * M^2)) + (t - ∑ n ∈ I, cross D a f n) -
        I.card * (M^2 - ideal D a f) := by
    simp only [residual,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  rw [hh]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) ?_)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg I.card : (0:ℝ) ≤ I.card)]
  exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)

lemma Rows.residual_bound (hn : n ≠ 0) (hf : n-f ≠ 0)
    (hu : (n.natAbs.divisors.card:ℝ) ≤ U) (hu' : ((n-f).natAbs.divisors.card:ℝ) ≤ U) :
    |residual D a f n| ≤ (U*A)^2 + (4*A)^2 :=
  (abs_sub _ _).trans (add_le_add (h.cross_bound hn hf hu hu') (h.ideal_bound f))

omit h in
lemma weighted_abs {ι : Type*} {T : Finset ι} {w F : ι → ℝ} {R : ℝ}
    (hn : ∀ i ∈ T, 0 ≤ w i) (hm : ∑ i ∈ T, w i ≤ 1) (hr : 0 ≤ R)
    (hf : ∀ i ∈ T, |F i| ≤ R) : |∑ i ∈ T, w i * F i| ≤ R := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ i ∈ T, w i * R)
  · apply sum_le_sum
    intro i hi
    rw [abs_mul,abs_of_nonneg (hn i hi)]
    exact mul_le_mul_of_nonneg_left (hf i hi) (hn i hi)
  rw [← sum_mul]
  exact mul_le_of_le_one_left hr hm

end
end AdjacentPair.Long

end FileWalkClean

section FileWalkGeoInput

namespace AdjacentPair.Long
open Finset Filter Projective
open scoped Classical
noncomputable section

structure Smooth (X K : ℕ) (ε a b : ℝ) (w : ℝ → ℂ) : Prop where
  diff : ContDiff ℝ K w
  bound : ∀ k : ℕ, k ≤ K → ∀ t : ℝ,
    ‖iteratedDeriv k w t‖ ≤ (X:ℝ) ^ (ε * (k + 1 : ℝ))
  off : ∀ t : ℝ, t ∉ Set.Icc a b → w t = 0

def band (R : ℝ) : Finset ℤ := Icc (-(⌊R⌋₊:ℤ)) (⌊R⌋₊:ℤ)

def det (l l' : ℕ) (i j : ℤ) : ℤ := i*l' - j*l

/-- The completed modulus sum. The two single axes are included, while
the zero determinant and the zero frequency m have been removed. -/
def geometric (P V J : ℝ) (L F : Finset ℕ) (M : Finset ℤ)
    (c : ℕ → ℕ → ℂ) (ω : ℕ → ℂ) (a : ℤ → ℂ)
    (w₁ w₂ ψ : ℕ → ℕ → ℝ → ℂ) : ℂ :=
  ∑ l ∈ L, ∑ l' ∈ L with l.Coprime l', c l l' *
    ∑ f ∈ F with f.Coprime (l*l'), ω f *
      ∑ m ∈ M, a m *
        ∑ i ∈ band (2*J), w₁ l l' (i/J) *
          ∑ j ∈ band (2*J) with det l l' i j ≠ 0, w₂ l l' (j/J) *
            ∑ r ∈ Icc 1 ⌊64*P⌋₊,
              kl (r*(l*l')) m (f * det l l' i j) / ((r*(l*l'):ℕ):ℂ) *
                ψ l l' ((r:ℝ)*(l*l') / (P*V^2))

def Geometric : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1/9 ∧
  ∀ κ ξ : ℝ, κ₀ < κ → κ < 1/9 → 0 < ξ → ξ < 1/9 - κ →
    ∃ ε σ : ℝ, 0 < ε ∧ 0 < σ ∧ ∃ K : ℕ, ∀ᶠ X : ℕ in atTop,
      ∀ (u v J : ℝ) (L F : Finset ℕ) (M : Finset ℤ)
        (c : ℕ → ℕ → ℂ) (ω : ℕ → ℂ) (a : ℤ → ℂ)
        (w₁ w₂ ψ : ℕ → ℕ → ℝ → ℂ),
      domain δ u v →
      (X:ℝ)^(2*(u+v)-1) ≤ J → J ≤ (X:ℝ)^(2*(u+v)-1+ε) →
      box X v L → coarse X κ₀ L → coarse X (v - (2*(u+v)-1) + δ) L →
      (∀ l ∈ L, Squarefree l) →
      (∀ f ∈ F, 0 < f ∧ (f:ℝ) ≤ (X:ℝ)^(1-ξ/2)) →
      (∀ m ∈ M, m ≠ 0 ∧ (|m|:ℝ) ≤ (X:ℝ)^(v+ε)) →
      (∀ f ∈ F, ‖ω f‖ ≤ (X:ℝ)^(-κ)) → (∑ f ∈ F, ‖ω f‖) ≤ 1 →
      (∀ m ∈ M, ‖a m‖ ≤ 1) →
      (∀ l ∈ L, ∀ l' ∈ L, l.Coprime l' →
        ‖c l l'‖ ≤ 1 ∧
        Smooth X K ε (-2) 2 (w₁ l l') ∧ Smooth X K ε (-2) 2 (w₂ l l') ∧
        Smooth X K ε (1/4) 64 (ψ l l')) →
      ‖geometric ((X:ℝ)^u) ((X:ℝ)^v) J L F M c ω a w₁ w₂ ψ‖ ≤
        (X:ℝ)^(u+2*v-σ)

end
end AdjacentPair.Long

end FileWalkGeoInput

section FileWalkKlDivisor

namespace AdjacentPair.Projective
open Finset
open scoped Classical
noncomputable section

namespace Kl
variable {q d : ℕ}

lemma full_range (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    ∑ u : ZMod q, f u = ∑ k ∈ range q, f k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm)

lemma unit_range (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    ∑ u : (ZMod q)ˣ, f u = ∑ x ∈ range q with x.Coprime q, f x := by
  apply sum_bij (fun (u : (ZMod q)ˣ) _ => (u:ZMod q).val)
  · intro u _
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩
    rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    exact u.isUnit
  · intro u _ v _ h
    apply Units.ext
    simpa using congrArg (fun i : ℕ => (i:ZMod q)) h
  · intro x hx
    obtain ⟨hr,hc⟩ := mem_filter.mp hx
    exact ⟨((ZMod.isUnit_iff_coprime _ _).mpr hc).unit,mem_univ _,
      ZMod.val_natCast_of_lt (mem_range.mp hr)⟩
  · intro u _
    rw [ZMod.natCast_zmod_val]

lemma sum_divisor {d q : ℕ} (hd : d ∈ q.divisors) (f : ℕ → ℂ) :
    ∑ x ∈ range q with d ∣ x, f x = ∑ z ∈ range (q/d), f (d*z) := by
  have hp := Nat.pos_of_mem_divisors hd
  have he (x : ℕ) : x < q/d ↔ d*x < q := by
    have hh := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    exact (Nat.mul_lt_mul_left hp).symm.trans (by rw [hh])
  symm
  apply sum_bij (fun z _ => d*z)
  · intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr ((he _).mp (mem_range.mp hx)),dvd_mul_right _ _⟩
  · intro x _ y _ hh
    exact Nat.eq_of_mul_eq_mul_left hp hh
  · intro x hx
    obtain ⟨hm,y,rfl⟩ := mem_filter.mp hx
    exact ⟨y,mem_range.mpr ((he _).mpr (mem_range.mp hm)),rfl⟩
  · exact fun _ _ => rfl

lemma sum_layers (q : ℕ) [NeZero q] (f : ℕ → ℂ) :
    ∑ x ∈ range q, f x =
      ∑ d ∈ q.divisors, ∑ z ∈ range (q/d) with z.Coprime (q/d), f (d*z) := by
  have hm : ∀ x ∈ range q, x.gcd q ∈ q.divisors :=
    fun x _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,NeZero.ne _⟩
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro d hd
  have hp := Nat.pos_of_mem_divisors hd
  have he : (∑ x ∈ range q with x.gcd q = d, f x) =
      ∑ x ∈ range q with d ∣ x, if x.gcd q = d then f x else 0 := by
    rw [← sum_filter,filter_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    have h : x.gcd q = d → d ∣ x := fun h => h ▸ Nat.gcd_dvd_left x q
    simp only [mem_filter,and_iff_right_of_imp h]
  rw [he,sum_divisor hd,sum_filter]
  apply sum_congr rfl
  intro z _
  have hu : (d*z).gcd q = d ↔ z.Coprime (q/d) := by
    have h := Nat.gcd_mul_left d z (q/d)
    rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1] at h
    rw [h, Nat.Coprime]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hp (h.trans (mul_one d).symm), by intro h;rw [h,mul_one]⟩
  simp only [hu]

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

lemma coprime_sum (q x : ℕ) [NeZero q] :
    (if x.Coprime q then (1:ℂ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ x then (μ d : ℂ) else 0 := by
  rw [← sum_filter, show q.divisors.filter (· ∣ x) = (x.gcd q).divisors by
    ext d
    have hg := (Nat.gcd_pos_of_pos_right x (NeZero.pos q)).ne'
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hg,NeZero.ne q,and_comm]]
  have h := congrArg (fun f : ArithmeticFunction ℂ => f (x.gcd q))
    (coe_moebius_mul_coe_zeta (R := ℂ))
  simpa only [coe_mul_zeta_apply,intCoe_apply,ArithmeticFunction.one_apply,Nat.Coprime] using h.symm

lemma sum_unit_expansion (q : ℕ) [NeZero q] (f : ℕ → ℂ) :
    ∑ x ∈ range q with x.Coprime q, f x =
      ∑ d ∈ q.divisors, (μ d : ℂ) * ∑ x ∈ range (q/d), f (d*x) := by
  calc
    _ = ∑ x ∈ range q, (if x.Coprime q then (1:ℂ) else 0) * f x := by
      rw [sum_filter]
      simp [ite_mul]
    _ = ∑ d ∈ q.divisors, ∑ x ∈ range q, (if d ∣ x then (μ d : ℂ) else 0) * f x := by
      simp_rw [coprime_sum,sum_mul]
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [← sum_divisor hd,mul_sum,sum_filter]
      simp [ite_mul]

lemma char_sum (q : ℕ) [NeZero q] (a : ZMod q) :
    ∑ u : ZMod q, ZMod.stdAddChar (a*u) = if a = 0 then (q:ℂ) else 0 := by
  simp_rw [mul_comm a]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),ZMod.card]
  split <;> simp_all

open Conjectures.SieveParity.KloostermanGeneralWeilBound_aux

lemma char_layer (q d : ℕ) [NeZero q] [NeZero d] (a : ℤ) :
    ∑ x ∈ range q, ZMod.stdAddChar ((a : ZMod (q*d)) * ((d*x:ℕ):ZMod (q*d))) =
      if (q:ℤ) ∣ a then (q:ℂ) else 0 := by
  have hh := char_sum q (a : ZMod q)
  rw [full_range] at hh
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
  rw [← hh]
  apply sum_congr rfl
  intro x _
  rw [Nat.cast_mul,mul_left_comm,stdAddChar_mul_modulus_cast,map_mul,map_intCast,map_natCast]

lemma char_divisor (q : ℕ) [NeZero q] {d : ℕ} (hd : d ∈ q.divisors) (a : ℤ) :
    ∑ x ∈ range (q/d), ZMod.stdAddChar ((a : ZMod q) * ((d*x:ℕ):ZMod q)) =
      if ((q/d:ℕ):ℤ) ∣ a then ((q/d:ℕ):ℂ) else 0 := by
  have hh := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
  have hd' : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
  have hq : NeZero (q/d) := ⟨by intro h; rw [h,zero_mul] at hh; exact NeZero.ne q hh.symm⟩
  generalize he : q/d = k at *
  subst q
  exact char_layer _ _ _

lemma primitive_axis (q : ℕ) [NeZero q] (m : ℤ) (hm : q.Coprime m.natAbs) :
    kl q m 0 = μ q := by
  rw [kl_units]
  simp only [Int.cast_zero,zero_mul,add_zero]
  rw [unit_range q (fun x => ZMod.stdAddChar ((m : ZMod q) * x)),sum_unit_expansion]
  rw [sum_eq_single_of_mem q (Nat.mem_divisors_self _ (NeZero.ne _))]
  · rw [char_divisor _ (Nat.mem_divisors_self _ (NeZero.ne _)),Nat.div_self (NeZero.pos _)]
    simp
  intro d hd hne
  rw [char_divisor _ hd]
  split
  · rename_i h
    have h1 : q/d ∣ m.natAbs := Int.natCast_dvd.mp h
    have h2 : q/d ∣ q := Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1
    have h3 : q/d = 1 := Nat.eq_one_of_dvd_one (hm.gcd_eq_one ▸ Nat.dvd_gcd h2 h1)
    have hh := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
    rw [h3,one_mul] at hh
    exact (hne hh).elim
  · exact mul_zero _

lemma totient_ratio (q d : ℕ) [NeZero q] :
    (q*d).totient ≤ q.totient*d := by
  let T := (range q).filter (q.Coprime ·)
  have he : q.totient*d = (T ×ˢ range d).card := by rw [card_product,card_range];rfl
  rw [he,Nat.totient]
  apply card_le_card_of_injOn (fun x : ℕ => (x % q,x/q))
  · intro x hx
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    have hh : q.Coprime x := Nat.Coprime.of_dvd_left (dvd_mul_right _ _) hx2
    have hq := NeZero.pos q
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),?_⟩,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (by
        rw [mul_comm]; exact mem_range.mp hx1))⟩
    exact Nat.Coprime.symm (by rw [Nat.Coprime,← Nat.gcd_rec];exact hh.gcd_eq_one)
  intro x _ y _ h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  exact (Nat.mod_add_div x q).symm.trans (by rw [h1,h2,Nat.mod_add_div])

lemma reduced_axis (q d : ℕ) [NeZero q] [NeZero d] (a : ℤ)
    (ha : q.Coprime a.natAbs) : ‖kl (q*d) (d*a) 0‖ ≤ (d:ℝ) := by
  have h : kl (q*d) (d*a) 0 =
      ((q*d).totient : ℂ) / (q.totient:ℂ) * kl q a 0 := by
    rw [kl_eq_complete,kl_eq_complete]
    simpa using completeKloosterman_common_factor q d a 0
  have h1 : ‖(μ q:ℂ)‖ ≤ 1 := by
    rcases moebius_eq_or q with h|h|h <;> rw [h] <;> norm_num
  rw [h,primitive_axis q a ha,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  apply le_trans (mul_le_of_le_one_right (by positivity) h1)
  have hq := Nat.totient_pos.mpr (NeZero.pos q)
  rw [div_le_iff₀ (by positivity),mul_comm (d:ℝ)]
  exact_mod_cast totient_ratio q d

end Kl

theorem kl_ramanujan (q : ℕ) (m : ℤ) :
    ‖kl q m 0‖ ≤ (q.gcd m.natAbs : ℝ) := by
  by_cases h : q = 0
  · simp [kl,h]
  have hg := Nat.gcd_pos_of_pos_left m.natAbs (Nat.pos_of_ne_zero h)
  let d := q.gcd m.natAbs
  obtain ⟨a,ha⟩ : (d:ℤ) ∣ m := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hp : 0 < d := hg
  have hq : q/d * d = q := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hz : NeZero (q/d) := ⟨by intro h0;rw [h0,zero_mul] at hq; exact h hq.symm⟩
  have hd : NeZero d := ⟨hp.ne'⟩
  have hc : (q/d).Coprime a.natAbs := by
    have hh : m.natAbs / d = a.natAbs := by
      rw [ha,Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_div_cancel_left _ hp]
    rw [← hh]
    exact Nat.coprime_div_gcd_div_gcd hg
  have hu := Kl.reduced_axis (q/d) d a hc
  rw [hq,← ha] at hu
  exact hu

theorem kl_ramanujan_left (q : ℕ) (m : ℤ) :
    ‖kl q 0 m‖ ≤ (q.gcd m.natAbs : ℝ) := by
  by_cases h : q = 0
  · simp [kl,h]
  have : NeZero q := ⟨h⟩
  have he : kl q 0 m = kl q m 0 := by
    rw [kl_eq_complete,kl_eq_complete]
    exact Conjectures.SieveParity.KloostermanGeneralWeilBound_aux.completeKloosterman_symm _ _ _
  rw [he]
  exact kl_ramanujan q m

end
end AdjacentPair.Projective

end FileWalkKlDivisor

section FileWalkBlur

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

/-- A total support interval and a weight bounded by one on it. -/
structure Pane where
  lo : ℤ
  hi : ℤ
  w : ℤ → ℝ
  nn : ∀ n, 0 ≤ w n
  cap : ∀ n, w n ≤ 1
  off : ∀ n, n ∉ Icc lo hi → w n = 0

namespace Pane

def span (P : Pane) := Icc P.lo P.hi

def boxcar (a b : ℤ) : Pane where
  lo := a
  hi := b
  w n := if n ∈ Icc a b then 1 else 0
  nn := by intro; split <;> norm_num
  cap := by intro; split <;> norm_num
  off := fun _ h => ite_eq_right h

def smear (P : Pane) {L : ℕ} (hL : 0 < L) : Pane where
  lo := P.lo
  hi := P.hi + L
  w n := (∑ i ∈ range L, P.w (n-i)) / L
  nn := fun _ => div_nonneg (sum_nonneg fun _ _ => P.nn _) (by positivity)
  cap n := by
    rw [div_le_one (by positivity)]
    exact (sum_le_sum (s := range L) (fun (i : ℕ) _ => P.cap (n-i))).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_one,card_range])
  off n h := by
    rw [sum_eq_zero (s := range L) (fun (i : ℕ) hi => P.off (n-i) (by
      simp only [mem_Icc] at h ⊢
      have := mem_range.mp hi
      omega)),zero_div]

def blur (a b : ℤ) {L : ℕ} (hL : 0 < L) : ℕ → Pane
  | 0 => boxcar a b
  | k+1 => (blur a b hL k).smear hL

variable {a b : ℤ} {L : ℕ} (hL : 0 < L)

@[simp] lemma blur_lo (a b : ℤ) (k : ℕ) : (blur a b hL k).lo = a := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

@[simp] lemma blur_hi (a b : ℤ) (k : ℕ) : (blur a b hL k).hi = b + (k:ℤ)*L := by
  induction k with
  | zero => simp [blur,boxcar]
  | succ k ih => simp [blur,smear,ih];ring

lemma blur_one (k : ℕ) (n : ℤ) (h1 : a + (k:ℤ)*L ≤ n) (h2 : n ≤ b) :
    (blur a b hL k).w n = 1 := by
  induction k generalizing n with
  | zero => exact ite_eq_left (mem_Icc.mpr ⟨by simpa using h1,h2⟩)
  | succ k ih =>
    rw [blur,smear,div_eq_iff (by positivity : (L:ℝ) ≠ 0)]
    have hh (i : ℕ) (hi : i ∈ range L) : (blur a b hL k).w (n-i) = 1 := by
      have hi' := mem_range.mp hi
      push_cast at h1
      rw [add_mul,one_mul] at h1
      exact ih _ (by omega) (by omega)
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,card_range,mul_one,one_mul]

lemma smear_apply (P : Pane) (g : ℤ → ℂ) :
    ∑ n ∈ (P.smear hL).span, ((P.smear hL).w n : ℂ) * g n =
      (∑ i ∈ range L, ∑ n ∈ P.span, (P.w n : ℂ) * g (n+i)) / L := by
  have hh (n : ℤ) : ((P.smear hL).w n:ℂ) * g n =
      (∑ i ∈ range L, (P.w (n-i):ℂ)*g n)/L := by
    simp only [smear,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,
      div_mul_eq_mul_div,sum_mul]
  simp_rw [hh]
  rw [← sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  let T := P.span.image (fun n : ℤ => n+i)
  have ht : T ⊆ (P.smear hL).span := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    have hh' := mem_Icc.mp hm
    exact mem_Icc.mpr ⟨by change P.lo ≤ _; omega,by change _ ≤ P.hi + L;omega⟩
  rw [← sum_subset ht]
  · rw [show T = _ from rfl,sum_image (fun _ _ _ _ h => add_right_cancel h)]
    simp
  · intro n _ hn
    have h : n-i ∉ P.span := fun h => hn (mem_image.mpr ⟨n-i,h,sub_add_cancel _ _⟩)
    simp [P.off _ h]

def emit (P : Pane) (t : ℝ) :=
  ∑ n ∈ P.span, (P.w n : ℂ) * wave ((n:ℝ) * t)

lemma smear_emit (P : Pane) (t : ℝ) :
    (P.smear hL).emit t = P.emit t * ((∑ i ∈ range L, wave (i*t)) / L) := by
  rw [emit,smear_apply,← mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [emit,sum_mul]
  exact sum_congr rfl fun n _ => by rw [Int.cast_add,Int.cast_natCast,add_mul,wave_add,mul_assoc]

lemma emit_size (P : Pane) (t : ℝ) : ‖P.emit t‖ ≤ P.span.card := by
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _n ∈ P.span, (1:ℝ))
  · exact sum_le_sum fun n _ => by
      rw [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (P.nn n)]
      exact P.cap n
  simp

open Conjectures.SieveParity.KloostermanGeneralWeilBound_aux

lemma wave_lower {q : ℕ} [NeZero q] {j : ℤ} (hj : 2*|j| ≤ (q:ℤ)) :
    4 * |(j:ℝ)| ≤ (q:ℝ) * ‖wave (j/(q:ℝ)) - 1‖ := by
  have hh : 4 * (j.natAbs:ℝ) ≤ (q:ℝ) * ‖wave (j.natAbs/(q:ℝ)) - 1‖ := by
    have h1 : j.natAbs + j.natAbs ≤ q := by
      rw [← Int.ofNat_le,Nat.cast_add,Int.natCast_natAbs];omega
    have h2 : (j.natAbs:ℝ) ≤ (q:ℝ)-j.natAbs := le_sub_iff_add_le.mpr (by exact_mod_cast h1)
    have ht := stdAddChar_sub_one_lower (q := q) j.natAbs (by omega)
    rw [min_eq_left h2] at ht
    have hd := wave_residue q (j.natAbs:ℤ)
    rw [Int.cast_natCast,Int.cast_natCast] at hd
    rw [hd]
    exact ht
  rcases le_total 0 j with h|h
  · rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,abs_of_nonneg h] at hh
    simpa [abs_of_nonneg (show (0:ℝ) ≤ j by exact_mod_cast h)] using hh
  rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,abs_of_nonpos h,Int.cast_neg,
    neg_div,← wave_star,← star_one (R := ℂ),← star_sub,norm_star] at hh
  simpa [abs_of_nonpos (show (j:ℝ) ≤ 0 by exact_mod_cast h)] using hh

include hL in
lemma avg_decay {q : ℕ} [NeZero q] {j : ℤ} (hj : 2*|j| ≤ (q:ℤ)) (hn : j ≠ 0) :
    ‖(∑ i ∈ range L, wave (i*(j/(q:ℝ)))) / (L:ℂ)‖ ≤
      (q:ℝ) / (L * |(j:ℝ)|) := by
  have h (i : ℕ) : wave ((i:ℝ)*(j/(q:ℝ))) = wave (j/(q:ℝ))^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ,add_mul,one_mul,wave_add,ih,pow_succ]
  simp_rw [h]
  let z := wave (j/(q:ℝ))
  have hz : ‖z‖ = 1 := wave_norm _
  have h1 : ‖∑ i ∈ range L, z^i‖*‖z-1‖ ≤ 2 := by
    rw [← norm_mul,geom_sum_mul]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_pow,hz,one_pow,norm_one];norm_num)
  rw [norm_div,Complex.norm_natCast]
  have h2 := mul_le_mul_of_nonneg_left (wave_lower hj) (norm_nonneg (∑ i ∈ range L, z^i))
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ q by positivity)
  have hp : 0 < |(j:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  change ‖∑ i ∈ range L, z^i‖ / (L:ℝ) ≤ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (4:ℝ))
  change ‖∑ i ∈ range L, z^i‖ * (4 * |(j:ℝ)|) ≤ (‖∑ i ∈ range L, z^i‖ * ((q:ℝ)*‖z-1‖)) at h2
  nlinarith only [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg L),
    mul_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q) (Nat.cast_nonneg L)]

lemma blur_decay (k : ℕ) {q : ℕ} [NeZero q] {j : ℤ}
    (hj : 2*|j| ≤ (q:ℤ)) (hn : j ≠ 0) :
    ‖(blur a b hL k).emit (j/(q:ℝ))‖ ≤
      (Icc a b).card * ((q:ℝ)/(L * |(j:ℝ)|))^k := by
  induction k with
  | zero => rw [pow_zero,mul_one];exact emit_size _ _
  | succ k ih =>
    rw [blur,smear_emit,norm_mul,pow_succ,← mul_assoc]
    exact mul_le_mul ih (avg_decay hL hj hn) (norm_nonneg _) (by positivity)

lemma blur_span (a b : ℤ) (k : ℕ) :
    (blur a b hL k).span = Icc a (b+(k:ℤ)*L) := by simp [span]

lemma blur_change (k : ℕ) (g : ℤ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hg : ∀ n ∈ (blur a b hL k).span, |g n| ≤ B) :
    |(∑ n ∈ Icc a b, g n) -
        ∑ n ∈ (blur a b hL k).span, (blur a b hL k).w n * g n| ≤
      2 * k * L * B := by
  let P := blur a b hL k
  let E := Ico a (a+(k:ℤ)*L) ∪ Ioc b (b+(k:ℤ)*L)
  let f (n : ℤ) := (if n ∈ Icc a b then (1:ℝ) else 0) - P.w n
  have ht : Icc a b ⊆ P.span := by
    rw [show P.span = _ from blur_span hL a b k]
    exact Icc_subset_Icc le_rfl (le_add_of_nonneg_right (by positivity))
  have he : (∑ n ∈ Icc a b, g n) - ∑ n ∈ P.span, P.w n * g n =
      ∑ n ∈ P.span with n ∈ E, f n * g n := by
    have hs : (∑ n ∈ Icc a b, g n) = ∑ n ∈ P.span,
        (if n ∈ Icc a b then (1:ℝ) else 0) * g n := by
      simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht]
    rw [hs,← sum_sub_distrib,sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases h : n ∈ E
    · unfold f
      rw [ite_eq_left h,sub_mul]
    have hi : a + (k:ℤ)*L ≤ n ∧ n ≤ b := by
      rw [show P.span = _ from blur_span hL a b k,mem_Icc] at hn
      simp only [E, mem_union,mem_Ico,mem_Ioc] at h
      omega
    have hm : n ∈ Icc a b := mem_Icc.mpr
      ⟨(le_add_of_nonneg_right (by positivity)).trans hi.1,hi.2⟩
    rw [ite_eq_right h,ite_eq_left hm,show P.w n = 1 from blur_one hL _ _ hi.1 hi.2,sub_self]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _n ∈ P.span with _n ∈ E, B)
  · apply sum_le_sum
    intro n hn
    have hf : |f n| ≤ 1 := by
      unfold f
      have h1 := P.nn n
      have h2 := P.cap n
      split <;> rw [abs_le] <;> constructor <;> linarith
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans (hg _ (mem_filter.mp hn).1)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hb
  have hc := (card_le_card (show P.span.filter (· ∈ E) ⊆ E from fun _ h =>
    (mem_filter.mp h).2)).trans (card_union_le _ _)
  rw [Int.card_Ico,Int.card_Ioc] at hc
  exact_mod_cast (show (P.span.filter (· ∈ E)).card ≤ 2 * k * L by
    have hz : 0 ≤ (k:ℤ)*L := by positivity
    rw [show 2*k*L = k*L + k*L by ring]
    omega)

end Pane
end
end AdjacentPair.Long

end FileWalkBlur

section FileWalkTruncate

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

lemma mem_band {d : ℤ} {R : ℝ} (hR : 0 ≤ R) :
    d ∈ band R ↔ |(d:ℝ)| ≤ R := by
  rw [band,mem_Icc,← abs_le,← Int.natCast_natAbs,Int.ofNat_le,Nat.le_floor_iff hR]
  simp

lemma card_band {R : ℝ} (hR : 0 ≤ R) :
    ((band R).card : ℝ) ≤ 2 * R + 1 := by
  rw [band,Int.card_Icc,show (((⌊R⌋₊:ℤ)+1 - -(⌊R⌋₊:ℤ)).toNat) = 2 * ⌊R⌋₊ + 1 by omega]
  push_cast
  linarith [Nat.floor_le hR]


lemma wave_t_bound (t : ℝ) (ht : |t| ≤ 1/2) : |t| ≤ ‖wave t - 1‖ := by
  have hs : 2*|t| ≤ Real.sin (Real.pi*|t|) := by
    convert Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg t))
      (show Real.pi*|t| ≤ Real.pi/2 by nlinarith [Real.pi_pos]) using 1
    field_simp
  have he : wave |t| = Complex.exp (Complex.I * ((2 * Real.pi * |t| : ℝ) : ℂ)) := by
    rw [wave];push_cast;ring_nf
  have hw : ‖wave |t| - 1‖ = ‖wave t - 1‖ := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, ← wave_star,← star_one (R := ℂ),← star_sub,norm_star,star_one]
  rw [← hw,he,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*Real.pi*|t|/2 = Real.pi*|t| by ring,Real.norm_eq_abs]
  linarith [abs_nonneg t,le_abs_self (2 * Real.sin (Real.pi*|t|))]

namespace Trunc
def eval (R H t : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∑ d ∈ band (R*H), f (d/H) * wave (-(d:ℝ)*t)

lemma shift {R H : ℝ} {f : ℝ → ℂ} (hH : 0 < H) (hR : 0 ≤ R)
    (ho : ∀ x, x ∉ Set.Icc (-R) R → f x = 0) (t : ℝ) :
    eval (R+1/H) H t (fun x => f (x+1/H) - f x) =
      (wave t - 1) * eval R H t f := by
  let S := band (R*H)
  let W := band ((R+1/H)*H)
  have hh : (R+1/H)*H = R*H + 1 := by field_simp
  have hs (d : ℤ) : d ∈ S ↔ |(d:ℝ)| ≤ R*H := mem_band (by positivity)
  have hw (d : ℤ) : d ∈ W ↔ |(d:ℝ)| ≤ R*H+1 := by rw [← hh];exact mem_band (by positivity)
  have h0 (d : ℤ) (hd : d ∉ S) : f (d/H) = 0 := by
    apply ho
    rw [Set.mem_Icc,← abs_le,abs_div,abs_of_pos hH,div_le_iff₀ hH,← hs]
    exact hd
  have ha : S ⊆ W := fun d hd => (hw d).mpr ((hs d).mp hd |>.trans (by linarith))
  have hb : S.image (· - 1) ⊆ W := by
    intro d hd
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hd
    rw [hw,Int.cast_sub,Int.cast_one]
    exact (abs_sub _ _).trans (by rw [abs_one];gcongr;exact (hs n).mp hn)
  unfold eval
  simp_rw [sub_mul]
  rw [sum_sub_distrib,one_mul,← sum_subset hb,← sum_subset ha]
  · rw [sum_image (fun _ _ _ _ h => sub_left_inj.mp h),mul_sum]
    congr 1
    apply sum_congr rfl
    intro d _
    rw [Int.cast_sub,Int.cast_one,show ((d:ℝ)-1)/H + 1/H = d/H by ring,
      show -((d:ℝ)-1)*t = t + (-d)*t by ring,wave_add]
    ring
  · intro d _ hd
    rw [h0 _ hd,zero_mul]
  · intro d _ hd
    have h : d+1 ∉ S := fun h => hd (mem_image.mpr ⟨d+1,h,add_sub_cancel_right _ _⟩)
    rw [← add_div,← Int.cast_one,← Int.cast_add,h0 _ h,zero_mul]


lemma decay {k : ℕ} {H R D t : ℝ} {f : ℝ → ℂ}
    (hH : 0 < H) (hR : 0 ≤ R)
    (hf : ContDiff ℝ k f) (hb : ∀ x, ‖iteratedDeriv k f x‖ ≤ D)
    (ho : ∀ x, x ∉ Set.Icc (-R) R → f x = 0)
    (ht : 0 < |t|) (ht' : |t| ≤ 1/2) :
    ‖eval R H t f‖ ≤ (2 * (R * H + k) + 1) * D * (1/(H*|t|))^k := by
  induction k generalizing R D f with
  | zero =>
    rw [pow_zero,mul_one,Nat.cast_zero,add_zero]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,wave_norm,mul_one]
    have h : 0 ≤ D := (norm_nonneg _).trans (hb 0)
    apply le_trans (b := ∑ _d ∈ band (R*H), D)
    · apply sum_le_sum
      intro d _
      simpa using hb (d/H)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_band (by positivity)) h
  | succ k ih =>
    have hlo : (k : WithTop ℕ∞) < ↑(k+1:ℕ) := by exact_mod_cast Nat.lt_succ_self k
    have hd : ContDiff ℝ k f := hf.of_le hlo.le
    have hd' : ContDiff ℝ k (fun x => f (x+1/H)) := by fun_prop
    let g : ℝ → ℂ := fun x => f (x+1/H) - f x
    have hg : ContDiff ℝ k g := hd'.sub hd
    have hbg (x : ℝ) : ‖iteratedDeriv k g x‖ ≤ D/H := by
      rw [show g = (fun x => f (x+1/H)) - f from rfl,
        iteratedDeriv_sub hd'.contDiffAt hd.contDiffAt,iteratedDeriv_comp_add_const]
      have hh := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun x _ => hf.differentiable_iteratedDeriv k hlo x)
        (fun x _ => (show ‖deriv (iteratedDeriv k f) x‖ ≤ D from by
          rw [← iteratedDeriv_succ];exact hb x))
        (convex_univ (𝕜 := ℝ)) (Set.mem_univ x) (Set.mem_univ (x+1/H))
      rw [add_sub_cancel_left,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/H),
        ← mul_div_assoc,mul_one] at hh
      exact hh
    have hog (x : ℝ) (hx : x ∉ Set.Icc (-(R+1/H)) (R+1/H)) : g x = 0 := by
      have hp : 0 ≤ 1/H := by positivity
      rw [Set.mem_Icc,not_and_or] at hx
      unfold g
      rw [ho,ho,sub_zero]
      all_goals rw [Set.mem_Icc];rcases hx with hx | hx <;> push Not at hx <;> intro h <;> linarith
    have h := ih (by positivity) hg hbg hog
    rw [show g = _ from rfl,shift hH hR ho,norm_mul] at h
    apply le_of_mul_le_mul_left _ ht
    refine ((mul_le_mul_of_nonneg_right (wave_t_bound _ ht') (norm_nonneg _)).trans h).trans_eq ?_
    rw [Nat.cast_succ,pow_succ]
    field_simp
    ring

end Trunc

/-- Finite summation by parts for a smooth cutoff and an arbitrary real frequency. -/
lemma truncate {k : ℕ} {H R D t : ℝ} {f : ℝ → ℂ}
    (hH : 0 < H) (hR : 1 ≤ R) (hw : 1 ≤ R * H) (hk : (k:ℝ) ≤ R * H)
    (hf : ContDiff ℝ k f) (hb : ∀ x, ‖iteratedDeriv k f x‖ ≤ D)
    (ho : ∀ x, x ∉ Set.Icc (-R) R → f x = 0)
    (ht : 0 < |t|) (ht' : |t| ≤ 1/2) :
    ‖∑ d ∈ band (R*H), f (d/H) * wave (-(d:ℝ)*t)‖ ≤
      20*R*H*D*(1/(H*|t|))^k := by
  apply (Trunc.decay hH (by linarith : 0 ≤ R) hf hb ho ht ht').trans
  have h : 0 ≤ D := (norm_nonneg _).trans (hb 0)
  gcongr
  linarith

end
end AdjacentPair.Long

end FileWalkTruncate
