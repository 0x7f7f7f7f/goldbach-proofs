import Conjectures.TriangleLogSaving.Hc02.Shared
import Conjectures.TriangleLogSaving.Hc02.Spectrum

open Finset Filter TwoSieve
open scoped Classical
noncomputable section
namespace CellMod

def Smooth (n : ℕ) (s : Finset ℕ) (U : ℝ) : Prop :=
  ∀ {g H : ℕ}, 0 < g → g ≤ n → 0 < H → H ≤ n^12 →
    ∀ lo hi : ℕ, hi ≤ n → (∀ A ∈ Icc lo hi, 1 < g*A) →
      |∑ A ∈ (Icc lo hi).filter (fun A => A.Coprime H),
        coeff n (g*A) * rho (pr s*A) / (A:ℝ)| ≤ (g:ℝ)/U^590

def Points (n m : ℕ) (s : Finset ℕ) (U : ℝ) : Prop :=
  ∀ {a b g A B N : ℕ}, Factors a b n g A B N → a^3 ≤ n → b^3 ≤ n →
    N.Coprime A → N.Coprime B →
    |rho (pr s * B) * (keep n m a b s).card -
      ((n:ℝ)-2*m) / a * latticeFactor s A B N| ≤ U^20

def pairs (n : ℕ) := CellSpectrum.spreadPairs n (1 + Real.log n)

def active (n a b : ℕ) : Prop :=
  let g := a.gcd b
  (n/g).Coprime (a/g) ∧ (n/g).Coprime (b/g)

def target (n m : ℕ) (s : Finset ℕ) (p : ℕ × ℕ) : ℝ :=
  let a := p.1
  let b := p.2
  let g := a.gcd b
  if active n a b then coeff n a * coeff n b *
    (rho (pr s * (a/g)) * (rho (pr s * (b/g)) * (keep n m a b s).card)) else 0

def approx (n m : ℕ) (s : Finset ℕ) (p : ℕ × ℕ) : ℝ :=
  let a := p.1
  let b := p.2
  let g := a.gcd b
  if active n a b then coeff n a * coeff n b *
    (rho (pr s * (a/g)) * (((n:ℝ)-2*m) / a * latticeFactor s (a/g) (b/g) (n/g))) else 0

variable {n m a b g N A B : ℕ} {s : Finset ℕ} {U : ℝ}

lemma Size.pos (h : Size n U) : 0 < U := by linarith [h.big]
lemma Size.one (h : Size n U) : 1 ≤ U := by linarith [h.big]
lemma Size.num (h : Size n U) : 1 ≤ n := by have := h.hn; omega

lemma Size.tau1 (h : Size n U) {v : ℕ} (hv : v ≤ n) : τ v ≤ U :=
  h.tau _ (hv.trans (Nat.le_self_pow (by decide) _))

lemma Size.cb (h : Size n U) {v : ℕ} (hv : v ≤ n) : |coeff n v| ≤ U := by
  rw [coeff,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ v.divisors.filter (fun d => d^16 ≤ n), (1:ℝ) :=
      sum_le_sum fun d _ => by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
    _ ≤ τ v := by rw [sum_const,nsmul_eq_mul,mul_one]; exact Nat.cast_le.mpr (card_filter_le _ _)
    _ ≤ U := h.tau1 hv

lemma Size.rho (h : Size n U) (hw : WindowOK n m s U) (ha : 0 < a) (h' : a ≤ n) :
    |TwoSieve.rho (pr s*a)| ≤ U^2 := by
  have hx := Nat.mul_pos hw.hs.pos ha
  rw [abs_of_pos (rho_pos hx), sq]
  exact (rho_le_tau _ hx).trans ((tau_mul _ _).trans
    (mul_le_mul ((tau_pr hw.hs).trans hw.count) (h.tau1 h') (tau_nn _) h.pos.le))

lemma Size.harm (h : Size n U) : (∑ i ∈ Icc 1 n, (1:ℝ)/i) ≤ U := by
  simpa only [wt,pow_zero,pow_one] using wt_bound_up h.log 0

lemma facts (hp : (a,b) ∈ pairs n) :
    Factors a b n (a.gcd b) (a/a.gcd b) (b/a.gcd b) (n/a.gcd b) ∧
      a^3 ≤ n ∧ b^3 ≤ n ∧ a ≤ n ∧ b ≤ n := by
  obtain ⟨hu,_,he,h3,hd⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  obtain ⟨ha,han⟩ := mem_Icc.mp ha
  obtain ⟨hb,hbn⟩ := mem_Icc.mp hb
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hL : 0 ≤ 1 + Real.log n := add_nonneg zero_le_one (Real.log_natCast_nonneg _)
  have hv : 1 ≤ Real.exp (uexp (1+Real.log n)) := Real.one_le_exp_iff.mpr (by unfold uexp; positivity)
  have hab : a ≤ b := Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg _) hv).trans he.le)
  exact ⟨⟨hg,Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left ..)) hg,
    Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right ..)) hg,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),
    Nat.mul_div_cancel' hd,Nat.coprime_div_gcd_div_gcd hg⟩,
    (Nat.pow_le_pow_left hab 3).trans h3,h3,han,hbn⟩

lemma point_error (h : Size n U) (hw : WindowOK n m s U) (hc : Points n m s U)
    (hp : (a,b) ∈ pairs n) :
    |target n m s (a,b) - approx n m s (a,b)| ≤ U^24 := by
  have hU := h.pos
  obtain ⟨z,ha,hb,han,hbn⟩ := facts hp
  by_cases hok : active n a b
  · obtain ⟨h1,h2⟩ := (show (n/a.gcd b).Coprime (a/a.gcd b) ∧
      (n/a.gcd b).Coprime (b/a.gcd b) from hok)
    have hv := h.rho hw z.hA ((Nat.div_le_self ..).trans han)
    have hx := hc z ha hb h1 h2
    simp only [target,approx,hok,ite_true,← mul_sub,abs_mul]
    exact (mul_le_mul (mul_le_mul (h.cb han) (h.cb hbn) (abs_nonneg _) hU.le)
      (mul_le_mul hv hx (abs_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)
  · simp only [target,approx,hok,ite_false,sub_self,abs_zero]; positivity

lemma count_pairs (h : Size n U) : ((pairs n).card : ℝ) ≤ U^80000 := by
  let r := ⌊U^40000⌋₊
  have hU := h.pos
  have hq (v : ℕ) (hv : v ^ 3 ≤ n) : v ≤ r := by
    have hx : (v:ℝ)^3 ≤ (U^40000)^3 := by
      rw [← pow_mul,show 40000 * 3 = 120000 by decide,← h.scale];exact_mod_cast hv
    exact Nat.le_floor (le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hx)
  have he : pairs n ⊆ Icc 1 r ×ˢ Icc 1 r := by
    rintro ⟨a,b⟩ hp
    obtain ⟨z,ha,hb,_⟩ := facts hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨z.apos,hq _ ha⟩,mem_Icc.mpr ⟨z.bpos,hq _ hb⟩⟩
  refine (Nat.cast_le.mpr (card_le_card he)).trans ?_
  rw [card_product,Nat.card_Icc, Nat.add_sub_cancel,Nat.cast_mul,
    show U^80000 = U^40000 * U^40000 by rw [← pow_add]]
  have hx : (r:ℝ) ≤ U^40000 := Nat.floor_le (by positivity)
  exact mul_self_le_mul_self (by positivity) hx

def baseBand (n g b : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun A => g*A ≤ n ∧ n < (g*A)^4 ∧
    ((g*A:ℕ):ℝ) * Real.exp (uexp (1+Real.log n)) < b

lemma intervalBand (hn : 4 ≤ n) (g b : ℕ) :
    ∃ lo hi, baseBand n g b = Icc lo hi ∧ hi ≤ n ∧ ∀ x ∈ Icc lo hi, 1 < g*x := by
  let S := baseBand n g b
  by_cases he : S.Nonempty
  · let l := S.min' he
    let r := S.max' he
    have hl := mem_filter.mp (S.min'_mem he)
    have hr := mem_filter.mp (S.max'_mem he)
    have heq : baseBand n g b = Icc l r := by
      ext x
      constructor
      · intro hx
        exact mem_Icc.mpr ⟨min'_le _ _ hx, le_max' _ _ hx⟩
      intro hx
      obtain ⟨h1,h2⟩ := mem_Icc.mp hx
      have hx1 := Nat.mul_le_mul_left g h1
      have hx2 := Nat.mul_le_mul_left g h2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hl.1).1.trans h1,
        h2.trans (mem_Icc.mp hr.1).2⟩,hx2.trans hr.2.1,
        hl.2.2.1.trans_le (Nat.pow_le_pow_left hx1 _),
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx2)
          (Real.exp_pos _).le) hr.2.2.2⟩
    refine ⟨l,r,heq,(mem_Icc.mp hr.1).2,?_⟩
    intro x hx
    rw [← heq] at hx
    have hv := (mem_filter.mp hx).2.2.1
    by_contra! h
    have hc := Nat.pow_le_pow_left h 4
    omega
  · have h := not_nonempty_iff_eq_empty.mp he
    exact ⟨1,0,by simpa [S] using h,Nat.zero_le _,by simp⟩

def block (n g B : ℕ) : Finset ℕ :=
  (baseBand n g (g*B)).filter (fun A => A.Coprime B)

def partners (n g : ℕ) := (Icc 1 n).filter fun B => g*B ≤ n ∧ (g*B)^3 ≤ n

def zones (n : ℕ) := n.divisors ×ˢ Icc 1 n

def packet (n : ℕ) (i : ℕ × ℕ) :=
  if i.2 ∈ partners n i.1 then block n i.1 i.2 else ∅

lemma blockFacts (_hn : 4 ≤ n) (hg : g ∈ n.divisors) (hb : B ∈ partners n g)
    (ha : A ∈ block n g B) :
    (g*A).gcd (g*B) = g ∧ (g*A,g*B) ∈ pairs n := by
  obtain ⟨hh,he⟩ := mem_filter.mp ha
  obtain ⟨hx,h1,h2,h3⟩ := mem_filter.mp hh
  obtain ⟨hB,h4,h5⟩ := mem_filter.mp hb
  have hgg : 0 < g := Nat.pos_of_mem_divisors hg
  have h0 : (g*A).gcd (g*B) = g := by rw [Nat.gcd_mul_left,he.gcd_eq_one,Nat.mul_one]
  refine ⟨h0,mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hgg (mem_Icc.mp hx).1,h1⟩,
      mem_Icc.mpr ⟨Nat.mul_pos hgg (mem_Icc.mp hB).1,h4⟩⟩,h2,h3,h5,?_⟩⟩
  exact h0.symm ▸ (Nat.mem_divisors.mp hg).1

lemma disassemble (h : Size n U) (f : ℕ × ℕ → ℝ) :
    ∑ p ∈ pairs n, f p =
    ∑ z ∈ zones n, ∑ A ∈ packet n z, f (z.1*A,z.1*z.2) := by
  have hm : ∀ p ∈ pairs n, (p.1.gcd p.2,p.2/(p.1.gcd p.2)) ∈ zones n := by
    rintro ⟨a,b⟩ hp
    obtain ⟨z,_,_,_,hb⟩ := facts hp
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2.2.2.2,by have := h.hn;omega⟩,
      mem_Icc.mpr ⟨z.hw,(Nat.div_le_self ..).trans hb⟩⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl ?_
  rintro ⟨g,B⟩ hi
  have hg := (mem_product.mp hi).1
  have hg0 := Nat.pos_of_mem_divisors hg
  have hpart (x : ℕ) (hx : x ∈ packet n (g,B)) :=
    show B ∈ partners n g ∧ x ∈ block n g B from by
      simp only [packet] at hx
      split_ifs at hx with h'
      · exact ⟨h',hx⟩
      · simp at hx
  symm
  refine sum_bij (fun x _ => (g*x,g*B)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨hb,ha⟩ := hpart x hx
    obtain ⟨h0,hu⟩ := blockFacts h.hn hg hb ha
    exact mem_filter.mpr ⟨hu, by simp only [h0,Nat.mul_div_cancel_left B hg0]⟩
  · intro x _ y _ he
    exact Nat.eq_of_mul_eq_mul_left hg0 (congrArg Prod.fst he)
  · rintro ⟨a,b⟩ hmem
    obtain ⟨hp,he⟩ := mem_filter.mp hmem
    simp only [Prod.mk.injEq] at he
    obtain ⟨z,_,hb,ha',hb'⟩ := facts hp
    have ea : g * (a/g) = a := Nat.mul_div_cancel' (he.1 ▸ Nat.gcd_dvd_left a b)
    have eb : g * B = b := by rw [← he.2, ← he.1];exact z.eb
    have hbp : B ∈ partners n g :=
      mem_filter.mpr ⟨(mem_product.mp hi).2, by rw [eb];exact ⟨hb',hb⟩⟩
    refine ⟨a/g, ?_,by simp only [ea,eb]⟩
    simp only [packet,hbp,ite_true]
    have hcp : (a/g).Coprime B := by rw [← he.2,← he.1];exact z.cp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,(Nat.div_le_self ..).trans ha'⟩,?_⟩,hcp⟩
    · rw [← he.1];exact z.hA
    · rw [ea,eb]
      exact ⟨ha',(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2.1⟩

def conductor (n g B : ℕ) (t : Finset ℕ) := B * (n/g) * pr t

def mult (n m g B : ℕ) (t : Finset ℕ) : ℝ :=
  if (n/g).Coprime B ∧ (pr t).Coprime (n/g) then
    coeff n (g*B) * (((n:ℝ)-2*m)/g) * (sg t / ((B*pr t).totient:ℝ))
  else 0

def single (n m g B : ℕ) (s t : Finset ℕ) : ℝ :=
  mult n m g B t * ∑ A ∈ (baseBand n g (g*B)).filter (fun A => A.Coprime (conductor n g B t)),
    coeff n (g*A) * rho (pr s*A) / (A:ℝ)

lemma one_slice (hg : g ∈ n.divisors) (hb : B ∈ partners n g)
    (ha : A ∈ block n g B) (h : Size n U) :
    approx n m s (g*A,g*B) =
      ∑ t ∈ s.powerset,
        if A.Coprime (conductor n g B t) then
          mult n m g B t * (coeff n (g*A) * rho (pr s*A) / (A:ℝ)) else 0 := by
  obtain ⟨he,_⟩ := blockFacts h.hn hg hb ha
  have hg0 := Nat.pos_of_mem_divisors hg
  have hab := (mem_filter.mp ha).2
  simp only [approx,active,he,Nat.mul_div_cancel_left _ hg0]
  by_cases hn : (n/g).Coprime A ∧ (n/g).Coprime B
  · rw [ite_eq_left hn,latticeFactor,mul_sum,mul_sum,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    have h1 : A.Coprime (conductor n g B t) ↔ (pr t).Coprime A := by
      rw [conductor,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right,
        and_iff_right (And.intro hab hn.1.symm),Nat.coprime_comm]
    have h2 : ((n/g).Coprime B ∧ (pr t).Coprime (n/g)) ↔ (pr t).Coprime (n/g) :=
      and_iff_right hn.2
    simp only [h1,mult,h2,Nat.coprime_mul_iff_right,Nat.cast_mul]
    split_ifs <;> (try tauto) <;> ring
  · rw [ite_eq_right hn]
    symm
    refine sum_eq_zero fun t _ => ?_
    split
    · rename_i hx
      have hA := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hx).1).2.symm
      have hf : ¬(n/g).Coprime B := fun hb' => hn ⟨hA,hb'⟩
      simp only [mult,hf,false_and,ite_false,zero_mul]
    · rfl

lemma packet_sum (h : Size n U) (hg : g ∈ n.divisors) (hb : B ∈ partners n g) :
    (∑ A ∈ packet n (g,B), approx n m s (g*A,g*B)) =
      ∑ t ∈ s.powerset, single n m g B s t := by
  simp only [packet,hb,ite_true]
  rw [sum_congr rfl fun A ha => one_slice (m:=m) (s:=s) hg hb ha h,sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_filter,single,mul_sum]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext A
  simp only [block,mem_filter,conductor,Nat.coprime_mul_iff_right]
  tauto

lemma single_le (h : Size n U) (hw : WindowOK n m s U) (hc : Smooth n s U)
    (hg : g ∈ n.divisors) (hb : B ∈ partners n g) {t : Finset ℕ} (ht : t ∈ s.powerset) :
    |single n m g B s t| ≤ (n:ℝ)/U^588 * (1/(B:ℝ)) := by
  have hu := h.pos
  have hn := h.num
  have hg0 := Nat.pos_of_mem_divisors hg
  have hg1 := Nat.le_of_dvd hn (Nat.mem_divisors.mp hg).1
  obtain ⟨hB,h1,_⟩ := mem_filter.mp hb
  obtain ⟨hb0,hb1⟩ := mem_Icc.mp hB
  have he := (hw.hs.mono (mem_powerset.mp ht)).pos
  have he1 := (Nat.le_of_dvd hw.hs.pos (pr_dvd (mem_powerset.mp ht))).trans hw.prod
  have hN := Nat.div_pos hg1 hg0
  have hh : 0 < conductor n g B t := Nat.mul_pos (Nat.mul_pos hb0 hN) he
  have hh' : conductor n g B t ≤ n^12 := by
    have h2 : B * (n/g) ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul hb1 (Nat.div_le_self ..)
    exact (Nat.mul_le_mul h2 he1).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right hn (by decide))
  obtain ⟨lo,hi,hc',hhi,hl⟩ := intervalBand h.hn g (g*B)
  have hφ : 1 / ((B*pr t).totient:ℝ) ≤ U / B := by
    have hd : B.totient ≤ (B*pr t).totient := Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos hb0 he))
      (Nat.totient_dvd_of_dvd (dvd_mul_right _ _))
    have ht' : (0:ℝ)<B.totient := by exact_mod_cast Nat.totient_pos.mpr hb0
    have h0 : (0:ℝ)<B := by exact_mod_cast hb0
    refine (one_div_le_one_div_of_le ht' (Nat.cast_le.mpr hd)).trans ?_
    rw [div_le_div_iff₀ ht' h0,one_mul]
    exact (div_le_iff₀ ht').mp ((rho_le_tau B hb0).trans (h.tau1 hb1))
  have hd : |((n:ℝ)-2*m)/g| ≤ (n:ℝ)/g := by
    have hnm : 2*(m:ℝ) ≤ n := by exact_mod_cast (show 2*m ≤ n by have := hw.mid; omega)
    rw [abs_div,abs_of_nonneg (sub_nonneg.mpr hnm),abs_of_nonneg (Nat.cast_nonneg g)]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
  have he' : |sg t / ((B*pr t).totient:ℝ)| ≤ U / B := by
    rw [abs_div,abs_sg,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hφ
  have hf : |mult n m g B t| ≤ U * ((n:ℝ)/g) * (U/B) := by
    unfold mult
    split
    · rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (h.cb h1) hd (abs_nonneg _) hu.le)
        he' (abs_nonneg _) (by positivity)
    · rw [abs_zero]; positivity
  rw [single,hc',abs_mul]
  have hq := hc hg0 hg1 hh hh' lo hi hhi hl
  refine (mul_le_mul hf hq (abs_nonneg _) (by positivity)).trans_eq ?_
  have hgℝ : (0:ℝ) < g := by exact_mod_cast hg0
  have hbℝ : (0:ℝ) < B := by exact_mod_cast hb0
  field_simp

lemma packet_le (h : Size n U) (hw : WindowOK n m s U) (hc : Smooth n s U)
    (hg : g ∈ n.divisors) (hB : B ∈ Icc 1 n) :
    |∑ A ∈ packet n (g,B), approx n m s (g*A,g*B)| ≤ (n:ℝ)/U^587 * (1/(B:ℝ)) := by
  have hu := h.pos
  by_cases hb : B ∈ partners n g
  · rw [packet_sum h hg hb]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ ht => single_le h hw hc hg hb ht).trans ?_)
    rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_right hw.count (by positivity)).trans_eq ?_
    have hb0 : (0:ℝ)<B := by exact_mod_cast (mem_Icc.mp hB).1
    field_simp
  · simp only [packet,hb,ite_false,sum_empty,abs_zero]; positivity

lemma model_main (h : Size n U) (hw : WindowOK n m s U) (hc : Smooth n s U) :
    |∑ p ∈ pairs n, approx n m s p| ≤ (n:ℝ)/U^585 := by
  have hu := h.pos
  rw [disassemble h,zones,sum_product]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _g ∈ n.divisors, (n:ℝ)/U^586 := by
      refine sum_le_sum fun g hg => (abs_sum_le_sum_abs _ _).trans
        ((sum_le_sum fun _ hb => packet_le h hw hc hg hb).trans ?_)
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left h.harm (by positivity)).trans_eq ?_
      field_simp
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (h.tau1 (le_refl n)) (by positivity)).trans_eq ?_
      field_simp

lemma target_bound (h : Size n U) (hw : WindowOK n m s U) (hc : Smooth n s U)
    (ht : Points n m s U) : |∑ p ∈ pairs n, target n m s p| ≤ (n:ℝ)/U^584 := by
  have hu := h.pos
  have herr : |(∑ p ∈ pairs n, target n m s p) - ∑ p ∈ pairs n, approx n m s p| ≤
      U^80024 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ pairs n, U^24 := sum_le_sum fun ⟨a,b⟩ hp => point_error h hw ht hp
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (count_pairs h) (by positivity)).trans_eq
          (by rw [← pow_add])
  have ha : U^80024 ≤ (n:ℝ)/U^585 := by
    rw [le_div_iff₀ (by positivity),← pow_add,h.scale]
    exact pow_le_pow_right₀ h.one (by decide)
  have hsum := (abs_sub_le (∑ p ∈ pairs n, target n m s p)
    (∑ p ∈ pairs n, approx n m s p) 0)
  rw [sub_zero,sub_zero] at hsum
  refine hsum.trans ((add_le_add (herr.trans ha) (model_main h hw hc)).trans ?_)
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right (show 2 ≤ U by linarith [h.big]) (by positivity)).trans_eq
    (by field_simp)

def avgPair (s : Finset (ℕ×ℕ)) : ℝ :=
  if s.Nonempty then (∑ x ∈ s,F x.1) * (∑ x ∈ s,F x.2) / (s.card:ℝ) else 0

def fineRow (n m a b : ℕ) (s : Finset ℕ) (d : ℕ) :=
  ∑ i ∈ (arena n m a b s).image (CellSpectrum.hue d),
    avgPair ((arena n m a b s).filter fun x => CellSpectrum.hue d x = i)

theorem coarse_one (n m a b : ℕ) (s : Finset ℕ) :
    fineRow n m a b s 1 = avgPair (arena n m a b s) := by
  let V := arena n m a b s
  change (∑ i ∈ V.image (CellSpectrum.hue 1),
    avgPair (V.filter fun x => CellSpectrum.hue 1 x = i)) = avgPair V
  by_cases hv : V.Nonempty
  · have he : V.image (CellSpectrum.hue 1) = {(0,0)} := by
      obtain ⟨x,hx⟩ := hv
      refine eq_singleton_iff_unique_mem.mpr ⟨mem_image.mpr ⟨x,hx,?_⟩,?_⟩
      · simp [CellSpectrum.hue,Nat.mod_one]
      · intro i hi
        obtain ⟨y,_,rfl⟩ := mem_image.mp hi
        simp [CellSpectrum.hue,Nat.mod_one]
    rw [he,sum_singleton]
    simp [CellSpectrum.hue,Nat.mod_one]
  · simp [not_nonempty_iff_eq_empty.mp hv,avgPair]

namespace MeanControl
open CellSpectrum (hue coloredBoth)
variable {n m a b d : ℕ} {s t : Finset ℕ} {U : ℝ}

def rate (n g w j d : ℕ) (s : Finset ℕ) : ℝ :=
  if (n/g).Coprime w ∧ j.Coprime d then rho (pr s*d*w) else 0

def product (n a b d : ℕ) (s : Finset ℕ) (i : ℕ × ℕ) : ℝ :=
  let g := a.gcd b
  rate n g (b/g) i.1 d s * rate n g (a/g) i.2 d s

lemma colored (he : pr t = pr s * d) (x : ℕ × ℕ) :
    product n a b d s (hue d x) =
      if (x.1 * x.2).Coprime d then
        (if active n a b then rho (pr t * (b / a.gcd b)) * rho (pr t * (a / a.gcd b)) else 0)
      else 0 := by
  have hmod (v : ℕ) : (v % d).Coprime d ↔ v.Coprime d := by
    rw [Nat.Coprime,Nat.Coprime,(Nat.mod_modEq v d).gcd_eq]
  simp only [product,rate,active,hue,hmod,Nat.coprime_mul_iff_left,he]
  split_ifs <;> simp_all

lemma refine_arena (n m a b : ℕ) (he : pr t = pr s * d) :
    ((arena n m a b s).filter fun x => (x.1 * x.2).Coprime d) = keep n m a b t := by
  rw [← arena_keep]
  ext x
  simp only [arena, mem_filter, he, Nat.coprime_mul_iff_right]
  tauto

lemma total (n m a b : ℕ) (he : pr t = pr s * d) :
    coeff n a * coeff n b *
      (∑ i ∈ (arena n m a b s).image (hue d),
        (((arena n m a b s).filter (fun x => hue d x = i)).card:ℝ) * product n a b d s i) =
      target n m t (a,b) := by
  have hm : ∀ x ∈ arena n m a b s, hue d x ∈ (arena n m a b s).image (hue d) :=
    fun _ hx => mem_image_of_mem _ hx
  have hsum := sum_fiberwise_of_maps_to' hm (product n a b d s)
  simp only [sum_const,nsmul_eq_mul] at hsum
  rw [hsum]
  simp_rw [colored he]
  rw [← sum_filter,refine_arena n m a b he, sum_const, nsmul_eq_mul]
  simp only [target]
  split <;> ring

lemma avg_diff (X Y C r w : ℝ) (hc : 0 < C)
    (hy : |Y| ≤ C * U^2) (hr : |r| ≤ U^2) :
    |X*Y/C - C*(r*w)| ≤ U^2 * (|X-C*r| + |Y-C*w|) := by
  have hq : |Y/C| ≤ U^2 := by
    rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,mul_comm]
    exact hy
  rw [show X*Y/C - C*(r*w) = Y/C * (X-C*r) + r*(Y-C*w) by field_simp; ring, mul_add (U^2)]
  exact (abs_add_le ..).trans (by
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hq (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hr (abs_nonneg _)))

lemma rate_bound (h : Size n U) (ht : WindowOK n m t U) (he : pr t = pr s * d)
    {w : ℕ} (hw : w ≤ n) (g j : ℕ) : |rate n g w j d s| ≤ U^2 := by
  unfold rate
  split
  · rw [← he]
    by_cases hw0 : w = 0
    · simp [hw0,rho,sq_nonneg]
    have hx := Nat.mul_pos ht.hs.pos (Nat.pos_of_ne_zero hw0)
    rw [abs_of_pos (rho_pos hx),sq]
    have htau := h.tau _ (hw.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) n))
    exact (rho_le_tau _ hx).trans ((tau_mul _ _).trans
      (mul_le_mul ((tau_pr ht.hs).trans ht.count) htau (tau_nn _) (by linarith [h.big])))
  · rw [abs_zero]; positivity

lemma cell_bound (h : Size n U) (hs : WindowOK n m s U) (ht : WindowOK n m t U)
    (he : pr t = pr s * d) (hb : b ≤ n) (a : ℕ) (i : ℕ × ℕ)
    (hi : i ∈ (arena n m a b s).image (hue d)) :
    let B := (arena n m a b s).filter fun x => hue d x = i
    |avgPair B - B.card * product n a b d s i| ≤ U^2 * coloredBoth n m a b s d i := by
  intro B
  have hB : B.Nonempty := by
    obtain ⟨x,hx,hx'⟩ := mem_image.mp hi
    exact ⟨x,mem_filter.mpr ⟨hx,hx'⟩⟩
  have hu : 0 ≤ U := (by positivity : 0 ≤ (2:ℝ)^s.card).trans hs.count
  have hu2 : U ≤ U^2 := le_self_pow₀ (by linarith [h.big]) (by decide)
  have hY : |∑ x ∈ B, F x.2| ≤ (B.card:ℝ) * U^2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => U^2) ?_).trans_eq
      (by simp [nsmul_eq_mul]))
    intro x hx
    have heq := (mem_filter.mp hx).1
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_product.mp (mem_filter.mp heq).1).2
    have hlog := Real.log_le_log (by exact_mod_cast h1 : (0:ℝ) < x.2)
      (by exact_mod_cast h2 : (x.2:ℝ) ≤ n)
    exact (F_bound _ hu (hlog.trans (by linarith [h.log]))).trans hu2
  rw [avgPair,ite_eq_left hB]
  have hC : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  exact avg_diff _ _ _ _ (rate n (a.gcd b) (a / a.gcd b) i.2 d s) hC hY
    (rate_bound h ht he ((Nat.div_le_self b (a.gcd b)).trans hb) (a.gcd b) i.1)

lemma coeff_le (n a : ℕ) : |coeff n a| ≤ τ a := by
  rw [coeff,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _x ∈ a.divisors.filter (fun j => j^16 ≤ n), (1:ℝ) :=
         sum_le_sum fun d _ => by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
       _ ≤ τ a := by rw [sum_const,nsmul_eq_mul,mul_one]; exact Nat.cast_le.mpr (card_filter_le _ _)

lemma row_bound (h : Size n U) (hs : WindowOK n m s U) (ht : WindowOK n m t U)
    (he : pr t = pr s * d) (a b : ℕ) (hb : b ≤ n) :
    |coeff n a * coeff n b * fineRow n m a b s d - target n m t (a,b)| ≤
      U^2 * (τ a * τ b * ∑ i ∈ (arena n m a b s).image (hue d),
        coloredBoth n m a b s d i) := by
  rw [← total _ _ _ _ he, ← mul_sub, abs_mul, fineRow, ← sum_sub_distrib]
  calc _ ≤ (τ a * τ b) * (U^2 * ∑ i ∈ (arena n m a b s).image (hue d),
             coloredBoth n m a b s d i) := by
          apply mul_le_mul _ _ (abs_nonneg _) (mul_nonneg (tau_nn _) (tau_nn _))
          · rw [abs_mul]
            exact mul_le_mul (coeff_le n a) (coeff_le n b) (abs_nonneg _) (tau_nn a)
          · rw [mul_sum]
            exact (abs_sum_le_sum_abs _ _).trans
              (sum_le_sum fun i hi => cell_bound h hs ht he hb a i hi)
       _ = _ := by ring

end MeanControl

theorem compare (n m : ℕ) (s t : Finset ℕ) (d : ℕ) (U : ℝ) (h : Size n U)
    (hs : WindowOK n m s U) (ht : WindowOK n m t U) (he : pr t = pr s * d) :
    |(∑ p ∈ pairs n, coeff n p.1 * coeff n p.2 * fineRow n m p.1 p.2 s d) -
      (∑ p ∈ pairs n, target n m t p)| ≤ U^2 * (∑ p ∈ pairs n, τ p.1 * τ p.2 *
      ∑ i ∈ (arena n m p.1 p.2 s).image (CellSpectrum.hue d),
        CellSpectrum.coloredBoth n m p.1 p.2 s d i) := by
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  rintro ⟨a,b⟩ hp
  have hb := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).2).2
  exact MeanControl.row_bound h hs ht he a b hb

end CellMod
end
