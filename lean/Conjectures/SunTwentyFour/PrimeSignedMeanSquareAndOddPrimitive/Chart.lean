import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Defs

open Finset S24
open scoped Classical
namespace OP

/- Adapted from allezgavin's Sun24ExceptionalSet11Part16.Charts, using
   roadtoagi's Sun24AdmissibleChartAnd2adic and konano's
   Jacobi1829TwoSquareRepresentationFormula. -/
private lemma chart_lift {m v : ℕ} (hv : v ≤ 2) {i j : ℤ} (he : i^2+j^2 = (m:ℤ)) :
    ∃ a b : ℤ, a^2+b^2 = ((2^v*m : ℕ):ℤ) := by
  push_cast
  rw [← he]
  interval_cases v
  · exact ⟨i,j,by ring⟩
  · exact ⟨i+j,i-j,by ring⟩
  · exact ⟨2*i,2*j,by ring⟩

private lemma chart_mass {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ mass m ∧ (0 < mass m → ∃ i j : ℤ, i^2+j^2 = (m:ℤ)) := by
  have hJ : (((Icc (-(m:ℤ)) m ×ˢ Icc (-(m:ℤ)) m).filter
      fun q => q.1^2+q.2^2 = (m:ℤ)).card : ℤ) =
      4 * (((m.divisors.filter (fun d => d % 4=1)).card : ℤ) -
        ((m.divisors.filter (fun d => d % 4=3)).card : ℤ)) := by
    convert Conjectures.Goldbach.Jacobi1829TwoSquareRepresentationFormula m hm using 1 <;> congr! 10
  have hchi (d : ℕ) : chi d = (if d % 4=1 then (1:ℝ) else 0) -
      (if d % 4=3 then (1:ℝ) else 0) := by
    unfold chi
    split_ifs <;> norm_num; omega
  unfold mass
  simp_rw [hchi]
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const]
  simp only [nsmul_eq_mul, mul_one]
  constructor
  · apply sub_nonneg.mpr
    exact_mod_cast (show (m.divisors.filter (fun d => d % 4=3)).card ≤
      (m.divisors.filter (fun d => d % 4=1)).card by omega)
  · intro h
    have hlt : (m.divisors.filter (fun d => d % 4=3)).card <
        (m.divisors.filter (fun d => d % 4=1)).card := by
      exact_mod_cast sub_pos.mp h
    have hne : 0 < ((Icc (-(m:ℤ)) m ×ˢ Icc (-(m:ℤ)) m).filter
        fun q => q.1^2+q.2^2 = (m:ℤ)).card := by omega
    obtain ⟨q,hq⟩ := card_pos.mp hne
    exact ⟨q.1,q.2,(mem_filter.mp hq).2⟩

theorem chooseChart {T P n : ℕ} (hT : 1000000 ≤ T) (hP : 1 ≤ P)
    (hn : slab P n) (hf : Free n) (hrp : ¬ Rep n) :
    let L := MT.level T
    ∃ x y r : ℕ, x < L ∧ y < L ∧ 1 ≤ r ∧ r ≤ 4 ∧ r ∣ L ∧
    ∀ z ∈ rect L x y P P, goodHead P L n r z ∧ 0 ≤ amount r n z ∧
      (0 < amount r n z → ∃ p : ℕ, p.Prime ∧ T < p ∧ p ≤ P ∧ p ∣ z.1 ∧ p ∣ z.2) := by
  let S := MT.primesTo T
  let L := MT.level T
  have hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun _ hp => (mem_filter.mp hp).2
  have hn16 : ¬ 16 ∣ n := hf.2 2 Nat.prime_two
  have hp := hP
  have hL : 0 < L := Nat.mul_pos (by decide : 0 < 16)
    (prod_pos fun p h => (hS p h).1.pos)
  have hp4 : 0 < P^4 := pow_pos hp _
  obtain ⟨hnlo,hnhi⟩ := hn
  unfold top at hnhi
  have hn1 : 1 ≤ n := hf.1
  obtain ⟨a₀,t₀,v,hv,hchart⟩ :=
    Conjectures.Oeis.Sun24AdmissibleChartAnd2adic.1 n S hn1 hn16 hS
  have hr : 1 ≤ 2^v := Nat.one_le_pow v _ (by decide)
  have hr' : 2^v ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) hv
  have hrL : 2^v ∣ L := dvd_trans (pow_dvd_pow 2 (by omega : v ≤ 4))
    (dvd_mul_right 16 (∏ p ∈ S, p))
  refine ⟨a₀ % L,t₀ % L,2^v,Nat.mod_lt _ hL,Nat.mod_lt _ hL,hr,hr',hrL,?_⟩
  rintro ⟨a,t⟩ hat
  have hf : F0 a t ≤ 50*P^4 := rect_le hat
  have hlt : F0 a t < n := by omega
  have hy : 78*P^4 ≤ n-F0 a t := by omega
  have hy' : n-F0 a t ≤ 1024*P^4 := by omega
  obtain ⟨ha,ht⟩ := mem_product.mp hat
  have ha' : a % L = a₀ % L := (mem_filter.mp ha).2.trans (Nat.mod_mod ..)
  have ht' : t % L = t₀ % L := (mem_filter.mp ht).2.trans (Nat.mod_mod ..)
  obtain ⟨hsq,hd,hm4,havoid⟩ := hchart a t ha' ht' hlt
  let m := (n-F0 a t) / 2^v
  change m % 4 = 1 at hm4
  have hm : 0 < m := lt_of_lt_of_le (by rw [hm4]; decide) (Nat.mod_le m 4)
  have he : n-F0 a t = 2^v*m := (Nat.mul_div_cancel' hd).symm
  have hmL : m.Coprime L := by
    have hm2 : m.Coprime 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ m)).symm
    refine Nat.coprime_mul_iff_right.mpr ⟨hm2.pow_right 4,Nat.coprime_prod_right_iff.mpr ?_⟩
    intro p hpS
    apply Nat.Coprime.symm
    apply (hS p hpS).1.coprime_iff_not_dvd.mpr
    exact fun h => (havoid p hpS).2 (dvd_trans h (Nat.div_dvd_of_dvd hd))
  obtain ⟨hpos,hrep⟩ := chart_mass hm
  refine ⟨⟨hlt.le,he,hy,hy',hm,hm4,hmL⟩,hpos,?_⟩
  intro h
  obtain ⟨i,j,hij⟩ := hrep h
  obtain ⟨z,w,hzw⟩ := chart_lift hv hij
  have h2 : z.natAbs^2+w.natAbs^2 = 2^v*m := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
    exact hzw
  have hn : n = (a^2)^2 + (t*(a+6*t))^2 + z.natAbs^2 + w.natAbs^2 := by
    rw [add_assoc, h2, ← pow_mul]
    change n = F0 a t + 2^v*m
    omega
  have hsq' : IsSquare (a^2) := ⟨a,pow_two a⟩
  have hprim : ¬ ∀ p : ℕ, p.Prime → p ≠ 2 →
      ¬ (p ∣ a^2 ∧ p ∣ t*(a+6*t) ∧ p ∣ z.natAbs ∧ p ∣ w.natAbs) := by
    intro hall
    apply hrp
    rcases le_total z.natAbs w.natAbs with hle|hle
    · exact ⟨_,_,_,_,hn,hle,hsq',hsq,hall⟩
    · refine ⟨_,_,_,_,hn.trans (add_right_comm ..),hle,hsq',hsq,?_⟩
      intro p hp' hodd hdiv
      exact hall p hp' hodd ⟨hdiv.1,hdiv.2.1,hdiv.2.2.2,hdiv.2.2.1⟩
  push Not at hprim
  obtain ⟨p,hprime,hodd,hdiv,hydiv,_,_⟩ := hprim
  have hpa : p ∣ a := hprime.dvd_of_dvd_pow hdiv
  have hlarge : T < p := by
    by_contra! hle
    exact (havoid p (mem_filter.mpr ⟨mem_range.mpr (by omega),hprime,hodd⟩)).1 hpa
  have ha0 : 0 < a := by
    have h3 : 3 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by decide,by decide⟩
    exact Nat.pos_of_ne_zero fun hzero => (havoid 3 h3).1 (hzero ▸ dvd_zero 3)
  have haP : a ≤ P := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ha).1)
  refine ⟨p,hprime,hlarge,(Nat.le_of_dvd ha0 hpa).trans haP,hpa,?_⟩
  rcases hprime.dvd_mul.mp hydiv with ht'|ht'
  · exact ht'
  · have h6 : ¬ p ∣ 6 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact (hprime.dvd_mul.mp ((Nat.dvd_add_iff_right hpa).mpr ht')).resolve_left h6

end OP
