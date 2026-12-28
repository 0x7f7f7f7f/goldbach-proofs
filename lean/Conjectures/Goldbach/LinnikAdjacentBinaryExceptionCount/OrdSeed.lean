import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdMean
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkPairs
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.WalkPeriod

/-! The reduced residue model on a wheel class is the linear Selberg seed. -/
namespace AdjacentPair.Ord
open Finset Filter Walk Walk.Selberg
open scoped Classical Topology
noncomputable section

variable {X W U q r : ℕ} {P S : Pool} {z : ℤ}


theorem int_unit_iff (q : ℕ) (z : ℤ) : IsUnit (z:ZMod q) ↔ Nat.Coprime z.natAbs q := by
  rw [← ZMod.isUnit_iff_coprime, ← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,Int.cast_neg]
    exact ⟨fun hu => hu.neg,fun hu => by simpa using hu.neg⟩

theorem pCell_product (hq : 0 < q) (z : ℤ) :
    pCell q z = ((∏ p ∈ q.primeFactors, (1 + digit p z)) : ℝ) := by
  unfold pCell
  simp only [int_unit_iff]
  split_ifs with h
  · have hprod : ∏ p ∈ q.primeFactors, (1 + digit p z) = euler q.primeFactors := by
      apply prod_congr rfl
      intro p hp
      obtain ⟨hp1,hp2,_⟩ := Nat.mem_primeFactors.mp hp
      have hn : ¬ (p:ℤ) ∣ z := by
        intro hd
        have hd' : p ∣ z.natAbs := by simpa using (Int.natAbs_dvd_natAbs.mpr hd)
        exact hp1.not_dvd_one (h.gcd_eq_one ▸ (Nat.dvd_gcd hd' hp2))
      simp [digit,hn]
    have he := euler_wheel hq
    have hφ : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    have heq : euler q.primeFactors = (q:ℝ)/q.totient := by
      rw [← mul_div_assoc,div_eq_iff (by positivity : (q:ℝ) ≠ 0),one_mul] at he
      exact (eq_div_iff hφ).mpr he
    rw [hprod,heq]
    push_cast
    rfl
  · obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show Nat.gcd z.natAbs q ≠ 1 from h)
    obtain ⟨h1,h2⟩ := Nat.dvd_gcd_iff.mp hp'
    have hm : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,h2,hq.ne'⟩
    have hd : (p:ℤ) ∣ z := Int.natAbs_dvd_natAbs.mp (by simpa using h1)
    rw [prod_eq_zero hm (by simp [digit,hd]),Complex.ofReal_zero]

theorem pCell_split (hW : 0 < W) (hq : 0 < q) (z : ℤ) :
    pCell (W*q) z = pCell W z *
      ((∑ S ∈ (q.primeFactors \ W.primeFactors).powerset, feature S z) : ℝ) := by
  rw [pCell_product (mul_pos hW hq),pCell_product hW,Nat.primeFactors_mul hW.ne' hq.ne']
  have h : W.primeFactors ∪ q.primeFactors =
      W.primeFactors ∪ (q.primeFactors \ W.primeFactors) := by
    ext p
    simp
  rw [h,prod_union (by exact disjoint_sdiff_self_right)]
  simp only [Complex.ofReal_mul]
  congr 2
  exact prod_one_add _

theorem divisors_seed (hP : PrimePool P) (hq : 0 < q)
    (he : q.primeFactors ∩ P = q.primeFactors \ W.primeFactors) :
    P.powerset.filter (fun S => modulus S ∣ q) = (q.primeFactors \ W.primeFactors).powerset := by
  rw [← he]
  ext S
  simp only [mem_filter,mem_powerset]
  constructor
  · intro ⟨hS,hd⟩
    exact fun p hp => mem_inter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hP p (hS hp),(dvd_modulus hp).trans hd,hq.ne'⟩,hS hp⟩
  · intro h
    have h1 : S ⊆ q.primeFactors := h.trans inter_subset_left
    exact ⟨h.trans inter_subset_right,
      (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) h1).trans (Nat.prod_primeFactors_dvd q)⟩

def seedPart (W : ℕ) (P : Pool) (z : ℤ) (r : ℕ) : ℂ :=
  pCell W z * ((∑ S ∈ P.powerset, if modulus S = r then feature S z else 0) : ℝ)

theorem sum_seedPart (W : ℕ) (P : Pool) (z : ℤ) (I : Finset ℕ) :
    ∑ r ∈ I, seedPart W P z r =
      pCell W z * ((∑ S ∈ P.powerset.filter (fun S => modulus S ∈ I), feature S z) : ℝ) := by
  unfold seedPart
  rw [← mul_sum,← Complex.ofReal_sum,sum_comm,sum_filter]
  simp_rw [Finset.sum_ite_eq]

theorem sum_seedPart_div (hW : 0 < W) (hP : PrimePool P) (hq : 0 < q)
    (he : q.primeFactors ∩ P = q.primeFactors \ W.primeFactors) (z : ℤ) :
    ∑ r ∈ q.divisors, seedPart W P z r = pCell (W*q) z := by
  rw [sum_seedPart,pCell_split hW hq]
  have heq : P.powerset.filter (fun S => modulus S ∈ q.divisors) =
      P.powerset.filter (fun S => modulus S ∣ q) := by
    ext S
    simp [Nat.mem_divisors,hq.ne']
  rw [heq,divisors_seed hP hq he]

theorem pool_cover {L : ℝ} (hq : 0 < q) (hL : (q:ℝ) < L) :
    q.primeFactors ∩ pool L W = q.primeFactors \ W.primeFactors := by
  ext p
  simp only [pool,mem_inter,Finset.mem_sdiff,mem_primes]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · rintro ⟨hp,hn⟩
    obtain ⟨h,hp',_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨hp,⟨(Nat.cast_le.mpr (Nat.le_of_dvd hq hp')).trans_lt hL,h⟩,hn⟩

theorem component_seedPart {L : ℝ} (hW : 0 < W) (hr : 0 < r) (hL : (r:ℝ) < L) (z : ℤ) :
    component W r z = seedPart W (pool L W) z r := by
  let f := seedPart W (pool L W) z
  let G := fun n : ℕ => ∑ j ∈ n.divisors, f j
  have hi := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := f) (g := G)).mp
    (fun _ _ => rfl) r hr
  have h' : seedPart W (pool L W) z r =
      ∑ j ∈ r.divisors, (ArithmeticFunction.moebius (r/j) : ℂ) * G j :=
    hi.symm.trans (Nat.sum_divisorsAntidiagonal'
      (fun i j => (ArithmeticFunction.moebius i : ℂ) * G j))
  rw [h',component]
  refine sum_congr rfl fun j hj => ?_
  have hd := (Nat.mem_divisors.mp hj).1
  have hj' := Nat.pos_of_dvd_of_pos hd hr
  have he := pool_cover (W := W) hj' ((Nat.cast_le.mpr (Nat.le_of_dvd hr hd)).trans_lt hL)
  exact congrArg _ (sum_seedPart_div hW (prime_pool _ _) hj' he z).symm

theorem model_seed {L : ℝ} (hW : 0 < W) (hL : (U:ℝ) < L) (z : ℤ) :
    model W U z = pCell W z * (seed (pool L W) U z : ℂ) := by
  rw [model,sum_congr rfl (fun r hr =>
    component_seedPart hW (show 0 < r from (mem_Icc.mp hr).1)
      ((Nat.cast_le.mpr (mem_Icc.mp hr).2).trans_lt hL) z),sum_seedPart]
  have h : (pool L W).powerset.filter (fun S => modulus S ∈ Icc 1 U) =
      divs (pool L W) U := by
    ext S
    simp only [mem_filter,mem_powerset,mem_Icc,mem_divs]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h =>
      ⟨h.1,modulus_pos (sub_pool (prime_pool L W) h.1),h.2⟩⟩
  rw [h]
  rfl

def restore (X U : ℕ) (z : ℤ) := seed (sift X (wheel X) 1) U z

theorem model_restore (hU : (U:ℝ) < (X:ℝ)^(1/4:ℝ)) (z : ℤ) :
    model (wheel X) U z = pCell (wheel X) z * (restore X U z : ℂ) :=
  model_seed (wheel_pos X) hU z

theorem empty_divs (P : Pool) (hU : 0 < U) : ∅ ∈ divs P U :=
  mem_divs.mpr ⟨empty_subset _,by simpa [modulus]⟩

theorem divs_one (hP : PrimePool P) : divs P 1 = {∅} := by
  have h := empty_divs P (show 0 < 1 by decide)
  ext S
  rw [mem_singleton]
  exact ⟨fun hS => card_le_one.mp (divs_card hP 1) S hS _ h,fun he => he.symm ▸ h⟩

variable {ι : Type*} [Fintype ι]

def seedProduct (P : Pool) (U : ℕ) (c : ι → ℤ) (x : ℤ) := ∏ i, seed P U (x+c i)

theorem seedProduct_batch (hP : PrimePool P) (c : ι → ℤ) :
    seedProduct P U c = batch P c (fun _ => (U,1)) := by
  ext x
  simp [seedProduct,batch,paired,seed,divs_one hP,feature]

theorem seedProduct_complete (hP : PrimePool P) (hU : 0 < U) (c : ι → ℤ) :
    |cycle (modulus P) (seedProduct P U c) - 1| ≤ premium P c - 1 := by
  have he : ideal P (fun _ : ι => (U,1)) = 1 := by
    simp [ideal,Walk.Selberg.norm,min_eq_right (show 1 ≤ U from hU),H,divs_one hP]
  have hc := Walk.Selberg.complete hP c (fun _ => (U,1))
  rw [seedProduct_batch hP]
  rwa [he,mul_one] at hc

def linearWords (hU : 0 < U) (t : ι → ↥(divs P U)) : ι → Words P U :=
  fun i => (t i,⟨∅,empty_divs P hU⟩)

theorem seedProduct_expand (P : Pool) (hU : 0 < U) (c : ι → ℤ) (x : ℤ) :
    seedProduct P U c x =
      ∑ t : ι → ↥(divs P U), word c (linearWords hU t) x := by
  have h (z : ℤ) : seed P U z = ∑ t : ↥(divs P U), feature t z := by
    rw [seed,← sum_attach _ (fun S => feature S z)]
    rfl
  unfold seedProduct
  simp_rw [h]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro t _
  simp [linearWords,word,feature]

theorem seedProduct_grid {a l r : ℤ} (hP : PrimePool P) (hU : 0 < U)
    (hW : ∀ p ∈ P, Nat.Coprime p W) (hi : (grid W a l r).Nonempty) (c : ι → ℤ) :
    |av (grid W a l r) (seedProduct P U c) - 1| ≤
      rim U (Fintype.card ι) W (grid W a l r).card + (premium P c - 1) := by
  let I := grid W a l r
  let m := Fintype.card ι
  have hx (v : ι → Words P U) :
      |av I (word c v) - cycle (modulus P) (word c v)| ≤ 2 * ((U:ℝ)^2)^m * W / I.card := by
    have hm := period_pos hP v
    rw [cycle_same (modulus_pos hP) hm (word_full c v) (word_short c v)]
    refine (grid_period hm (period_coprime hW v) (word_unit hP _ _) (word_short _ _) hi).trans ?_
    have hc : (period v:ℝ) ≤ ((U:ℝ)^2)^m := by
      rw [sq]
      exact_mod_cast period_le v
    unfold I
    gcongr
  apply (abs_sub_le _ (cycle (modulus P) (seedProduct P U c)) _).trans
  refine add_le_add ?_ (seedProduct_complete hP hU c)
  rw [show seedProduct P U c = (fun x =>
      ∑ t : ι → ↥(divs P U), word c (linearWords hU t) x) from funext (seedProduct_expand P hU c)]
  unfold cycle
  rw [av_sum,av_sum,← sum_sub_distrib]
  refine ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun t _ => hx (linearWords hU t)))).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((Nat.cast_le.mpr (divs_card hP U)).trans (le_self_pow₀ (by exact_mod_cast hU) (by decide))) _

end
end AdjacentPair.Ord
