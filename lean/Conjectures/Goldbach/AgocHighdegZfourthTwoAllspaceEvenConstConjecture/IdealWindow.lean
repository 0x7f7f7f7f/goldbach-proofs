import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Covers
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.FourGeometry
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.PrimeOrbits

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from ShiftedSieve in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
Every ideal quotient of cardinality at most R⁴ has a full set of
representatives of norm at most C R. A single short vector in the
kernel suffices, since all its multiples are in the kernel.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Sieve
open Qrt2.Field Supply


def classOf (M : Ideal O) : Triple →+ O ⧸ M :=
  (Ideal.Quotient.mk M).toAddMonoidHom.comp ofTriple

lemma joint_card (M : Ideal O) [Fintype (O ⧸ M)] : Fintype.card (O ⧸ M) = M.absNorm := by
  rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]

def jointMap (M : Ideal O) (A : Finset (Ideal O)) :
    Triple →+ (O ⧸ M) × Residues A :=
  ((Ideal.Quotient.mk M).toAddMonoidHom.comp ofTriple).prod (reduce A)

lemma joint_surjective {M : Ideal O} {A : Finset (Ideal O)}
    (hp : ∀ P ∈ A, Prime P) (ho : ∀ P ∈ A, ¬P ∣ M) :
    Function.Surjective (jointMap M A) := by
  intro v
  let J : Option A → Ideal O
    | none => M
    | some P => P.val
  have hc : Pairwise (Function.onFun IsCoprime J) := by
    intro i j hne
    cases i <;> cases j
    · exact (hne rfl).elim
    · rename_i P
      exact (coprime_of_not_dvd (hp P P.property) (ho P P.property)).symm
    · rename_i P
      exact coprime_of_not_dvd (hp P P.property) (ho P P.property)
    · rename_i P Q
      exact prime_coprime (hp P P.property) (hp Q Q.property)
        (fun he => hne (congrArg some (Subtype.ext he)))
  let w : (i : Option A) → O ⧸ J i
    | none => v.1
    | some P => v.2 P
  obtain ⟨x,hx⟩ := Ideal.pi_quotient_surjective hc w
  obtain ⟨y,rfl⟩ := ofTriple_onto x
  exact ⟨y,Prod.ext (hx none) (funext fun P => hx (some P))⟩

private lemma nsmul_length (q : ℕ) (v : Triple) : ‖q • v‖ = (q:ℝ) * ‖v‖ := by
  simp only [Prod.norm_def,Prod.smul_fst,Prod.smul_snd]
  simp only [Int.norm_eq_abs,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast,
    mul_max_of_nonneg _ _ (Nat.cast_nonneg q)]

private lemma small_product :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : Triple, ‖prod x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  obtain ⟨C,hC,hu,hl,_⟩ := coordinates_bound
  have hc : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C^3,one_le_pow₀ hC,fun x y => ?_⟩
  apply (hl _).trans
  rw [ofTriple_mul,CMGold.emb_mul]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hc).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (hu x) (hu y) (norm_nonneg _) (by positivity)) hc).trans_eq (by ring)

private lemma short_remainder {C : ℝ} (hC : 1 ≤ C)
    (hc : ∀ x y : Triple, ‖prod x y‖ ≤ C * ‖x‖ * ‖y‖)
    {v : Triple} (hv : v ≠ 0) (x : Triple) :
    ∃ z : Triple, ‖x - prod v z‖ ≤ C * ‖v‖ := by
  let d := nval v
  have hd : 0 < d := Int.natAbs_pos.mpr (norm_ne hv)
  have hdv : (d : O) ∈ principal v := by
    simpa only [d,principal_abs] using Ideal.absNorm_mem (principal v)
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp ((principal v).mul_mem_right (ofTriple x) hdv)
  obtain ⟨y,rfl⟩ := ofTriple_onto u
  obtain ⟨r,z,hr,hy⟩ := small_lift hd y
  have he : d • (x - prod v z) = prod v r := by
    apply ofTriple_inj
    rw [← hy,map_add,map_nsmul,nsmul_eq_mul] at hu
    rw [map_nsmul,map_sub,ofTriple_mul,nsmul_eq_mul,ofTriple_mul]
    linear_combination hu
  refine ⟨z,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
  rw [← nsmul_length,he,mul_comm (d:ℝ)]
  exact (hc _ _).trans (mul_le_mul_of_nonneg_left hr
    (mul_nonneg (zero_le_one.trans hC) (norm_nonneg _)))

private lemma short_kernel {G : Type*} [AddCommGroup G] [Fintype G]
    (π : Triple →+ G) {R : ℝ} (hr : 1 ≤ R) (hs : (Fintype.card G:ℝ) ≤ R^4) :
    ∃ v : Triple, v ≠ 0 ∧ π v = 0 ∧ ‖v‖ ≤ 2 * R := by
  have hcard : (univ : Finset G).card < (box3 R).card := by
    rw [card_univ]
    suffices (Fintype.card G:ℝ) < (box3 R).card by exact_mod_cast this
    rw [box_card (zero_le_one.trans hr)]
    exact hs.trans_lt (pow_lt_pow_left₀ (by linarith [Int.lt_floor_add_one R])
      (zero_le_one.trans hr) (by decide))
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := π) (fun _ _ => mem_univ _)
  exact ⟨x-y,sub_ne_zero.mpr hne,by rw [map_sub,he,sub_self],
    (norm_sub_le x y).trans (by linarith [box_mem.mp hx,box_mem.mp hy])⟩

lemma joint_mul {M : Ideal O} {A : Finset (Ideal O)} (x y : Triple) :
    jointMap M A (prod x y) = jointMap M A x * jointMap M A y := by
  apply Prod.ext
  · exact (congrArg (Ideal.Quotient.mk M) (ofTriple_mul x y)).trans
      (map_mul _ _ _)
  · exact funext fun i => (congrArg (Ideal.Quotient.mk i.val) (ofTriple_mul x y)).trans
      (map_mul _ _ _)

lemma near_level :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : Ideal O) (A : Finset (Ideal O)), M ≠ ⊥ →
      (∀ P ∈ A, Prime P) → (∀ P ∈ A, ¬ P ∣ M) →
      ∀ R : ℝ, 1 ≤ R → (M.absNorm:ℝ) * period A ≤ R^4 →
      ∀ w, ∃ x : Triple, jointMap M A x = w ∧ ‖x‖ ≤ C * R := by
  obtain ⟨C,hC,hc⟩ := small_product
  refine ⟨2*C,by linarith,?_⟩
  intro M A hm hp ho R hr hs w
  let _ : Finite (O ⧸ M) :=
    M.finiteQuotientOfFreeOfNeBot hm
  let _ := Fintype.ofFinite (O ⧸ M)
  let _ : ∀ P : A, Fintype (O ⧸ P.val) := residueFintype hp
  obtain ⟨v,hv,hve,hvb⟩ := short_kernel (jointMap M A) hr
    (by rw [Fintype.card_prod,joint_card,residue_card,Nat.cast_mul]; exact hs)
  obtain ⟨x,rfl⟩ := joint_surjective hp ho w
  obtain ⟨z,hz⟩ := short_remainder hC hc hv x
  refine ⟨x - prod v z, by rw [map_sub,joint_mul,hve,zero_mul,sub_zero],hz.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hvb (zero_le_one.trans hC)).trans_eq (by ring)

end Qrt2.Sieve

end
end

section

/-!
A uniform discrepancy for simultaneous ideal congruences in a logarithmic cell.
The radius parameter R is any upper bound for the fourth root of the index.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Sieve
open Qrt2.Field Supply

def Window (M : Ideal O) (Z : ℕ) (s : Finset Triple) (V E : ℝ) : Prop :=
  ∀ q : Finset (Ideal O), (∀ P ∈ q, Prime P) → (∀ P ∈ q, ¬ P ∣ M) →
    period q ≤ Z * Z → ∀ w,
    |(M.absNorm:ℝ) * period q * ((s.filter (fun x => jointMap M q x = w)).card:ℝ) - V| ≤ E

lemma translate_card {G : Type*} [AddCommGroup G] [Fintype G]
    (π : Triple →+ G) (s u : Finset Triple)
    (ht : ∀ g, ∃ z, π z = g ∧ ∀ x ∈ s, x+z ∈ u) (w : G) :
    Fintype.card G * (s.filter fun x => π x = w).card ≤ u.card ∧
    s.card ≤ Fintype.card G * (u.filter fun x => π x = w).card := by
  have hb (v w : G) :
      (s.filter fun x => π x = v).card ≤ (u.filter fun x => π x = w).card := by
    obtain ⟨z,hz,hs⟩ := ht (w-v)
    refine card_le_card_of_injOn (fun x => x+z) ?_ (add_left_injective z).injOn
    intro x hx
    obtain ⟨hxs,hxv⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs x hxs, by rw [map_add,hxv,hz,add_sub_cancel]⟩
  constructor
  · have he := card_eq_sum_card_fiberwise (s:=u) (t:=univ) (f:=π) (fun _ _ => mem_univ _)
    rw [he]
    simpa only [sum_const,card_univ,smul_eq_mul] using
      sum_le_sum (s:=univ) (fun v _ => hb w v)
  have he := card_eq_sum_card_fiberwise (s:=s) (t:=univ) (f:=π) (fun _ _ => mem_univ _)
  rw [he]
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s:=univ) (fun v _ => hb v w)

end Qrt2.Sieve

end
end

section

/-!
Total variation of the Ramanujan factors is at most 2 per prime.
This keeps the loss in the short box estimate below any positive power.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Sieve
open Qrt2.Field Supply

private def localRam (p : Ideal O) (u : O ⧸ p) : ℝ :=
  (if u=0 then (p.absNorm:ℝ) else 0)-1

private lemma localRam_sum (p : Ideal O) [Fintype (O ⧸ p)] :
    ∑ u, localRam p u = 0 := by
  simp [localRam,sum_sub_distrib,← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard]

private lemma localRam_abs (p : Ideal O) [Fintype (O ⧸ p)] :
    (∑ u, |localRam p u|) ≤ 2*(p.absNorm:ℝ) := by
  refine (sum_le_sum fun u _ => abs_sub (if u=0 then (p.absNorm:ℝ) else 0) (1:ℝ)).trans ?_
  simp [sum_add_distrib,← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard,two_mul,
    apply_ite abs]

private def liftAtom (q : Finset (Ideal O)) (g : Residues q) : ℝ :=
  ∏ i : q, localRam i.val (g i)

private lemma liftAtom_apply (q : Finset (Ideal O)) (x : Triple) :
    liftAtom q (reduce q x) = ramValue q (ofTriple x) := by
  rw [ramValue,← prod_attach]
  refine prod_congr rfl fun i _ => ?_
  change ((if Ideal.Quotient.mk i.val (ofTriple x) = 0 then (i.val.absNorm:ℝ) else 0) - 1) = _
  simp only [Ideal.Quotient.eq_zero_iff_mem]

private lemma liftAtom_sum (q : Finset (Ideal O)) [∀ P : q, Fintype (O ⧸ P.val)] :
    ∑ g, liftAtom q g = (period q:ℝ) * (if q = ∅ then 1 else 0) := by
  rw [show (∑ g, liftAtom q g) = ∏ i : q, ∑ u, localRam i.val u from
    (Fintype.prod_sum (fun i : q => localRam i.val)).symm]
  by_cases he : q=∅
  · subst q
    simp [period]
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr he
  rw [ite_eq_right he,mul_zero]
  exact prod_eq_zero (mem_univ (⟨p,hp⟩ : q)) (localRam_sum (⟨p,hp⟩ : q).val)

private lemma liftAtom_abs (q : Finset (Ideal O)) [∀ P : q, Fintype (O ⧸ P.val)] :
    (∑ g, |liftAtom q g|) ≤ 2^q.card * (period q:ℝ) := by
  simp only [liftAtom,abs_prod]
  rw [← Fintype.prod_sum (fun i : q => fun u => |localRam i.val u|)]
  refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    (fun i _ => localRam_abs i.val)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,period,Nat.cast_prod]
  exact congrArg (_ * ·) (prod_coe_sort q (fun p => (p.absNorm:ℝ)))

variable {M : Ideal O} {Z : ℕ} {s : Finset Triple} {V E : ℝ}

def cellPoints (s : Finset Triple) (r : (O ⧸ M)) :=
  s.filter fun x => classOf M x = r

theorem Window.ram_estimate (hw : Window M Z s V E) (he : 0 ≤ E) (r : (O ⧸ M))
    (q : Finset (Ideal O)) (hp : ∀ P ∈ q, Prime P) (ho : ∀ P ∈ q, ¬ P ∣ M)
    (hq : period q ≤ Z*Z) :
    |(M.absNorm:ℝ) * (∑ x ∈ cellPoints s r, ramValue q (ofTriple x)) -
      V * (if q = ∅ then 1 else 0)| ≤ E * 2^q.card := by
  let _ : ∀ P : q, Fintype (O ⧸ P.val) := residueFintype hp
  let u (g) := (cellPoints s r).filter fun x => reduce q x = g
  have hb (g) : |(M.absNorm:ℝ) * period q * ((u g).card:ℝ) - V| ≤ E := by
    convert hw q hp ho hq (r,g) using 1
    congr 5
    ext x
    simp only [u,cellPoints,mem_filter,and_assoc]
    exact and_congr_right' (Prod.mk.injEq _ _ _ _).symm.to_iff
  have heq : (∑ x ∈ cellPoints s r, ramValue q (ofTriple x)) =
      ∑ g, ((u g).card:ℝ) * liftAtom q g := by
    rw [← sum_fiberwise (cellPoints s r) (reduce q)]
    refine sum_congr rfl fun g _ => ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => (liftAtom_apply q x).symm.trans
      (congrArg (liftAtom q) (mem_filter.mp hx).2)
  have hnorm : 0 < (period q:ℝ) := by exact_mod_cast period_pos hp
  rw [heq]
  apply le_of_mul_le_mul_left _ hnorm
  rw [← abs_of_pos hnorm, ← abs_mul,abs_of_pos hnorm]
  have hsum : (period q:ℝ) * ((M.absNorm:ℝ) * (∑ g, ((u g).card:ℝ)*liftAtom q g) -
      V * (if q = ∅ then 1 else 0)) =
      ∑ g, ((M.absNorm:ℝ) * period q * ((u g).card:ℝ) - V) * liftAtom q g := by
    simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    rw [liftAtom_sum]
    ring
  rw [hsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun g _ => ?_).trans
    (le_trans (le_of_eq (mul_sum _ _ _).symm)
      ((mul_le_mul_of_nonneg_left (liftAtom_abs q) he).trans_eq (by ring)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb g) (abs_nonneg _)

end Qrt2.Sieve

end
end

section

/-! Selberg's square on a window with a uniform index-weighted discrepancy. -/
open Finset NumberField Real Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Sieve
open Qrt2.Field Supply Orders

variable {M : Ideal O} {Z : ℕ} {s : Finset Triple} {V E : ℝ}

private lemma pack_total (A : Finset (Ideal O)) (Z : ℕ) :
    (∑ q ∈ selPack A Z, (6:ℝ)^q.card / period q) ≤ ∏ P ∈ A, (1 + 6/(P.absNorm:ℝ)) := by
  rw [prod_one_add]
  simp only [prod_div_distrib,prod_const,period,Nat.cast_prod]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

private def weightCost (A : Finset (Ideal O)) : ℝ :=
  (∏ P ∈ A, (1 + 3/(P.absNorm:ℝ))) * ∏ P ∈ A, (1 + 6/(P.absNorm:ℝ))

private lemma coeff_total {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) (hz : 1 ≤ Z) :
    (∑ q ∈ selPack A (Z*Z), |ramCoeff A Z Z q| * 2^q.card) ≤ weightCost A := by
  let B := ∏ P ∈ A, (1 + 3/(P.absNorm:ℝ))
  have hB : 0 ≤ B := prod_nonneg fun _ _ => by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pack_total A (Z*Z)) hB)
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  refine (mul_le_mul_of_nonneg_right (ramCoeff_bound hp hz hz (pack_mem.mp hq).1)
    (by positivity : 0 ≤ (2:ℝ)^q.card)).trans_eq ?_
  rw [show (6:ℝ) = 3*2 by norm_num,mul_pow]
  ring

private lemma sum_weight {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (r : (O ⧸ M)) (Z : ℕ) :
    (∑ x ∈ cellPoints s r, selWeight A Z (hitPrimes A (ofTriple x)) ^ 2) =
      ∑ q ∈ selPack A (Z*Z), ramCoeff A Z Z q * ∑ x ∈ cellPoints s r, ramValue q (ofTriple x) := by
  simp only [sq,selWeight_expansion hp]
  rw [sum_comm]
  exact sum_congr rfl fun q hq => by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => congrArg (_ * ·) (ram_hit (pack_mem.mp hq).1 _)

private lemma Window.weight_bound (hw : Window M Z s V E) (he : 0 ≤ E) (r : (O ⧸ M))
    (hz : 1 ≤ Z) {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (ho : ∀ P ∈ A, ¬ P ∣ M) :
    (M.absNorm:ℝ) * (∑ x ∈ cellPoints s r, selWeight A Z (hitPrimes A (ofTriple x)) ^ 2) ≤
      V * selCov A Z Z + E * weightCost A := by
  have h₀ : ∅ ∈ selPack A (Z*Z) := pack_mem.mpr
    ⟨empty_subset _,by simpa [period] using Nat.mul_le_mul hz hz⟩
  have hmain : V * selCov A Z Z =
      ∑ q ∈ selPack A (Z*Z), ramCoeff A Z Z q * (V * if q = ∅ then 1 else 0) := by
    rw [sum_eq_single_of_mem ∅ h₀ (by intros; simp_all only [ite_false,mul_zero])]
    rw [ite_eq_left rfl,mul_one,ramCoeff_empty hp,mul_comm]
  rw [sum_weight hp,← sub_le_iff_le_add',hmain,mul_sum,← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (coeff_total hp hz) he)
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hs,hz'⟩ := pack_mem.mp hq
  have hb := hw.ram_estimate he r q (fun p h => hp p (hs h)) (fun p h => ho p (hs h)) hz'
  rw [mul_left_comm,← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_left_comm E]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

private lemma Window.count_bound (hw : Window M Z s V E) (he : 0 ≤ E) (r : (O ⧸ M))
    (hz : 1 ≤ Z) {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (ho : ∀ P ∈ A, ¬ P ∣ M) (P : Finset Triple)
    (hP : ∀ x ∈ P, x ∈ s ∧ classOf M x = r ∧ good x ∧ Z < nval x) :
    (M.absNorm:ℝ) * P.card ≤ V * selCov A Z Z + E * weightCost A := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hw.weight_bound he r hz hp ho)
  have hs : P ⊆ cellPoints s r := fun x hx =>
    mem_filter.mpr ⟨(hP x hx).1,(hP x hx).2.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)
  rw [show (P.card:ℝ) = ∑ _ ∈ P, (1:ℝ) by simp]
  exact sum_le_sum fun x hx => by
    rw [selWeight_large hp hz (hP x hx).2.2.1 (hP x hx).2.2.2,one_pow]


private lemma prime_cost {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Z : ℕ in atTop, ∀ A : Finset (Ideal O),
      (∀ P ∈ A, Prime P) → (∀ P ∈ A, P.absNorm ≤ Z) →
      weightCost A * (c * log Z) ≤ B * (Z:ℝ)^(0.000003:ℝ) := by
  have hδ : 0 < (0.000001:ℝ) := by norm_num
  obtain ⟨B,hB,h₁⟩ := singular_power_bound (by norm_num : (0:ℝ) ≤ 3) hδ
  obtain ⟨D,hD,h₂⟩ := singular_power_bound (by norm_num : (0:ℝ) ≤ 6) hδ
  refine ⟨B*D,by positivity,?_⟩
  have hlim : ∀ᶠ x : ℝ in atTop, c * log x ≤ x^(0.000001:ℝ) := by
    filter_upwards [((isLittleO_log_rpow_atTop hδ).const_mul_left c).bound zero_lt_one,
      eventually_gt_atTop (0:ℝ)] with x hx hx'
    change ‖c * log x‖ ≤ 1 * ‖x^(0.000001:ℝ)‖ at hx
    rw [one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ x^(0.000001:ℝ)),Real.norm_eq_abs] at hx
    exact (le_abs_self _).trans hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlim,eventually_ge_atTop 1] with Z hl hz
  intro A hp hA
  have hz' : 1 ≤ (Z:ℝ) := by exact_mod_cast hz
  have hZ := zero_lt_one.trans_le hz'
  have hA' (P) (hP : P ∈ A) : (P.absNorm:ℝ) ≤ Z := by exact_mod_cast hA P hP
  have hcost := mul_le_mul (h₁ Z hz' A hp hA') (h₂ Z hz' A hp hA')
    (prod_nonneg fun _ _ => by positivity) (by positivity)
  refine (mul_le_mul hcost hl (mul_nonneg hc.le (log_nonneg hz')) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, mul_assoc (B*D),← rpow_add hZ,← rpow_add hZ]
  norm_num

private lemma main_error {m p a d c u v e g b : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hm : m * d = p) (hc : 0 ≤ c) (hv : 0 ≤ v) (he : 0 ≤ e) (hg : 0 ≤ g)
    (hcov : d * c * u ≤ 1) (hcost : g * c ≤ b) (hbound : m * a ≤ v * u + e * g) :
    a * p * c ≤ v + e * b := by
  calc
    _ = m * a * (d*c) := by rw [← hm]; ring
    _ ≤ (v*u + e*g) * (d*c) := mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = v * (d*c*u) + e * (d*(g*c)) := by ring
    _ ≤ v + e * b := add_le_add (mul_le_of_le_one_right hv hcov)
      (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) hd').trans hcost) he)


def sievePhi (M : Ideal O) : ℝ := M.absNorm * primeDensity (idealPrimeFactors M)

lemma factor_prime {M I : Ideal O} (hm : M ≠ ⊥) (h : I ∈ idealPrimeFactors M) : Prime I := by
  obtain ⟨hp,hl⟩ := (mem_idealPrimeFactors hm).mp h
  have h₀ : I ≠ ⊥ := fun he => hm (le_bot_iff.mp (he ▸ hl))
  exact Ideal.prime_of_isPrime h₀ hp

lemma sievePhi_main {m : ℕ} (hm : 0 < m) : sievePhi (modulus m) = (phiK m : ℝ) := by
  have hφ : (phiK m:ℝ) / (Supply.period m:ℝ) = primeDensity (Orders.primesAbove m) := Covers.phi_product hm
  have hp : (Supply.period m:ℝ) ≠ 0 := by exact_mod_cast (Supply.period_pos hm).ne'
  exact (mul_div_cancel₀ _ hp).symm.trans (congrArg (fun a => (Supply.period m:ℝ)*a) hφ) |>.symm

theorem window_sieve :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Z : ℕ in atTop, ∀ M : Ideal O, M ≠ ⊥ →
      ∀ (s : Finset Triple) (V E : ℝ), 0 ≤ V → 0 ≤ E → Window M Z s V E →
      ∀ (r : (O ⧸ M)) (P : Finset Triple),
      (∀ x ∈ P, x ∈ s ∧ classOf M x = r ∧ good x ∧ Z < nval x) →
      (P.card:ℝ) * sievePhi M * (0.999999 * dedekindZeta_residue K * log Z) ≤
        V + E * (B * (Z:ℝ)^(0.000003:ℝ)) := by
  have hk := dedekindZeta_residue_pos K
  have hc : 0 < 0.999999 * dedekindZeta_residue K := by positivity
  obtain ⟨B,hB,hcost⟩ := prime_cost hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hcost,selCov_bound hc (by linarith),eventually_ge_atTop 1] with Z hb hcov hz
  intro M hm s V E hv he hw r P hP
  let A := (idealBall K Z).filter fun p => Prime p ∧ p ∉ idealPrimeFactors M
  have hp (p) (h : p ∈ A) : Prime p := (mem_filter.mp h).2.1
  have ho (p) (h : p ∈ A) : ¬ p ∣ M := by
    intro hh
    apply (mem_filter.mp h).2.2
    exact (mem_idealPrimeFactors hm).mpr
      ⟨Ideal.isPrime_of_prime (hp _ h),Ideal.dvd_iff_le.mp hh⟩
  have hf (p) (h : p ∈ idealPrimeFactors M) : Prime p := factor_prime hm h
  have hh := hcov A (idealPrimeFactors M) hp hf
    (disjoint_left.mpr fun _ ha hb => (mem_filter.mp hb).2.2 ha)
    fun p hpn hn => or_iff_not_imp_left.mpr fun hn' =>
      mem_filter.mpr ⟨mem_idealBall.mpr ⟨hpn.ne_zero,hn⟩,hpn,hn'⟩
  have ht := hb A hp fun p h => (mem_idealBall.mp (mem_filter.mp h).1).2
  refine main_error (primeDensity_pos hf).le (primeDensity_le_one hf) ?_
    (mul_nonneg hc.le (log_nonneg (show 1 ≤ (Z:ℝ) by exact_mod_cast hz))) hv he
    (by
      unfold weightCost
      exact mul_nonneg (prod_nonneg fun _ _ => by positivity)
        (prod_nonneg fun _ _ => by positivity))
    hh ht (hw.count_bound he r hz hp ho P hP)
  rfl

end Qrt2.Sieve

end
end
