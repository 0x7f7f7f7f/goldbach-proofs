import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.WindowDiscrepancy
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.SievePrelim

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.ShiftedSieve, revision 2e79e8c715 (Apache-2.0).

section

/-!
Every ideal quotient of cardinality at most R⁴ has a full set of
representatives of norm at most C R. A single short vector in the
kernel suffices, since all its multiples are in the kernel.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.Sieve
open Quartic3.Field Supply

private lemma nsmul_length (q : ℕ) (v : Quad) : ‖q • v‖ = (q:ℝ) * ‖v‖ := by
  simp only [Prod.norm_def,Prod.smul_fst,Prod.smul_snd]
  simp only [Int.norm_eq_abs,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast,
    mul_max_of_nonneg _ _ (Nat.cast_nonneg q)]

private lemma small_product :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : Quad, ‖prod x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  obtain ⟨C,hC,hu,hl,_⟩ := coordinates_bound
  have hc : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C^3,one_le_pow₀ hC,fun x y => ?_⟩
  apply (hl _).trans
  rw [ofQuad_mul,CMGold.emb_mul]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hc).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (hu x) (hu y) (norm_nonneg _) (by positivity)) hc).trans_eq (by ring)

private lemma short_remainder {C : ℝ} (hC : 1 ≤ C)
    (hc : ∀ x y : Quad, ‖prod x y‖ ≤ C * ‖x‖ * ‖y‖)
    {v : Quad} (hv : v ≠ 0) (x : Quad) :
    ∃ z : Quad, ‖x - prod v z‖ ≤ C * ‖v‖ := by
  let d := nval v
  have hd : 0 < d := Int.natAbs_pos.mpr (norm_ne hv)
  have hdv : (d : O) ∈ principal v := by
    simpa only [d,principal_abs] using Ideal.absNorm_mem (principal v)
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp ((principal v).mul_mem_right (ofQuad x) hdv)
  obtain ⟨y,rfl⟩ := ofQuad_onto u
  obtain ⟨r,z,hr,hy⟩ := small_lift hd y
  have he : d • (x - prod v z) = prod v r := by
    apply ofQuad_inj
    rw [← hy,map_add,map_nsmul,nsmul_eq_mul] at hu
    rw [map_nsmul,map_sub,ofQuad_mul,nsmul_eq_mul,ofQuad_mul]
    linear_combination hu
  refine ⟨z,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
  rw [← nsmul_length,he,mul_comm (d:ℝ)]
  exact (hc _ _).trans (mul_le_mul_of_nonneg_left hr
    (mul_nonneg (zero_le_one.trans hC) (norm_nonneg _)))

private lemma short_kernel {G : Type*} [AddCommGroup G] [Fintype G]
    (π : Quad →+ G) {R : ℝ} (hr : 1 ≤ R) (hs : (Fintype.card G:ℝ) ≤ R^4) :
    ∃ v : Quad, v ≠ 0 ∧ π v = 0 ∧ ‖v‖ ≤ 2 * R := by
  have hcard : (univ : Finset G).card < (box4 R).card := by
    rw [card_univ]
    suffices (Fintype.card G:ℝ) < (box4 R).card by exact_mod_cast this
    rw [box_card (zero_le_one.trans hr)]
    exact hs.trans_lt (pow_lt_pow_left₀ (by linarith [Int.lt_floor_add_one R])
      (zero_le_one.trans hr) (by decide))
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := π) (fun _ _ => mem_univ _)
  exact ⟨x-y,sub_ne_zero.mpr hne,by rw [map_sub,he,sub_self],
    (norm_sub_le x y).trans (by linarith [box_mem.mp hx,box_mem.mp hy])⟩

lemma level_mul {M : Level} {A : Finset (Ideal O)} (x y : Quad) :
    levelReduce M A (prod x y) = levelReduce M A x * levelReduce M A y := by
  apply Prod.ext
  · exact (congrArg (Ideal.Quotient.mk (modulus M)) (ofQuad_mul x y)).trans
      (map_mul _ _ _)
  · exact funext fun i => (congrArg (Ideal.Quotient.mk i.val) (ofQuad_mul x y)).trans
      (map_mul _ _ _)

lemma near_level :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : Level) (A : Finset (Ideal O)), 0 < M →
      (∀ P ∈ A, Prime P) → (∀ P ∈ A, ¬ P ∣ modulus M) →
      ∀ R : ℝ, 1 ≤ R → (idx M:ℝ) * period A ≤ R^4 →
      ∀ w, ∃ x : Quad, levelReduce M A x = w ∧ ‖x‖ ≤ C * R := by
  obtain ⟨C,hC,hc⟩ := small_product
  refine ⟨2*C,by linarith,?_⟩
  intro M A hm hp ho R hr hs w
  let _ : Finite (O ⧸ modulus M) :=
    (modulus M).finiteQuotientOfFreeOfNeBot (modulus_ne hm)
  let _ := Fintype.ofFinite (O ⧸ modulus M)
  let _ : ∀ P : A, Fintype (O ⧸ P.val) := residueFintype hp
  obtain ⟨v,hv,hve,hvb⟩ := short_kernel (levelReduce M A) hr
    (by rw [Fintype.card_prod,level_card,residue_card,Nat.cast_mul]; exact hs)
  obtain ⟨x,rfl⟩ := level_surjective hp ho w
  obtain ⟨z,hz⟩ := short_remainder hC hc hv x
  refine ⟨x - prod v z, by rw [map_sub,level_mul,hve,zero_mul,sub_zero],hz.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hvb (zero_le_one.trans hC)).trans_eq (by ring)

end Quartic3.Sieve

end
end

section

/-!
A uniform discrepancy for simultaneous ideal congruences in a real box.
The radius parameter R is any upper bound for the fourth root of the index.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.Sieve
open Quartic3.Field Supply Semi

def Window (M : Level) (Z : ℕ) (s : Finset Quad) (V E : ℝ) : Prop :=
  ∀ q : Finset (Ideal O), (∀ P ∈ q, Prime P) → (∀ P ∈ q, ¬ P ∣ modulus M) →
    period q ≤ Z * Z → ∀ w,
    |(idx M:ℝ) * period q * ((s.filter (fun x => levelReduce M q x = w)).card:ℝ) - V| ≤ E


theorem window_real {t C : ℝ} (ht : t^4 = 3) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : Level) (Z : ℕ) (W : Set Space) (Y R : ℝ),
      Border C W → 0 < M → 0 < Y → 1 ≤ R → (idx M:ℝ) * (Z:ℝ)^2 ≤ R^4 →
      K * R ≤ Y → Window M Z (lattice t W Y) (vol W * Y^4) (K*R*Y^3) := by
  obtain ⟨A,hA,hnear⟩ := near_level
  let J := ‖(equiv ht).toContinuousLinearMap‖
  have hJ : 0 ≤ J := norm_nonneg _
  let H := J*A + radius ht
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hrad := radius_pos ht
  have hH : radius ht ≤ H := le_add_of_nonneg_left (by positivity)
  have hh := hrad.trans_le hH
  let K := C*(H+H)
  refine ⟨K,by unfold K; positivity,?_⟩
  intro M Z W Y R hW hm hY hr hs hl q hp ho hq w
  let _ : Finite (O ⧸ modulus M) :=
    (modulus M).finiteQuotientOfFreeOfNeBot (modulus_ne hm)
  let _ := Fintype.ofFinite (O ⧸ modulus M)
  let _ : ∀ P : q, Fintype (O ⧸ P.val) := residueFintype hp
  have hs' : (idx M:ℝ) * period q ≤ R^4 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hs
    rw [sq]
    exact_mod_cast hq
  have hr₀ := zero_lt_one.trans_le hr
  have hn (g) : ∃ z, levelReduce M q z = g ∧ ‖emb t z‖ < H*R := by
    obtain ⟨z,hz,hz'⟩ := hnear M q hm hp ho R hr hs' g
    refine ⟨z,hz,(emb_le_norm ht z).trans_lt ?_⟩
    exact (mul_le_mul_of_nonneg_left hz' hJ).trans_lt (by unfold H; nlinarith only [mul_pos hrad hr₀])
  have hn' : radius ht ≤ H*R := hH.trans (le_mul_of_one_le_right hh.le hr)
  have he : C*(H*R+H*R) = K*R := by unfold K; ring
  have hw := hW.approximation ht hY hn' (he.le.trans hl) (levelReduce M q) hn w
  rw [Fintype.card_prod,level_card,residue_card,Nat.cast_mul,he] at hw
  convert hw using 1
  congr 5
  ext
  simp

end Quartic3.Sieve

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
namespace Quartic3.Sieve
open Quartic3.Field Supply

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

private lemma liftAtom_apply (q : Finset (Ideal O)) (x : Quad) :
    liftAtom q (reduce q x) = ramValue q (ofQuad x) := by
  rw [ramValue,← prod_attach]
  refine prod_congr rfl fun i _ => ?_
  change ((if Ideal.Quotient.mk i.val (ofQuad x) = 0 then (i.val.absNorm:ℝ) else 0) - 1) = _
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

variable {M : Level} {Z : ℕ} {s : Finset Quad} {V E : ℝ}

def cellPoints (s : Finset Quad) (r : Residue.Ring M) :=
  s.filter fun x => Residue.res M x = r

theorem Window.ram_estimate (hw : Window M Z s V E) (he : 0 ≤ E) (r : Residue.Ring M)
    (q : Finset (Ideal O)) (hp : ∀ P ∈ q, Prime P) (ho : ∀ P ∈ q, ¬ P ∣ modulus M)
    (hq : period q ≤ Z*Z) :
    |(idx M:ℝ) * (∑ x ∈ cellPoints s r, ramValue q (ofQuad x)) -
      V * (if q = ∅ then 1 else 0)| ≤ E * 2^q.card := by
  let _ : ∀ P : q, Fintype (O ⧸ P.val) := residueFintype hp
  let u (g) := (cellPoints s r).filter fun x => reduce q x = g
  have hb (g) : |(idx M:ℝ) * period q * ((u g).card:ℝ) - V| ≤ E := by
    convert hw q hp ho hq (r,g) using 1
    congr 5
    ext x
    simp only [u,cellPoints,mem_filter,and_assoc]
    exact and_congr_right' (Prod.mk.injEq _ _ _ _).symm.to_iff
  have heq : (∑ x ∈ cellPoints s r, ramValue q (ofQuad x)) =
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
  have hsum : (period q:ℝ) * ((idx M:ℝ) * (∑ g, ((u g).card:ℝ)*liftAtom q g) -
      V * (if q = ∅ then 1 else 0)) =
      ∑ g, ((idx M:ℝ) * period q * ((u g).card:ℝ) - V) * liftAtom q g := by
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

end Quartic3.Sieve

end
end
