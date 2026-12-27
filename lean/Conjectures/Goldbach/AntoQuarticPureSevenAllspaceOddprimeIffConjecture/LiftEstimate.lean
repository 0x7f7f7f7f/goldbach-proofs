import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.FieldSupply
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.SievePrelim
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.UnitPrimes
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.BoxControl
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Separation
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.UpperMoments
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.BandsReal
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.BoxAnchor

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for the pure quartic field of radicand seven from the Goldbach mini-fleet
-- AgocHighdegZfourthTwoAllspaceEvenConstConjecture development.
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-!
The map between two ideal levels and the finite set of unit lifts.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Semi
open Quartic7.Field Supply

variable {M D : Level}

lemma modulus_mono (h : M ∣ D) : modulus D ≤ modulus M := Ideal.dvd_iff_le.mp h

lemma level_of_dvd (h : M ∣ D) (hd : 0 < D) : 0 < M :=
  lt_of_lt_of_le hd (Ideal.dvd_iff_le.mp h)

def down (h : M ∣ D) : Residue.Ring D →+* Residue.Ring M :=
  Ideal.Quotient.factor (modulus_mono h)

theorem down_res (h : M ∣ D) (x : Quad) :
    down h (Residue.res D x) = Residue.res M x :=
  Ideal.Quotient.factor_mk (modulus_mono h) (ofQuad x)

theorem down_surjective (h : M ∣ D) : Function.Surjective (down h) := by
  intro x
  obtain ⟨y, rfl⟩ := Residue.res_onto M x
  exact ⟨_,down_res h y⟩

variable [Fintype (Residue.Ring D)]

def lifts (h : M ∣ D) (x : Residue.Ring M) : Finset (Residue.Ring D) :=
  univ.filter fun y => down h y = x ∧ IsUnit y

theorem mem_lifts {h : M ∣ D} {x : Residue.Ring M} {y : Residue.Ring D} :
    y ∈ lifts h x ↔ down h y = x ∧ IsUnit y := by simp [lifts]

theorem mul_mem_lifts {h : M ∣ D} {x y : Residue.Ring M} {a b : Residue.Ring D}
    (ha : a ∈ lifts h x) (hb : b ∈ lifts h y) : a*b ∈ lifts h (x*y) := by
  obtain ⟨h₁,h₂⟩ := mem_lifts.mp ha
  obtain ⟨h₃,h₄⟩ := mem_lifts.mp hb
  exact mem_lifts.mpr ⟨by rw [map_mul,h₁,h₃], h₂.mul h₄⟩

theorem mul_lifts_bijective {h : M ∣ D} {x : Residue.Ring M} {a : Residue.Ring D}
    (ha : a ∈ lifts h x) (y : Residue.Ring M) :
    Set.BijOn (a * ·) ↑(lifts h y) ↑(lifts h (x*y)) := by
  obtain ⟨h₁,h₂⟩ := mem_lifts.mp ha
  refine ⟨fun _ hb => mul_mem_lifts ha hb, h₂.mul_right_injective.injOn, ?_⟩
  intro b hb
  obtain ⟨h₃,h₄⟩ := mem_lifts.mp hb
  let a' := (↑h₂.unit⁻¹ : Residue.Ring D)
  have h₅ : a * a' = 1 := h₂.unit.val_inv
  refine ⟨a' * b, mem_lifts.mpr ⟨?_, (h₂.unit⁻¹).isUnit.mul h₄⟩, ?_⟩
  · apply (h₂.map (down h)).mul_right_injective
    change down h a * down h (a' * b) = down h a * y
    rw [← map_mul,← mul_assoc,h₅,one_mul,h₃,h₁]
  · change a * (a' * b) = b
    rw [← mul_assoc,h₅,one_mul]

end Quartic7.Semi

end
end

section

/-!
The extra prime factors at a finer ideal level, and the number of unit
lifts obeying one translated unit condition. Higher powers at old primes
do not affect the density.
-/

open Finset NumberField
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Semi
open Quartic7.Field Supply Orders Covers
open Sieve (primeDensity Residues)

variable {M D : Level} {x : Residue.Ring M}

def extra (M D : Level) := primesAbove D \ primesAbove M

lemma extra_prime (hd : 0 < D) (M : Level) {I : Ideal O} (hi : I ∈ extra M D) : Prime I :=
  above_prime hd (mem_sdiff.mp hi).1

lemma extra_outside (hd : 0 < D) (hm : 0 < M) {I : Ideal O} (hi : I ∈ extra M D) :
    ¬I ∣ modulus M := by
  intro h
  exact (mem_sdiff.mp hi).2 ((mem_primesAbove hm).mpr
    ⟨Ideal.isPrime_of_prime (extra_prime hd M hi),
      (Ideal.dvd_iff_le.mp h)⟩)

lemma above_subset (hd : 0 < D) (h : M ∣ D) : primesAbove M ⊆ primesAbove D := by
  have hm := level_of_dvd h hd
  have hdidx := idx_pos hd
  have hmidx := idx_pos hm
  intro I hi
  refine (mem_primesAbove hd).mpr ⟨((mem_primesAbove hm).mp hi).1,?_⟩
  exact ((modulus_mono h).trans (above_le hm hi))

lemma phi_extra (hd : 0 < D) (h : M ∣ D) :
    (phiK D : ℝ) / (idx D:ℝ) =
      primeDensity (extra M D) * ((phiK M:ℝ)/(idx M:ℝ)) := by
  rw [phi_product hd, phi_product (level_of_dvd h hd)]
  exact (prod_sdiff (above_subset hd h)).symm

def levels (h : M ∣ D) : Residue.Ring D →+ Residue.Ring M × Residues (extra M D) :=
  (down h).toAddMonoidHom.prod (AddMonoidHom.pi fun I => project D I.val)

lemma levels_onto (hd : 0 < D) (h : M ∣ D) : Function.Surjective (levels h) := by
  intro r
  have hm := level_of_dvd h hd
  have hdidx := idx_pos hd
  have hmidx := idx_pos hm
  obtain ⟨v,hv⟩ := Sieve.level_surjective
    (fun _ hi => extra_prime hd M hi) (fun _ hi => extra_outside hd hm hi) r
  refine ⟨Residue.res D v, Prod.ext ?_ ?_⟩
  · exact (down_res h v).trans (congrArg Prod.fst hv)
  funext I
  exact (project_mk hd (mem_sdiff.mp I.property).1 (ofQuad v)).trans
    (congrFun (congrArg Prod.snd hv) I)

lemma extra_unit_iff (hd : 0 < D) (h : M ∣ D) (r : Residue.Ring D)
    (hr : IsUnit (down h r)) :
    IsUnit r ↔ ∀ I : ↥(extra M D), project D I.val r ≠ 0 := by
  have hm := level_of_dvd h hd
  have hdidx := idx_pos hd
  have hmidx := idx_pos hm
  rw [unit_iff hd]
  refine ⟨fun hl I => hl _ (mem_sdiff.mp I.property).1, ?_⟩
  intro hl I hi
  by_cases him : I ∈ primesAbove M
  · have he : project D I r = project M I (down h r) := by
      obtain ⟨v,rfl⟩ := Residue.res_onto D r
      rw [down_res]
      exact (project_mk hd hi (ofQuad v)).trans (project_mk hm him (ofQuad v)).symm
    rw [he]
    exact (unit_iff hm _).mp hr _ him
  exact hl ⟨I,mem_sdiff.mpr ⟨hi,him⟩⟩

def extraCost (D : Level) (s : Residue.Ring D) (I : Ideal O) : ℝ :=
  if project D I s = 0 then 1 - 1/(I.absNorm:ℝ) else 1 - 2/(I.absNorm:ℝ)

lemma extra_cost_mean (D : Level) (s : Residue.Ring D) (I : Ideal O) [Fintype (O ⧸ I)] :
    (𝔼 v : O ⧸ I, hit (v ≠ 0 ∧ v + project D I s ≠ 0)) = extraCost D s I := by
  let b : Fin 2 → O ⧸ I := ![0,project D I s]
  have he (v : O ⧸ I) : (∀ i, v + b i ≠ 0) ↔ v ≠ 0 ∧ v + project D I s ≠ 0 := by
    simp [Fin.forall_fin_two,b]
  have hm := avoid_mean b
  simp only [he,quotient_norm] at hm
  rw [hm,extraCost]
  split
  next hs =>
    have hr : Set.range b = {0} := by
      have hz : b = 0 := by
        funext i
        fin_cases i <;> simp [b,hs]
      simp [hz]
    rw [excluded,hr]
    simp
  next hs =>
    have hi : Function.Injective b := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [b,hs,Ne.symm hs]
    rw [excluded_eq hi]
    simp

variable [Fintype (Residue.Ring D)]

theorem overlap_exact (hd : 0 < D) (h : M ∣ D) (hx : IsUnit x)
    {s : Residue.Ring D} (hs : down h s = 0) :
    (𝔼 y : Residue.Ring D, hit (y ∈ lifts h x ∧ y+s ∈ lifts h x)) =
      (∏ I ∈ extra M D, extraCost D s I) / (idx M:ℝ) := by
  let _ : NeZero M := ⟨(level_of_dvd h hd).ne'⟩
  let _ := Residue.finite M
  let _ := Fintype.ofFinite (Residue.Ring M)
  let _ : ∀ I : ↥(extra M D), Fintype (O ⧸ I.val) :=
    Sieve.residueFintype fun _ hi => extra_prime hd M hi
  let f := fun (I : ↥(extra M D)) (v : O ⧸ I.val) => hit (v ≠ 0 ∧ v + project D I.val s ≠ 0)
  let g := fun z : Residue.Ring M × Residues (extra M D) =>
    hit (z.1 = x) * ∏ I, f I (z.2 I)
  have hg (y : Residue.Ring D) :
      hit (y ∈ lifts h x ∧ y+s ∈ lifts h x) = g (levels h y) := by
    change _ = hit (down h y = x) * ∏ I : ↥(extra M D), f I (project D I.val y)
    by_cases hy : down h y = x
    · have hy' : down h (y+s) = x := by rw [map_add,hy,hs,add_zero]
      rw [hit_yes hy,one_mul,mem_lifts,mem_lifts, and_iff_right hy,and_iff_right hy',
        extra_unit_iff hd h y (hy.symm ▸ hx),extra_unit_iff hd h (y+s) (hy'.symm ▸ hx),
        ← forall_and, hit_all]
      exact prod_congr rfl fun I _ => by rw [map_add]
    rw [hit_no hy,zero_mul]
    exact hit_no fun hh => hy (mem_lifts.mp hh.1).1
  simp_rw [hg]
  rw [mean_add_image (levels h) (levels_onto hd h) g,mean_prod]
  unfold g
  simp only [← mul_expect,← expect_mul]
  rw [mean_hit_eq_const x,← Nat.card_eq_fintype_card,Residue.ring_card,
    mean_pi f, div_eq_mul_inv,mul_comm]
  rw [← prod_coe_sort (extra M D) (fun I => extraCost D s I)]
  exact congrArg (· * _) (prod_congr rfl fun I _ => extra_cost_mean D s I.val)

theorem lifts_card_rate (hd : 0 < D) (h : M ∣ D) (hx : IsUnit x) :
    ((lifts h x).card:ℝ) / (idx D:ℝ) = primeDensity (extra M D) / (idx M:ℝ) := by
  let _ : NeZero D := ⟨hd.ne'⟩
  have hq := overlap_exact hd h hx (map_zero (down h))
  simp only [add_zero,and_self,mean_hit,← Nat.card_eq_fintype_card,Residue.ring_card,
    extraCost,map_zero,ite_true] at hq
  exact hq

theorem lifts_card (hd : 0 < D) (h : M ∣ D) (hx : IsUnit x) :
    (lifts h x).card * phiK M = phiK D := by
  have hm := level_of_dvd h hd
  have hdidx := idx_pos hd
  have hmidx := idx_pos hm
  have ht := lifts_card_rate hd h hx
  have hu := phi_extra hd h
  have he : ((lifts h x).card:ℝ) * phiK M = phiK D := by
    apply (div_left_inj₀ (show (idx D:ℝ) ≠ 0 by positivity)).mp
    rw [mul_div_right_comm,ht,hu]
    ring
  exact_mod_cast he

theorem lifts_nonempty (hd : 0 < D) (h : M ∣ D) (hx : IsUnit x) :
    (lifts h x).Nonempty := by
  have ht := lifts_card_rate hd h hx
  have hm := level_of_dvd h hd
  have hdidx := idx_pos hd
  have hmidx := idx_pos hm
  have hu : 0 < primeDensity (extra M D) := Sieve.primeDensity_pos fun _ hi => extra_prime hd M hi
  have := lt_of_lt_of_eq (div_pos hu (show 0 < (idx M:ℝ) by positivity)) ht.symm
  by_contra he
  simp [not_nonempty_iff_eq_empty.mp he] at this

end Quartic7.Semi

end
end

section

/-!
Profiles supported on the unit lifts. Translate the support indicator
first, without requiring any continuity of the profile under translation.
-/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Semi
open Edge Supply

variable {N : ℕ} {M D : Level} {T : ℕ} [NeZero N] [Fintype (Residue.Ring D)]
    {h : M ∣ D} {x : Residue.Ring M} {S : Grid N → ℂ}

structure Profile (T : ℕ) (h : M ∣ D) (x : Residue.Ring M) (S : Grid N → ℂ) : Prop where
  support : ∀ y, S y ≠ 0 → ∃ u, ‖u‖ ≤ (T:ℝ) ∧ reduce N u = y ∧ Residue.res D u ∈ lifts h x
  mass : ∀ v ∈ lifts h x,
    (0.9999:ℝ)/(lifts h x).card ≤ ∑ y ∈ bulk D T v, (S (reduce N y)).re
  moment : ∀ v ∈ lifts h x,
    (∑ y ∈ bulk D T v, ‖S (reduce N y)‖^2) ≤
      (1.65:ℝ)/(share D T * ((lifts h x).card:ℝ)^2)

omit [NeZero N] in
theorem Profile.support_bulk (hp : Profile T h x S) (y : Grid N) (hy : S y ≠ 0) :
    ∃ u ∈ bulk M T x, reduce N u = y := by
  obtain ⟨u,hu,he,hr⟩ := hp.support y hy
  refine ⟨u,mem_filter.mpr ⟨box_mem.mpr hu,?_⟩,he⟩
  exact (down_res h u).symm.trans (mem_lifts.mp hr).1

omit [NeZero N] in
lemma grid_equal {a b : Quad} (hN : 32*T < N) (ha : ‖a‖ ≤ 2*(T:ℝ)) (hb : ‖b‖ ≤ (T:ℝ))
    (he : reduce N a = reduce N b) : a = b := by
  have hn : (32:ℝ)*T < N := by exact_mod_cast hN
  exact sub_eq_zero.mp (small_eq_zero (x:=a-b) (N:=N)
    (by linarith only [ha,hb,hn,norm_sub_le a b,Nat.cast_nonneg (α:=ℝ) T])
    (by rw [map_sub,he,sub_self]))

omit [NeZero N] in
theorem Profile.res_mem (hp : Profile T h x S) (hN : 32*T < N)
    {a : Quad} (ha : ‖a‖ ≤ 2*(T:ℝ)) (hne : S (reduce N a) ≠ 0) :
    Residue.res D a ∈ lifts h x := by
  obtain ⟨b,hb,he,hr⟩ := hp.support _ hne
  rwa [grid_equal hN ha hb he.symm]

theorem Profile.split (hp : Profile T h x S) (hN : 32*T < N)
    (f : Grid N → ℝ) (hf : ∀ y, S y = 0 → f y = 0) :
    (∑ y, f y) = ∑ r ∈ lifts h x, ∑ u ∈ bulk D T r, f (reduce N u) := by
  have hi : Set.InjOn (reduce N) ↑(box4 T) := by
    intro a ha b hb he
    exact grid_equal hN (by linarith [box_mem.mp ha,Nat.cast_nonneg (α:=ℝ) T]) (box_mem.mp hb) he
  have hz (y : Grid N) (_ : y ∈ (univ : Finset (Grid N)))
      (hy : y ∉ (box4 T).image (reduce N)) : f y = 0 := by
    apply hf
    by_contra he
    obtain ⟨u,hu,hv,_⟩ := hp.support y he
    exact hy (mem_image.mpr ⟨u,box_mem.mpr hu,hv⟩)
  rw [← sum_subset (subset_univ _) hz, sum_image hi,
    ← sum_fiberwise (box4 T) (Residue.res D) (fun u => f (reduce N u))]
  symm
  refine sum_subset (subset_univ _) ?_
  intro r _ hr
  refine sum_eq_zero fun u hu => hf _ ?_
  obtain ⟨hu,he⟩ := mem_filter.mp hu
  by_contra hn
  apply hr
  rw [← he]
  exact hp.res_mem hN (by linarith [box_mem.mp hu,Nat.cast_nonneg (α:=ℝ) T]) hn

theorem Profile.mass_total (hp : Profile T h x S) (hN : 32*T < N) (hd : 0 < D)
    (hx : IsUnit x) : (0.999:ℝ) ≤ ∑ y, (S y).re := by
  rw [hp.split hN _ (fun y hy => by simp [hy])]
  have hpos : 0 < ((lifts h x).card:ℝ) := by
    exact_mod_cast card_pos.mpr (lifts_nonempty hd h hx)
  refine le_trans ?_ (sum_le_sum hp.mass)
  rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hpos.ne']
  norm_num

theorem Profile.moment_total (hp : Profile T h x S) (hN : 32*T < N) (hd : 0 < D) :
    (∑ y, ‖S y‖^2) ≤ (1.65*(idx D:ℝ))/share M T := by
  rw [hp.split hN _ (fun y hy => by simp [hy])]
  refine le_trans (sum_le_sum hp.moment) ?_
  rw [sum_const,nsmul_eq_mul]
  have hm := level_of_dvd h hd
  have hdidx := idx_pos hd
  have hmidx := idx_pos hm
  have hm1 : 1 ≤ (idx M:ℝ) :=
    by exact_mod_cast idx_pos hm
  have hv := volume_pos T
  by_cases hn : (lifts h x).card = 0
  · rw [hn,Nat.cast_zero,zero_mul]
    exact div_nonneg (by positivity) (share_pos hm T).le
  have hc : 1 ≤ ((lifts h x).card:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hc' : 0 < ((lifts h x).card:ℝ) := by linarith
  unfold share
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hm1 hc'.le]

def rowMass (S : Grid N → ℂ) (d : Quad) : ℝ :=
  ∑ y, if S (y + reduce N d) ≠ 0 then ‖S y‖^2 else 0

theorem Profile.row_bound (hp : Profile T h x S) (hN : 32*T < N) (hd : 0 < D)
    (hx : IsUnit x) {d : Quad} (hd₁ : ‖d‖ ≤ (T:ℝ)) (hd₂ : Residue.res M d = 0) :
    rowMass S d ≤ 1.65 / (share D T * ((lifts h x).card:ℝ)^2) *
      ((idx D:ℝ) * ((∏ I ∈ extra M D, extraCost D (Residue.res D d) I)/(idx M:ℝ))) := by
  have hs : down h (Residue.res D d) = 0 := (down_res h _).trans hd₂
  have hj := overlap_exact hd h hx hs
  let _ : NeZero D := ⟨hd.ne'⟩
  rw [rowMass,hp.split hN _ (fun y hy => by simp [hy]),← hj,
    ← Residue.ring_card D, Nat.card_eq_fintype_card,← Covers.mean_sum]
  let F := fun r : Residue.Ring D => Covers.hit (r ∈ lifts h x ∧ r+Residue.res D d ∈ lifts h x)
  have he : (∑ r, F r) = ∑ r ∈ lifts h x, F r :=
    (sum_subset (subset_univ _) fun _ _ hn => Covers.hit_no fun HH => hn HH.1).symm
  rw [he,mul_sum]
  apply sum_le_sum
  intro r hr
  by_cases hw : r+Residue.res D d ∈ lifts h x
  · rw [show F r = 1 from Covers.hit_yes ⟨hr,hw⟩, mul_one]
    refine le_trans (sum_le_sum fun y _ => ?_) (hp.moment r hr)
    split_ifs <;> first | exact le_rfl | positivity
  rw [show F r = 0 from Covers.hit_no fun hh => hw hh.2, mul_zero]
  apply le_of_eq
  refine sum_eq_zero fun y hy => ?_
  refine ite_eq_right fun hn => hw ?_
  obtain ⟨hy,hr'⟩ := mem_filter.mp hy
  rw [← hr',← map_add]
  rw [← map_add] at hn
  exact hp.res_mem hN ((norm_add_le _ _).trans (by linarith [box_mem.mp hy])) hn

lemma pair_sum_le (S : Grid N → ℂ) (d : Quad) :
    2 * (∑ y, ‖S y‖ * ‖S (y + reduce N d)‖) ≤ rowMass S d + rowMass S (-d) := by
  have hh : rowMass S (-d) =
      ∑ y, if S y ≠ 0 then ‖S (y + reduce N d)‖^2 else 0 := by
    symm
    apply Fintype.sum_equiv (Equiv.addRight (reduce N d))
    simp
  rw [hh,rowMass,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases ha : S y = 0
  · simp [ha]
  by_cases hb : S (y + reduce N d) = 0
  · simp [hb]
  rw [ite_eq_left hb,ite_eq_left ha]
  nlinarith [sq_nonneg (‖S y‖-‖S (y+reduce N d)‖)]


private lemma row_arith {m d v a : ℝ} (hm : 0 < m) (hd : 0 < d) (hv : 0 < v) (ha : 0 < a) :
    v / m * (1.65 / (v / d * a^2) * d / m *
      (1.01 * (a / d * m)^2)) ≤ 1.68 := by
  field_simp
  norm_num

theorem Profile.row_mean (hp : Profile T h x S) (hN : 32*T < N) (hd : 0 < D)
    (hx : IsUnit x) (V : Finset Quad)
    (hr : ∀ v∈V, ∀ w∈V, ‖v-w‖ ≤ (T:ℝ))
    (hm : ∀ v∈V, ∀ w∈V, Residue.res M v = Residue.res M w)
    (hov : (𝔼 v∈V, 𝔼 w∈V, ∏ I ∈ extra M D, extraCost D (Residue.res D (v-w)) I) ≤
      1.01 * Sieve.primeDensity (extra M D)^2) :
    share M T * (𝔼 v∈V, 𝔼 w∈V, ∑ y, ‖S y‖ * ‖S (y + reduce N (v-w))‖) ≤ 1.68 := by
  have hm' := level_of_dvd h hd
  have hdidx := idx_pos hd
  have hmidx := idx_pos hm'
  let F := fun v w : Quad => ∏ I ∈ extra M D, extraCost D (Residue.res D (v-w)) I
  let A := 1.65 / (share D T * ((lifts h x).card:ℝ)^2) * (idx D:ℝ) / (idx M:ℝ)
  have hc : 0 < ((lifts h x).card:ℝ) := by
    exact_mod_cast card_pos.mpr (lifts_nonempty hd h hx)
  have hA : 0 ≤ A := by have := share_pos hd T; unfold A; positivity
  have h₁ : (𝔼 v∈V, 𝔼 w∈V, rowMass S (v-w)) ≤ A * (𝔼 v∈V, 𝔼 w∈V, F v w) := by
    simp only [mul_expect]
    refine expect_le_expect fun v hv => expect_le_expect fun w hw => ?_
    refine le_trans (hp.row_bound hN hd hx (hr v hv w hw)
      (by rw [map_sub, hm v hv w hw, sub_self])) (le_of_eq ?_)
    unfold A F
    ring
  have h₂ : (𝔼 v∈V, 𝔼 w∈V, rowMass S (-(v-w))) = (𝔼 v∈V, 𝔼 w∈V, rowMass S (v-w)) := by
    simp only [neg_sub]
    rw [expect_comm]
  have h₃ : (𝔼 v∈V, 𝔼 w∈V, ∑ y, ‖S y‖ * ‖S (y + reduce N (v-w))‖) ≤
      (𝔼 v∈V, 𝔼 w∈V, rowMass S (v-w)) := by
    have hh := expect_le_expect (s:=V) fun v _ =>
      expect_le_expect (s:=V) fun w _ => pair_sum_le S (v-w)
    simp only [← mul_expect, expect_add_distrib, h₂] at hh
    linarith only [hh]
  refine le_trans (mul_le_mul_of_nonneg_left
    (h₃.trans (h₁.trans (mul_le_mul_of_nonneg_left hov hA))) (share_pos hm' T).le) ?_
  have ht := lifts_card_rate hd h hx
  have ht' : Sieve.primeDensity (extra M D) =
      ((lifts h x).card:ℝ) / (idx D:ℝ) * (idx M:ℝ) :=
    ((eq_div_iff (by positivity : (idx M:ℝ) ≠ 0)).mp ht).symm
  rw [ht']
  exact row_arith (Nat.cast_pos.mpr (idx_pos hm')) (Nat.cast_pos.mpr (idx_pos hd)) (volume_pos T) hc

end Quartic7.Semi

end
end

section

/-! The overlap average at any fixed refinement of the main modulus. -/

open Finset NumberField CMGold Filter Real
open scoped Classical BigOperators Topology
noncomputable section
namespace Quartic7.Semi
open Quartic7.Field Orders Supply Covers
open Fejer (logSize logSize_lim)

private lemma extra_large {D : Level} {R : ℕ} (hD : 0 < D) {I : Ideal O}
    (hI : I ∈ extra (mainModulus R) D) : (R : ℝ) < I.absNorm := by
  have hp := extra_prime hD _ hI
  have hl : R + 1 < I.absNorm := lt_of_not_ge (fun h =>
    (mem_sdiff.mp hI).2 (small_mem_primesAbove_mainModulus (Ideal.isPrime_of_prime hp) hp.ne_zero h))
  exact_mod_cast (show R < I.absNorm by omega)

private theorem exceptional_mass :
    ∀ᶠ R : ℕ in atTop, ∀ ζ : ℝ, Sieve.orderLoss R ζ 0.0001 →
      ∀ D : Level, 0 < D →
      (∑ I ∈ (extra (mainModulus R) D).filter (fun I => ¬ Sieve.goodAt R ζ I),
        1 / (I.absNorm:ℝ)) ≤ 0.0002 := by
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul 40).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl : ∀ᶠ R : ℕ in atTop, 40 * (R:ℝ)^(-(1/2:ℝ)) ≤ 0.0001 := by
    simpa only [Function.comp_apply, mul_zero] using ht.eventually
      (ge_mem_nhds (by norm_num : (40:ℝ) * 0 < 0.0001))
  filter_upwards [eventually_ge_atTop (1:ℕ), hl] with R hR hsmall
  intro ζ hLoss D hD
  let A := (extra (mainModulus R) D).filter (fun I => ¬ Sieve.goodAt R ζ I)
  let degOne (I : Ideal O) := I.absNorm.Prime
  have h₁ := hLoss (A.filter degOne) (fun I hI => by
    obtain ⟨hIA, hd⟩ := mem_filter.mp hI
    obtain ⟨hI', hbad⟩ := mem_filter.mp hIA
    have hnot := (mem_sdiff.mp hI').2
    exact ⟨hd, hnot, lt_of_not_ge (fun h => hbad ⟨hd, hnot, h⟩)⟩)
  have h₂ := higherDegree_tail_quantitative (s := A.filter (fun I => ¬ degOne I))
    (fun I hI => by
      have hI' := (mem_filter.mp (mem_filter.mp hI).1).1
      have hp := extra_prime hD _ hI'
      exact ⟨Ideal.isPrime_of_prime hp, hp.ne_zero⟩)
    (fun I hI => (mem_filter.mp hI).2) (z := R) (by exact_mod_cast hR)
    (fun I hI => extra_large hD (mem_filter.mp (mem_filter.mp hI).1).1)
  change ∑ I ∈ A, 1 / (I.absNorm:ℝ) ≤ _
  rw [← sum_filter_add_sum_filter_not A degOne]
  linarith

private lemma good_hit {R T : ℕ} {D : Level} {ζ K C : ℝ} {V : Finset Quad}
    (hD : 0 < D) (hV : V.Nonempty)
    (hF : ∀ I : Ideal O, Sieve.goodAt R ζ I → ∀ u : O ⧸ I,
      ((V.filter fun w => Ideal.Quotient.mk I (ofQuad w) = u).card:ℝ) ≤
        (K * (I.absNorm:ℝ)^(-(ζ/2)) + C / logSize T) * V.card)
    {I : Ideal O} (hI : I ∈ primesAbove D) (hG : Sieve.goodAt R ζ I) (v : Quad) :
    (𝔼 w ∈ V, hit (project D I (Residue.res D (v-w)) = 0)) ≤
      K * (I.absNorm:ℝ)^(-(ζ/2)) + C / logSize T := by
  have hp (w : Quad) : project D I (Residue.res D (v-w)) = 0 ↔
      Ideal.Quotient.mk I (ofQuad w) = Ideal.Quotient.mk I (ofQuad v) := by
    change project D I (Ideal.Quotient.mk (modulus D) (ofQuad (v-w))) = 0 ↔ _
    rw [project_mk hD hI, map_sub, map_sub, sub_eq_zero, eq_comm]
  simp_rw [hp]
  rw [expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast hV.card_pos : 0 < (V.card:ℝ))]
  have hh := hF I hG (Ideal.Quotient.mk I (ofQuad v))
  simp only [hit, ← sum_filter]
  simpa only [sum_const, nsmul_eq_mul, mul_one, id_eq] using hh

private theorem good_overlap {K ζ : ℝ} (hK : 0 ≤ K) (hζ : 0 < ζ) :
    ∀ᶠ R : ℕ in atTop, ∀ A : Finset (Ideal O),
      (∀ I ∈ A, Prime I ∧ (R:ℝ) ≤ I.absNorm) →
      ∀ {W : Type*} (V : Finset W), V.Nonempty → ∀ p : Ideal O → W → Prop,
      (∀ I ∈ A, (𝔼 w ∈ V, hit (p I w)) ≤ (K+1) * (I.absNorm:ℝ)^(-(ζ/2))) →
      (𝔼 w ∈ V, ∏ I ∈ A, (1 + hit (p I w) * (2/(I.absNorm:ℝ)))) ≤ 1.001 := by
  obtain ⟨J,hJ,hJb⟩ := Sieve.singular_power_bound (by norm_num : (0:ℝ) ≤ 2)
    (show 0 < ζ/8 by positivity)
  let B := 4 * ∑' n : ℕ, (n:ℝ)^(-1-ζ/4)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht := ((tendsto_rpow_neg_atTop (show 0 < ζ/8 by positivity)).const_mul
    ((K+1)*2*J*B)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl : ∀ᶠ R : ℕ in atTop, (K+1)*2*J*B*(R:ℝ)^(-(ζ/8)) ≤ 0.001 := by
    simpa only [Function.comp_apply, mul_zero] using ht.eventually
      (ge_mem_nhds (by rw [mul_zero]; norm_num : (K+1)*2*J*B*0 < 0.001))
  filter_upwards [eventually_ge_atTop (1:ℕ), hl] with R hR hsmall
  intro A hA W V hV p hp
  have hprime (I : Ideal O) (hI : I ∈ A) := (hA I hI).1
  refine (expect_le_expect (s := V) (fun w _ => Sieve.largest_prime hJb
    (fun I => hit (p I w) * (2/(I.absNorm:ℝ))) A hprime (fun I _ =>
      ⟨by positivity [hit_nonneg (p I w)],
        mul_le_of_le_one_left (by positivity) (hit_le_one (p I w))⟩))).trans ?_
  rw [expect_add_distrib, expect_const hV, expect_sum_comm]
  have hb : (∑ I ∈ A, (I.absNorm:ℝ)^(-1-ζ/4)) ≤ B :=
    Sieve.prime_power_sum_le (show -1-ζ/4 < -1 by linarith) hprime
  have he : (∑ I ∈ A, 𝔼 w ∈ V, hit (p I w) * (2/(I.absNorm:ℝ)) *
      (J * (I.absNorm:ℝ)^(ζ/8))) ≤ (K+1)*2*J*(R:ℝ)^(-(ζ/8))*B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [mul_sum]
    refine sum_le_sum (fun I hI => ?_)
    rw [← expect_mul, ← expect_mul]
    have hn := Sieve.norm_pos (hprime I hI)
    have hfirst := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hp I hI) (by positivity : 0 ≤ 2/(I.absNorm:ℝ)))
      (by positivity : 0 ≤ J * (I.absNorm:ℝ)^(ζ/8))
    have hsplit : (I.absNorm:ℝ)^(-(ζ/2)) *
        (2/(I.absNorm:ℝ)) * (J * (I.absNorm:ℝ)^(ζ/8)) =
        2*J*((I.absNorm:ℝ)^(-(ζ/8)) * (I.absNorm:ℝ)^(-1-ζ/4)) := by
      let P : ℝ := I.absNorm
      change P^(-(ζ/2)) * (2/P) * (J * P^(ζ/8)) = 2*J*(P^(-(ζ/8)) * P^(-1-ζ/4))
      calc
        _ = 2*J*((P^(-(ζ/2)) * P^(ζ/8)) * P^(-1:ℝ)) := by rw [rpow_neg_one]; ring
        _ = _ := by rw [← rpow_add hn, ← rpow_add hn, ← rpow_add hn]; congr 2; ring
    refine hfirst.trans ?_
    have hcentral := congrArg ((K+1)*·) hsplit
    simp only [← mul_assoc] at hcentral
    simp only [← mul_assoc]
    rw [hcentral]
    have hpow := rpow_le_rpow_of_nonpos
      (by exact_mod_cast (show 0 < R by omega) : 0 < (R:ℝ))
      (hA I hI).2 (by linarith : -(ζ/8) ≤ 0)
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (I.absNorm:ℝ)^(-1-ζ/4)))
      (by positivity : 0 ≤ (K+1)*2*J))
  linarith only [he,hsmall]

private lemma extra_cost_bound {D : Level} (s : Residue.Ring D) {I : Ideal O} (hp : Prime I) :
    0 ≤ extraCost D s I ∧ extraCost D s I ≤ (1 - 1/(I.absNorm:ℝ))^2 *
      (1 + hit (project D I s = 0) * (2/(I.absNorm:ℝ))) := by
  have hn := Sieve.norm_pos hp
  have ht := Sieve.factor_pos hp
  have htwo := Sieve.norm_two hp
  unfold extraCost
  by_cases h : project D I s = 0
  · rw [ite_eq_left h, hit_yes h, one_mul]
    refine ⟨ht.le, ?_⟩
    have he : (1 - 1/(I.absNorm:ℝ)) * (1+Sieve.selCost I) = 1 := by
      rw [mul_add,mul_one,Sieve.selCost_cancel hp]
      ring
    calc
      _ = (1 - 1/(I.absNorm:ℝ))^2 * (1+Sieve.selCost I) := by
        rw [pow_two, mul_assoc, he, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl (Sieve.cost_le_twice hp))
        (sq_nonneg _)
  · rw [ite_eq_right h, hit_no h, zero_mul, add_zero, mul_one]
    refine ⟨sub_nonneg.mpr ((div_le_one hn).mpr htwo), ?_⟩
    nlinarith only [sq_nonneg (1/(I.absNorm:ℝ)),
      show (2:ℝ)/(I.absNorm:ℝ) = 2*(1/(I.absNorm:ℝ)) by ring]

theorem overlap_average {K ζ : ℝ} (hK : 0 < K) (hζ : 0 < ζ) :
    ∀ᶠ R : ℕ in atTop, Sieve.orderLoss R ζ 0.0001 →
      ∀ D : Level, 0 < D → mainModulus R ∣ D →
      ∀ C : ℝ, ∀ᶠ T : ℕ in atTop,
      ∀ V : Finset Quad, V.Nonempty →
      (∀ I : Ideal O, Sieve.goodAt R ζ I → ∀ u : O ⧸ I,
        ((V.filter fun w => Ideal.Quotient.mk I (ofQuad w) = u).card:ℝ) ≤
          (K * (I.absNorm:ℝ)^(-(ζ/2)) + C / logSize T) * V.card) →
      (𝔼 v ∈ V, 𝔼 w ∈ V, ∏ I ∈ extra (mainModulus R) D,
        extraCost D (Residue.res D (v-w)) I) ≤
        1.01 * Sieve.primeDensity (extra (mainModulus R) D)^2 := by
  filter_upwards [exceptional_mass, good_overlap hK.le hζ] with R hbad hgood
  intro hLoss D hD _ C
  let bound : ℝ := (idx D:ℝ)
  have hbound : 0 < bound := Nat.cast_pos.mpr (idx_pos hD)
  have ht := logSize_lim.const_div_atTop C
  filter_upwards [ht.eventually (ge_mem_nhds (rpow_pos_of_pos hbound (-(ζ/2))))] with T hT
  intro V hV hF
  let A := extra (mainModulus R) D
  let G := A.filter (Sieve.goodAt R ζ)
  let E := A.filter (fun I => ¬ Sieve.goodAt R ζ I)
  have hprime (I : Ideal O) (hI : I ∈ A) := extra_prime hD _ hI
  have hprod (v w : Quad) :
      (∏ I ∈ A, extraCost D (Residue.res D (v-w)) I) ≤
        Sieve.primeDensity A ^ 2 *
          (1.002 * ∏ I ∈ G, (1 + hit (project D I (Residue.res D (v-w)) = 0) * (2/(I.absNorm:ℝ)))) := by
    let f (I : Ideal O) := 1 + hit (project D I (Residue.res D (v-w)) = 0) * (2/(I.absNorm:ℝ))
    have hf (I : Ideal O) : 0 ≤ f I := by dsimp [f]; positivity [hit_nonneg (project D I (Residue.res D (v-w)) = 0)]
    have he : (∏ I ∈ E, f I) ≤ 1.002 := by
      have he' : (∏ I ∈ E, f I) ≤ ∏ I ∈ E, (1 + 2/(I.absNorm:ℝ)) :=
        prod_le_prod₀ (fun I _ => hf I) (fun I _ => add_le_add le_rfl
          (mul_le_of_le_one_left (by positivity) (hit_le_one _)))
      refine he'.trans ?_
      refine (Sieve.singular_exp (by norm_num : (0:ℝ) ≤ 2) E).trans ?_
      refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hbad ζ hLoss D hD) (by norm_num))).trans ?_
      apply (le_log_iff_exp_le (by norm_num : (0:ℝ) < 1.002)).mp
      have h := log_le_sub_one_of_pos (by norm_num : 0 < (1.002:ℝ)⁻¹)
      rw [log_inv] at h
      norm_num at h ⊢
      linarith
    refine (prod_le_prod₀ (fun I hI => (extra_cost_bound _ (hprime I hI)).1)
      (fun I hI => (extra_cost_bound _ (hprime I hI)).2)).trans ?_
    rw [prod_mul_distrib, prod_pow, ← Sieve.primeDensity]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    change (∏ I ∈ A, f I) ≤ 1.002 * ∏ I ∈ G, f I
    rw [← prod_filter_mul_prod_filter_not A (Sieve.goodAt R ζ), mul_comm]
    exact mul_le_mul_of_nonneg_right he (prod_nonneg (fun I _ => hf I))
  have hmean (v : Quad) :
      (𝔼 w ∈ V, ∏ I ∈ G, (1 + hit (project D I (Residue.res D (v-w)) = 0) * (2/(I.absNorm:ℝ)))) ≤ 1.001 := by
    apply hgood G (fun I hI => ⟨hprime I (mem_filter.mp hI).1,
      (extra_large hD (mem_filter.mp hI).1).le⟩) V hV
    intro I hI
    obtain ⟨hIA, hGI⟩ := mem_filter.mp hI
    have hID := (mem_sdiff.mp hIA).1
    refine (good_hit hD hV hF hID hGI v).trans ?_
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le (above_le hD hID)
    rw [modulus_absNorm] at hdvd
    have hnorm : (I.absNorm:ℝ) ≤ bound := by
      dsimp [bound]
      exact_mod_cast Nat.le_of_dvd (idx_pos hD) hdvd
    have hs := hT.trans (rpow_le_rpow_of_nonpos
      (Sieve.norm_pos (hprime I hIA)) hnorm (by linarith : -(ζ/2) ≤ 0))
    rw [add_mul, one_mul]
    exact add_le_add le_rfl hs
  apply (expect_le_expect (s := V) (g := fun _ => 1.01 * Sieve.primeDensity A ^ 2) (fun v _ => ?_)).trans_eq
    (expect_const hV _)
  refine (expect_le_expect (s := V) (fun w _ => hprod v w)).trans ?_
  rw [← mul_expect, ← mul_expect]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmean v) (by norm_num : (0:ℝ) ≤ 1.002))
    (sq_nonneg (Sieve.primeDensity A))).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end Quartic7.Semi

end
end

section

/-! The fixed modulus row estimate with constants uniform in the lift modulus. -/
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Semi
open Edge Supply Orders Quartic7.Field Fejer

theorem profile_row {K ζ : ℝ} (hK : 0 < K) (hζ : 0 < ζ) :
    ∀ᶠ R : ℕ in atTop, Sieve.orderLoss R ζ 0.0001 →
      ∀ (D : Level) [Fintype (Residue.Ring D)], 0 < D → ∀ h : mainModulus R ∣ D,
      ∀ C η : ℝ, 0 < η → ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N], 32*T<N →
      ∀ (x : Residue.Ring (mainModulus R)) (V : Finset Quad) (S : Grid N → ℂ),
      IsUnit x → V.Nonempty →
      (∀ v∈V, ∀ w∈V, ‖v-w‖ ≤ (T:ℝ)^(1-η)) →
      (∀ v∈V, ∀ w∈V, Residue.res (mainModulus R) v = Residue.res (mainModulus R) w) →
      (∀ I : Ideal O, Sieve.goodAt R ζ I → ∀ u : O ⧸ I,
        ((V.filter fun w => Ideal.Quotient.mk I (ofQuad w) = u).card:ℝ) ≤
          (K * (I.absNorm:ℝ)^(-(ζ/2)) + C / logSize T) * V.card) →
      Profile T h x S →
      share (mainModulus R) T * (𝔼 ξ : Freq N, ‖𝔼 v ∈ V, ξ (Edge.reduce N v)‖^2 *
        ‖Fejer.wave S ξ-(share (mainModulus R) T:ℂ)⁻¹ *
          Edge.wave (bulk (mainModulus R) T x) ξ‖^2) ≤ 0.72 := by
  filter_upwards [overlap_average hK hζ] with R hR
  intro hl D _ hd h C η hη
  let _ : NeZero (mainModulus R) := ⟨(mainModulus_pos R).ne'⟩
  filter_upwards [hR hl D hd h C, row_transfer (M:=mainModulus R) (1.65*(idx D:ℝ)) η hη,
    eventually_ge_atTop 1] with T ho ht hT
  intro N _ hN x V S hx hv hr hm hf hp
  apply ht hN x V S hv hr hm hp.support_bulk (hp.mass_total hN hd hx)
    (hp.moment_total hN hd)
  refine hp.row_mean hN hd hx V (fun v hv w hw => (hr v hv w hw).trans ?_) hm (ho V hv hf)
  simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (T:ℝ) by exact_mod_cast hT)
    (show 1-η ≤ 1 by linarith)

end Quartic7.Semi

end
end
