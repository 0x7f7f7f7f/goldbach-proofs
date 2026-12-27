import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.UnitPrimes
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.LocalWave

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.LiftEstimate, revision 2e79e8c715 (Apache-2.0).

section

/-!
The map between two ideal levels and the finite set of unit lifts.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.Semi
open Quartic3.Field Supply

variable {M D : Level}

lemma modulus_mono (h : D ≤ M) : modulus D ≤ modulus M := h

def down (h : D ≤ M) : Residue.Ring D →+* Residue.Ring M :=
  Ideal.Quotient.factor (modulus_mono h)

theorem down_res (h : D ≤ M) (x : Quad) :
    down h (Residue.res D x) = Residue.res M x :=
  Ideal.Quotient.factor_mk (modulus_mono h) (ofQuad x)

theorem down_surjective (h : D ≤ M) : Function.Surjective (down h) := by
  intro x
  obtain ⟨y, rfl⟩ := Residue.res_onto M x
  exact ⟨_,down_res h y⟩

variable [Fintype (Residue.Ring D)]

def lifts (h : D ≤ M) (x : Residue.Ring M) : Finset (Residue.Ring D) :=
  univ.filter fun y => down h y = x ∧ IsUnit y

theorem mem_lifts {h : D ≤ M} {x : Residue.Ring M} {y : Residue.Ring D} :
    y ∈ lifts h x ↔ down h y = x ∧ IsUnit y := by simp [lifts]

theorem mul_mem_lifts {h : D ≤ M} {x y : Residue.Ring M} {a b : Residue.Ring D}
    (ha : a ∈ lifts h x) (hb : b ∈ lifts h y) : a*b ∈ lifts h (x*y) := by
  obtain ⟨h₁,h₂⟩ := mem_lifts.mp ha
  obtain ⟨h₃,h₄⟩ := mem_lifts.mp hb
  exact mem_lifts.mpr ⟨by rw [map_mul,h₁,h₃], h₂.mul h₄⟩

theorem mul_lifts_bijective {h : D ≤ M} {x : Residue.Ring M} {a : Residue.Ring D}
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

end Quartic3.Semi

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
namespace Quartic3.Semi
open Quartic3.Field Supply Orders Covers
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
      Ideal.dvd_iff_le.mp h⟩)

lemma above_subset (hd : 0 < D) (h : D ≤ M) : primesAbove M ⊆ primesAbove D := by
  have hm := hd.trans_le h
  intro I hi
  refine (mem_primesAbove hd).mpr ⟨((mem_primesAbove hm).mp hi).1,?_⟩
  exact (modulus_mono h).trans (above_le hm hi)

lemma phi_extra (hd : 0 < D) (h : D ≤ M) :
    (phiK D : ℝ) / (idx D:ℝ) =
      primeDensity (extra M D) * ((phiK M:ℝ)/(idx M:ℝ)) := by
  rw [phi_product hd, phi_product (hd.trans_le h)]
  exact (prod_sdiff (above_subset hd h)).symm

def levels (h : D ≤ M) : Residue.Ring D →+ Residue.Ring M × Residues (extra M D) :=
  (down h).toAddMonoidHom.prod (AddMonoidHom.pi fun I => project D I.val)

lemma levels_onto (hd : 0 < D) (h : D ≤ M) : Function.Surjective (levels h) := by
  intro r
  have hm := hd.trans_le h
  obtain ⟨v,hv⟩ := Sieve.level_surjective
    (fun _ hi => extra_prime hd M hi) (fun _ hi => extra_outside hd hm hi) r
  refine ⟨Residue.res D v, Prod.ext ?_ ?_⟩
  · exact (down_res h v).trans (congrArg Prod.fst hv)
  funext I
  exact (project_mk hd (mem_sdiff.mp I.property).1 (ofQuad v)).trans
    (congrFun (congrArg Prod.snd hv) I)

lemma extra_unit_iff (hd : 0 < D) (h : D ≤ M) (r : Residue.Ring D)
    (hr : IsUnit (down h r)) :
    IsUnit r ↔ ∀ I : ↥(extra M D), project D I.val r ≠ 0 := by
  have hm := hd.trans_le h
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

theorem overlap_exact (hd : 0 < D) (h : D ≤ M) (hx : IsUnit x)
    {s : Residue.Ring D} (hs : down h s = 0) :
    (𝔼 y : Residue.Ring D, hit (y ∈ lifts h x ∧ y+s ∈ lifts h x)) =
      (∏ I ∈ extra M D, extraCost D s I) / (idx M:ℝ) := by
  let _ : NeZero M := ⟨(hd.trans_le h).ne'⟩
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

theorem lifts_card_rate (hd : 0 < D) (h : D ≤ M) (hx : IsUnit x) :
    ((lifts h x).card:ℝ) / (idx D:ℝ) = primeDensity (extra M D) / (idx M:ℝ) := by
  let _ : NeZero D := ⟨hd.ne'⟩
  have hq := overlap_exact hd h hx (map_zero (down h))
  simp only [add_zero,and_self,mean_hit,← Nat.card_eq_fintype_card,Residue.ring_card,
    extraCost,map_zero,ite_true] at hq
  exact hq

theorem lifts_card (hd : 0 < D) (h : D ≤ M) (hx : IsUnit x) :
    (lifts h x).card * phiK M = phiK D := by
  have hm := hd.trans_le h
  have ht := lifts_card_rate hd h hx
  have hu := phi_extra hd h
  have he : ((lifts h x).card:ℝ) * phiK M = phiK D := by
    apply (div_left_inj₀ (show (idx D:ℝ) ≠ 0 by exact_mod_cast (idx_pos hd).ne')).mp
    rw [mul_div_right_comm,ht,hu]
    ring
  exact_mod_cast he

theorem lifts_nonempty (hd : 0 < D) (h : D ≤ M) (hx : IsUnit x) :
    (lifts h x).Nonempty := by
  have ht := lifts_card_rate hd h hx
  have hm := hd.trans_le h
  have hu : 0 < primeDensity (extra M D) := Sieve.primeDensity_pos fun _ hi => extra_prime hd M hi
  have := lt_of_lt_of_eq (div_pos hu (show 0 < (idx M:ℝ) by exact_mod_cast idx_pos hm)) ht.symm
  by_contra he
  simp [not_nonempty_iff_eq_empty.mp he] at this

end Quartic3.Semi

end
end

noncomputable section
namespace Quartic3.Semi
open Edge
variable {N T : ℕ}
lemma grid_equal {a b : Quad} (hN : 32*T < N) (ha : ‖a‖ ≤ 2*(T:ℝ)) (hb : ‖b‖ ≤ (T:ℝ))
    (he : reduce N a = reduce N b) : a = b := by
  have hn : (32:ℝ)*T < N := by exact_mod_cast hN
  exact sub_eq_zero.mp (small_eq_zero (x:=a-b) (N:=N)
    (by linarith only [ha,hb,hn,norm_sub_le a b,Nat.cast_nonneg (α:=ℝ) T])
    (by rw [map_sub,he,sub_self]))

end Quartic3.Semi
end
