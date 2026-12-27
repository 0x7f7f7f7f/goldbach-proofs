import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.MetricFacts
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.OrderArcs
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.UnitPrimes
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.MarkTheory
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.GraphTransfer
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-!
A common lift for each occupied label gives an inner box for every translate.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Supply

open Fejer Net Residue Cell Edge Orders

variable {m : Level} {N T E : ℕ} {t η : ℝ} {H : Type} [CommGroup H]

lemma pool3_nonempty (r : Root t) (hη : regular η) (ht : 2 ≤ T) :
    (pool3 t η T).Nonempty := by
  rw [← card_pos,pool3_card]
  exact r.primary_pos hη ht

lemma pool3_short (r : Root t) (hη : regular η) (z : Quad) :
    ∀ᶠ T : ℕ in atTop, ∀ v ∈ pool3 t η T, ‖prod v z‖ ≤ (pad η T:ℝ) := by
  filter_upwards [r.primary_short hη z] with T h v hv
  obtain ⟨g,hg,rfl⟩ := mem_pool3.mp hv
  exact (h g hg).trans (Nat.le_ceil _)

omit [CommGroup H] in
lemma pick_lift (U : Finset Quad) (z : Quad) (q : Quad → H) {D : ℝ}
    (h : ∀ y ∈ U, ‖prod y z‖ ≤ D) {u : H → Residue.Ring m}
    (hl : ∀ y ∈ U, res m (prod y z) = u (q y)) :
    ∃ l : H → Quad, ∀ v ∈ U,
      ‖Cell.liftDiff z q l v‖ ≤ 2*D ∧ res m (Cell.liftDiff z q l v) = 0 := by
  let p := fun i : H => ∃ y ∈ U, q y = i
  let l : H → Quad := fun i => if hi : p i then prod hi.choose z else 0
  refine ⟨l,fun v hv => ?_⟩
  have hi : p (q v) := ⟨v,hv,rfl⟩
  have hy := hi.choose_spec
  rw [Cell.liftDiff,show l (q v) = prod hi.choose z from dite_eq_left hi]
  constructor
  · exact (norm_sub_le _ _).trans ((add_le_add (h v hv) (h _ hy.1)).trans_eq (two_mul D).symm)
  · rw [map_sub,hl _ hv,hl _ hy.1,hy.2,sub_self]

lemma step_label (he : 2 ∣ E) (hM : ∀ a : Expo, residueUnit (modulus m) (a ^ E) = 1)
    (z : Quad) {v : Quad} (hv : v ∈ pool3 t η T) :
    res m (prod v z) = Covers.displace he hM z (poolLabel (labelMap E) v) := by
  obtain ⟨a,_,rfl⟩ := mem_pool3.mp hv
  rw [poolLabel_eq, Covers.displace_label]

lemma bulk_mem {x : Residue.Ring m} {y : Quad} :
    y ∈ bulk m T x ↔ ‖y‖ ≤ (T:ℝ) ∧ res m y = x := by
  simp only [bulk,Cell.part,mem_filter,box_mem]

variable [NeZero m] [NeZero N] [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)]

omit [DecidableEq (Residue.Ring m)] in
theorem actual_valid (he : 2 ∣ E) (hM : ∀ a : Expo, residueUnit (modulus m) (a ^ E) = 1)
    (t η : ℝ) (z : Quad) (ht : idx m ≤ T^2) (hn : Supply.level N ≤ m) :
    (actual t η z (labelMap E) T hn).Valid (supportSet m) (Covers.displace he hM z) := by
  constructor
  · intro y hy
    rw [in_support]
    exact (project_reduce hn y).symm ▸ thinBox_class (level_pos m) ht hy
  · intro y hy
    rw [in_support]
    exact (project_reduce hn y).symm ▸ (outer_mem.mp hy).2
  · intro v hv
    exact (project_reduce hn (prod v z)).trans (step_label he hM z hv)

omit [NeZero m] [Fintype (Residue.Ring m)] in
lemma surrounding_point {x : Residue.Ring m} (hx : OrderClass x) {D : ℕ} (hd : D ≤ T)
    {y : Quad} (hy : y ∈ bulk m (T-D) x) {d : Quad} (hn : ‖d‖ ≤ 2*(D:ℝ))
    (hr : res m d = 0) :
    y + d ∈ Cell.part (res m) (outer m (T+D)) x := by
  obtain ⟨hb,hx'⟩ := bulk_mem.mp hy
  have hr' : res m (y+d) = x := by rw [map_add,hr,add_zero,hx']
  refine mem_filter.mpr ⟨outer_mem.mpr ⟨(norm_add_le _ _).trans ?_,hr'.symm ▸ hx⟩,hr'⟩
  rw [Nat.cast_sub hd] at hb
  rw [Nat.cast_add]
  linarith

theorem actual_surround {z : Quad} {q : Expo →* H} (ht : 0 < T) (hp : idx m ≤ T^2)
    (hη : regular η) (hn : Supply.level N ≤ m) (hN : 4*T < N)
    (hshort : ∀ v ∈ pool3 t η T, ‖prod v z‖ ≤ (pad η T:ℝ)) {u : H → Residue.Ring m}
    (hs : (actual t η z q T hn).Valid (supportSet m) u) :
    ∃ l : H → Quad, Surround (actual t η z q T hn) (supportSet m)
      ((T+pad η T:ℕ):ℝ) (padCost m T (pad η T)) l (bulk m (T-pad η T)) := by
  have hD := pad_le hη.1 ht
  have hres : ∀ v ∈ pool3 t η T, res m (prod v z) = u (poolLabel q v) :=
    fun v hv => (project_reduce hn _).symm.trans (hs.step v hv)
  obtain ⟨l,hl⟩ := pick_lift _ _ _ hshort hres
  refine ⟨l,⟨?_,fun _ hy => (outer_mem.mp hy).1,?_,?_,?_,?_⟩⟩
  · intro y hy
    exact outer_mem.mpr ⟨(thinBox_mem hy).1.trans (Nat.cast_le.mpr (Nat.le_add_right _ _)),
      thinBox_class (level_pos m) hp hy⟩
  · exact_mod_cast (show 2*(T+pad η T) < N by omega)
  · intro y hy g hg d hd h
    rw [actual_r] at h
    have hr : ‖d‖ ≤ (pad η T:ℝ) := by
      rcases hd with rfl | rfl
      · exact hshort g hg
      · rw [Quartic5.metric_neg]
        exact hshort g hg
    refine outer_mem.mpr ⟨(norm_add_le _ _).trans ?_,?_⟩
    · rw [Nat.cast_add]
      exact add_le_add (thinBox_mem hy).1 hr
    · rw [map_add]
      exact in_support.mp h
  · intro x hx
    have hu := in_support.mp hx
    unfold Overlap.inner
    rw [actual_r]
    constructor
    · intro y hy
      simpa only [actual,add_zero] using surrounding_point hu hD hy
        (d:=0) (by rw [norm_zero]; positivity) (map_zero _)
    · exact fun v hv y hy => surrounding_point hu hD hy (hl v hv).1 (hl v hv).2
  · intro x hx
    rw [actual_r]
    change ((Cell.part (res m) (outer m (T+pad η T)) x).card:ℝ) - _ ≤ _
    rw [outer_part _ (in_support.mp hx)]
    exact (bulk_dif ht hD x).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Nat.cast_nonneg (idx m))) (by positivity))

end Quartic5.Supply

end
end

section

/-!
Pass from continuous marked bounds to simultaneous inequalities on all finite frequencies.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Supply

open Fejer Net Residue Cell Edge Orders

variable {m : Level} {E : ℕ} {t η a : ℝ} {z : Quad}

variable [NeZero m] [NeZero E] [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)]

lemma calc_degree {R H : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    [Nonempty H] [Fintype H] {S : Finset R} (hS : ∀ x, x ∈ S ↔ IsUnit x)
    (a : R) (v : H → Rˣ) (h : H) :
    Overlap.arcs S (a * (v h)) = degree S (fun y => a * (v y)) := by
  have he : S = univ.filter (IsUnit : R → Prop) := by
    ext x
    simp only [hS, mem_filter, mem_univ, true_and]
  rw [he]
  exact Overlap.unit_degree a v h

omit [NeZero m] in
lemma actual_degree (he : 2 ∣ E) (hM : ∀ y : Expo, residueUnit (modulus m) (y ^ E) = 1)
    (z : Quad) (h : Orders.Label E) :
    Overlap.arcs (supportSet m) (Covers.displace he hM z h) =
      degree (supportSet m) (Covers.displace he hM z) := by
  rw [Overlap.degree_arcs]
  simp only [labelled_arcs,expect_const univ_nonempty]

theorem hit_from_score {T N : ℕ} [NeZero N] (ht : 1 < T) (hn : 4*T < N)
    (hη : regular η) (hshort : ∀ v ∈ pool3 t η T, ‖prod v z‖ ≤ (pad η T:ℝ))
    (h : 0 < score N (thinBox T) (pool3 t η T) z) : Hit z := by
  refine hit_box (thinBox_sub T) (fun _ hx => thinBox_order hx) ?_ ?_ (by omega) h
  · intro v hv
    obtain ⟨g,_,rfl⟩ := mem_pool3.mp hv
    exact unitVec_order g
  intro v hv
  refine ⟨?_,(hshort v hv).trans (Nat.cast_le.mpr (pad_le hη.1 (by omega)))⟩
  obtain ⟨g,_,rfl⟩ := mem_pool3.mp hv
  exact unitVec_norm g

end Quartic5.Supply

end
end

section

/-!
Reduction to two spectral bounds for a fixed pool, with all geometric and main terms discharged.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Supply

open Fejer Net Residue Cell Edge Orders Balance

variable {m : Level} {E N : ℕ} {t η a δ : ℝ} {z : Quad} [NeZero E] [NeZero m]
    [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)]

def indicator (t η δ : ℝ) (z : Quad) (E T : ℕ) [NeZero E] [NeZero N] (ξ : Freq N) :=
  gate δ (adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ)

def remainder (t η δ : ℝ) (z : Quad) (E T N : ℕ) [NeZero E] [NeZero N] :=
  charge ((1 - indicator t η δ z E T) * Edge.symbol z (pool3 t η T))
    (Edge.wave (N:=N) (thinBox T))

def rated (t η δ : ℝ) (z : Quad) (E T : ℕ) [NeZero E] [NeZero N]
    (c : (Orders.Label E → ℂ) → ℝ) (ξ : Freq N) :=
  indicator t η δ z E T ξ * min 1 (c (adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ))

def slice_bound (t η δ a : ℝ) (z : Quad) (m : Level) (E T N : ℕ) [NeZero E] [NeZero N]
    [DecidableEq (Residue.Ring m)] (c : (Orders.Label E → ℂ) → ℝ) : Prop :=
  ∀ x : Residue.Ring m, IsUnit x →
    charge (rated t η δ z E T c) (Edge.wave (N:=N) (Cell.part (res m) (primeBox T) x)) ≤
       (2+a)*budget m T

open Net.Packing

lemma cap_le_single {H : Type} [Fintype H] (ha : 0 < a) (b : H → ℂ) (h : H) :
    cap a h b ≤ (1+2*a)*min 1 (Budget.single h b) := by
  rcases le_total 1 (Budget.single h b) with hh|hh
  · rw [min_eq_left hh,mul_one]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right hh]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

omit [NeZero m] in
lemma high_transfer {T : ℕ} [NeZero N] (h₂ : m ≤ Supply.level 2) (hn : Supply.level N ≤ m) (ha : 0 < a)
    (hB : 0 < budget m T) (u : Orders.Label E → Residue.Ring m)
    (hh : ∀ j, slice_bound t η δ (-100*a) z m E T N (Budget.single j)) :
    ∀ i ∈ posts (supportSet m) u,
      charge (atPost a δ (actual t η z (labelMap E) T hn) i)
        ((actual t η z (labelMap E) T hn).FX (owner u i)) ≤ (2-90*a)*budget m T := by
  intro i hi
  have hf : (actual t η z (labelMap E) T hn).FX (owner u i) =
      Edge.wave (Cell.part (res m) (primeBox T) (owner u i)) := by
    funext ξ
    rw [Trial.FX,actual_r,← thin_part h₂ (in_support.mp (owner_mem hi)) T]
    rfl
  rw [hf]
  have h := hh i.1.2 _ (in_support.mp (owner_mem hi)).1
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (show 0 ≤ 1+2*a by positivity)).trans ?_)
  · unfold charge
    rw [mul_expect]
    refine expect_le_expect fun ξ _ => ?_
    let b := adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ
    have he : gate δ b * cap a i.1.2 b ≤
        (1+2*a)*(gate δ b * min 1 (Budget.single i.1.2 b)) := by
      rw [mul_left_comm (1+2*a)]
      exact mul_le_mul_of_nonneg_left (cap_le_single ha b _) (gate_nonneg _ _)
    rw [← mul_assoc (1+2*a)]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  · linarith only [mul_nonneg (sq_nonneg a) hB.le,mul_pos ha hB]

omit [NeZero m] [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)] in
lemma low_identity {N T : ℕ} [NeZero N] (hn : Supply.level N ≤ m) :
    remainder t η δ z E T N =
      let s := actual t η z (labelMap E) T hn
      charge ((1-s.a δ)*s.m) s.f := by
  unfold remainder indicator Trial.a Trial.f Trial.m
  rfl

set_option maxHeartbeats 400000 in
theorem conditional_hit (h₂ : m ≤ Supply.level 2) (r : Root t) (hη : regular η) (_hz : z ≠ 0)
    (ha : 0 < a) (ha' : a ≤ 1/1000) (hd : δ ≤ 1/2)
    (hE : 2 ∣ E) (hM : ∀ y : Expo, residueUnit (modulus m) (y ^ E) = 1)
    (hp : 0 < degree (supportSet m) (Covers.displace hE hM z)) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], Supply.level N ≤ m → 4*T < N →
      -a*(degree (supportSet m) (Covers.displace hE hM z) * budget m T) ≤
        remainder t η δ z E T N →
      (∀ j, slice_bound t η δ (-100*a) z m E T N (Budget.single j)) →
      Hit z := by
  obtain ⟨v,hv,hva,hvD⟩ := Net.tolerance (supportSet m) (show 0 < a/3 by positivity) hp
  have hj : ((supportSet m).card:ℝ)*v ≤ a*degree (supportSet m) (Covers.displace hE hM z) :=
    hvD.trans (mul_le_mul_of_nonneg_right (show a/3 ≤ a by linarith only [ha]) hp.le)
  filter_upwards [eventually_ge_atTop (idx m),eventually_ge_atTop 2,
    pool3_short r hη z,actual_counts (m:=m) h₂ hη.1 ha hv hva t z (labelMap E),
    r.packet_pos hη (labelMap_surjective E),
    r.packet_balanced hη (labelMap_surjective E) ha] with T htm ht hshort hw' hpos hrat N _ hn hN hlo hhi
  have ht' : 1 < T := ht
  have ht0 : 0 < T := lt_trans Nat.zero_lt_one ht'
  have hmt := htm.trans (Nat.le_self_pow (by decide : 2 ≠ 0) T)
  have hu := pool3_nonempty r hη ht
  have hs := actual_valid hE hM t η z hmt hn
  obtain ⟨l,hsu⟩ := actual_surround ht0 hmt hη hn hN hshort hs
  have hc := rate_pos (level_pos m) ht'
  have hC := budget_pos (level_pos m) ht'
  rw [low_identity hn] at hlo
  have hyp := high_transfer h₂ hn ha hC (Covers.displace hE hM z) hhi
  have with_score := Net.Packing.scored (δ:=δ) (a:=a) (v:=v) (C:=budget m T)
    hs hsu (hw' N hn) hc hu hj hva hd hC ha (by linarith only [ha']) hp
    (actual_degree hE hM z) (fun j => card_pos.mp (hpos j)) hrat hlo hyp
  exact hit_from_score ht' hN hη hshort with_score

end Quartic5.Supply

end
end

section

/-!
Rescale the main term on a common logarithmic scale, independent of the modulus.
-/

open Finset Filter NumberField
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Supply

open Residue Real Cell Net Quartic5.Field

def primeCap : ℝ := 2 * constant 1

lemma primeCap_pos : 0 < primeCap := mul_pos zero_lt_two (constant_pos Supply.one_pos)

theorem prime_upper :
    ∀ᶠ T : ℕ in atTop, ((primeBox T).card:ℝ) ≤ primeCap * (volume T / log T) := by
  have e : ∀ y, res 1 y = 1 := by
    obtain ⟨u,hu⟩ := res_onto 1 1
    exact fun y => ((res_eq _ _ _).mpr (by simp [congruent])).trans hu
  have h := cut_relative Supply.one_pos (isUnit_one : IsUnit (1 : Residue.Ring 1))
  filter_upwards [eventually_gt_atTop 1,h.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
    with T ht hh
  have hp := (div_lt_iff₀ (mul_pos (rate_pos Supply.one_pos ht) (share_pos Supply.one_pos T))).mp hh
  have he : Cell.part (res 1) (primeBox T) 1 = primeBox T :=
    filter_true_of_mem fun y _ => e y
  rw [he] at hp
  refine hp.le.trans_eq ?_
  simp only [primeCap,rate,share,idx_one,Nat.cast_one,div_one]
  ring

theorem thin_upper :
    ∀ᶠ T : ℕ in atTop, ((thinBox T).card:ℝ) ≤ primeCap * (volume T / log T) := by
  filter_upwards [prime_upper] with T h
  exact (Nat.cast_le.mpr (card_le_card (thinBox_subset T))).trans h

def sizeTwo (T : ℕ) := volume T / log T ^ 2
def factor (m : Level) := constant m ^ 2 / (idx m:ℝ)
def universal : ℝ := ((4 * dedekindZeta_residue K)⁻¹)^2

lemma sizeTwo_pos {T : ℕ} (ht : 1 < T) : 0 < sizeTwo T :=
  div_pos (volume_pos T) (sq_pos_of_pos (log_pos (by exact_mod_cast ht)))

lemma factor_pos {m : Level} (hm : 0 < m) : 0 < factor m :=
  div_pos (sq_pos_of_pos (constant_pos hm)) (by exact_mod_cast idx_pos hm)

lemma universal_pos : 0 < universal := by
  have ha := dedekindZeta_residue_pos K
  unfold universal
  positivity

lemma budget_eq (m : Level) (T : ℕ) : budget m T = factor m * sizeTwo T := by
  unfold budget factor sizeTwo rate share
  rw [div_pow]
  ring

lemma cancel_classes {m : Level} (hm : 0 < m) :
    ((idx m:ℝ) * proportion m ^ 2) * factor m = universal := by
  have hp := proportion_pos hm
  have hi := idx_pos hm
  have hk := dedekindZeta_residue_pos K
  unfold factor constant universal
  field_simp

lemma degree_budget {m : Level} {T : ℕ} (hm : 0 < m) (ht : 1 < T) {s D : ℝ}
    (hs : s * (idx m:ℝ) * proportion m ^ 2 ≤ D) :
    s * universal * sizeTwo T ≤ D * budget m T := by
  rw [budget_eq,← mul_assoc,← cancel_classes hm]
  apply mul_le_mul_of_nonneg_right _ (sizeTwo_pos ht).le
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (factor_pos hm).le

end Quartic5.Supply

end
end

section

/-!
Choose a residue graph with a degree lower bound uniform over the exponent.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Supply

open Fejer Net Residue Cell Edge Orders

def Certified (z : Quad) (s : ℝ) := ∀ (m : Level) (E : ℕ) [NeZero m] [NeZero E]
    [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)]
    (he : 2 ∣ E) (hM : ∀ y : Expo, residueUnit (modulus m) (y ^ E) = 1),
    let d := degree (supportSet m) (Covers.displace he hM z)
    0 < d ∧ s * (idx m:ℝ) * proportion m ^ 2 ≤ d

theorem certified {z : Quad} (hz₀ : z ≠ 0) (hz : Parity z) :
    ∃ s : ℝ, 0 < s ∧ Certified z s := by
  obtain ⟨s,hs,h⟩ := Covers.uniform_cover hz₀ hz
  refine ⟨s/16,by positivity,?_⟩
  intro m E _ _ _ _ he hM
  have hp := h m E he hM
  dsimp only at hp ⊢
  have hcard : (Fintype.card (Residue.Ring m):ℝ) = (idx m:ℝ) := by
    rw [← Nat.card_eq_fintype_card,ring_card]
  let S := univ.filter (IsUnit : Residue.Ring m → Prop)
  have heq : degree S (Covers.displace he hM z) = Overlap.arcs S (res m z) := by
    rw [Overlap.degree_arcs]
    simp only [S,Covers.displace,Overlap.unit_arcs,expect_const univ_nonempty]
  rw [Covers.units_density,hcard] at hp
  change s * (idx m:ℝ) * proportion m ^ 2 ≤ degree S (Covers.displace he hM z) at hp
  rw [heq] at hp
  rw [Overlap.degree_arcs]
  simp only [labelled_arcs,expect_const univ_nonempty]
  have hm := level_pos m
  have hi := idx_pos hm
  have hρ := proportion_pos hm
  have hd : 0 < s/16 * (idx m:ℝ) * proportion m ^ 2 := by positivity
  suffices h : s/16 * (idx m:ℝ) * proportion m ^ 2 ≤ Overlap.arcs (supportSet m) (res m z)
    from ⟨hd.trans_le h,h⟩
  linarith only [hp.trans (arc_loss hm hz)]

theorem powers (R : ℕ) :
    ∀ y : Expo, residueUnit (modulus (mainModulus R)) (y ^ exponent R) = 1 :=
  (poweredOrder_eq_one_iff _ _).mp (poweredOrder_mainModulus R)

end Quartic5.Supply

end
end

section

/-! Uniform costs and the gain from transverse sampling. -/

noncomputable section
namespace Quartic5.Fejer

variable {L : Type} [Fintype L]

def Shape (c : (L → ℂ) → ℝ) : Prop :=
  (∃ h, c = Budget.single h) ∨ c = Cell.rms

theorem Shape.major {c : (L → ℂ) → ℝ} (hc : Shape c) (b : L → ℂ) :
    Cell.rms b / 2 ≤ c b := by
  rcases hc with ⟨_,rfl⟩ | rfl
  · exact le_max_left _ _
  · linarith only [Cell.rms_nonneg b]

theorem Shape.nonneg {c : (L → ℂ) → ℝ} (hc : Shape c) (b : L → ℂ) : 0 ≤ c b :=
  (div_nonneg (Cell.rms_nonneg b) (by norm_num)).trans (hc.major b)

def lift (x : ℝ) := x + (1/100000)*x*(1-x)^2

lemma le_lift {x : ℝ} (hx : 0 ≤ x) : x ≤ lift x :=
  le_add_of_nonneg_right (by positivity)

lemma lift_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lift x := hx.trans (le_lift hx)

lemma lift_le_one {x : ℝ} (hx : 0 ≤ x) (hle : x ≤ 1) : lift x ≤ 1 := by
  have h : (1-x)^2 ≤ 1-x := by nlinarith only [mul_nonneg hx (sub_nonneg.mpr hle)]
  unfold lift
  linarith only [hle,h,mul_le_mul_of_nonneg_right hle (sq_nonneg (1-x))]

lemma continuous_lift : Continuous lift := by unfold lift; fun_prop

end Quartic5.Fejer

end
end

section

/-!
The total energy above the marked threshold is bounded by combining the residue slices.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Supply

open Fejer Net Residue Cell Edge Orders Balance

variable {m : Level} {E N T : ℕ} {t η δ a : ℝ} {z : Quad} [NeZero E] [NeZero N]
    [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)]

lemma more_than_cut {H : Type} [Fintype H] (b : H → ℂ) (hd : δ ≤ 1) :
    δ * gate δ b ≤ gate δ b * min 1 (rms b) := by
  unfold gate
  split
  · rename_i h
    rw [one_mul,mul_one]
    exact le_min hd h
  · simp

omit [Fintype (Residue.Ring m)] in
lemma gate_mass_local (hd : δ ≤ 1) (x : Residue.Ring m) (hx : IsUnit x)
    (hr : slice_bound t η δ a z m E T N rms) :
    δ * charge (indicator t η δ z E T)
        (Edge.wave (N:=N) (Cell.part (res m) (primeBox T) x)) ≤ (2+a) * budget m T := by
  refine le_trans ?_ (hr x hx)
  unfold charge
  rw [Finset.mul_expect]
  refine expect_le_expect fun ξ _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (more_than_cut _ hd) (sq_nonneg _)

lemma gate_mass_sum [NeZero m] (he : 2 ∣ E)
    (hM : ∀ y : Expo, residueUnit (modulus m) (y ^ E) = 1)
    (ht : idx m ≤ T^2) (hn : Supply.level N ≤ m) (t η δ : ℝ) (z : Quad) :
    charge (indicator t η δ z E T) (Edge.wave (N:=N) (thinBox T)) =
      ∑ x ∈ supportSet m, charge (indicator t η δ z E T)
        (Edge.wave (N:=N) (Cell.part (res m) (thinBox T) x)) := by
  have hs := actual_valid he hM t η z ht hn
  refine Twist.disjoint (Residue.project hn) (supportSet m) (indicator t η δ z E T)
    ?_ _ (fun ξ x => Edge.wave (Cell.part (res m) (thinBox T) x) ξ) ?_
  · intro ξ u
    exact gate_turn _ _ _ _ _ _ hs.step ξ u
  · intro ξ u
    rw [Cell.wave_turn (Residue.project hn) (supportSet m) (thinBox T) hs.p,project_comp]
    rfl

def gateFactor (m : Level) [Fintype (Residue.Ring m)] (a δ : ℝ) :=
  ((supportSet m).card:ℝ) * ((2+a)*factor m) / δ

omit [DecidableEq (Residue.Ring m)] in
lemma gateFactor_nonneg [NeZero m] (ha : 0 < a) (hd : 0 < δ) :
    0 ≤ gateFactor m a δ := by
  have := factor_pos (level_pos m)
  unfold gateFactor
  positivity

theorem gate_mass [NeZero m] (h₂ : m ≤ Supply.level 2) (he : 2 ∣ E)
    (hM : ∀ y : Expo, residueUnit (modulus m) (y ^ E) = 1)
    (ht : idx m ≤ T^2) (hn : Supply.level N ≤ m) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hr : slice_bound t η δ a z m E T N rms) :
    charge (indicator t η δ z E T) (Edge.wave (N:=N) (thinBox T)) ≤
      gateFactor m a δ * sizeTwo T := by
  rw [gate_mass_sum he hM ht hn,gateFactor,div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ δ,
    mul_sum]
  refine le_trans (sum_le_sum (g:=fun _ => (2+a)*budget m T) ?_) ?_
  · intro x hx
    rw [thin_part h₂ (in_support.mp hx)]
    exact gate_mass_local hd' x (in_support.mp hx).1 hr
  rw [sum_const,nsmul_eq_mul,budget_eq]
  exact le_of_eq (by ring)

end Quartic5.Supply

end
end

section

/-!
A common choice of the two integer scales for all labels and all spectral estimates.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Supply

open Fejer Net Residue Cell Edge Orders Balance

def Lower (t η δ e : ℝ) (z : Quad) :=
  ∀ (E : ℕ) [NeZero E] (K : ℝ), 0 ≤ K →
    ∃ᶠ T : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
      charge (indicator t η δ z E T) (Edge.wave (N:=N) (thinBox T)) ≤ K * sizeTwo T →
      -e * sizeTwo T ≤ remainder t η δ z E T N

def Upper (t η δ a : ℝ) (z : Quad) (m : Level) (E : ℕ) [NeZero E] [DecidableEq (Residue.Ring m)] :=
  ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N → T.factorial ∣ N →
    slice_bound t η δ a z m E T N rms ∧
    ∀ j : Orders.Label E, slice_bound t η δ (-100*a) z m E T N (Budget.single j)

lemma commensurate (T : ℕ) :
    ∃ᶠ N : ℕ in atTop, 32*T < N ∧ T.factorial ∣ N := by
  rw [frequently_atTop]
  intro k
  have h := Nat.le_mul_of_pos_right (k+32*T+1) (Nat.factorial_pos T)
  exact ⟨(k+32*T+1)*T.factorial,by omega,by omega,dvd_mul_left _ _⟩

variable {t η δ e a s : ℝ} {z : Quad} {m : Level} {E : ℕ} [NeZero m] [NeZero E]
    [DecidableEq (Residue.Ring m)] [Fintype (Residue.Ring m)]

omit [DecidableEq (Residue.Ring m)] [Fintype (Residue.Ring m)] in
lemma lower_size {T : ℕ} (ht : 1 < T) (ha : 0 < a) {D : ℝ}
    (hd : s * (idx m:ℝ) * proportion m ^ 2 ≤ D) :
    -a * (D * budget m T) ≤ -(a * (s * universal)) * sizeTwo T := by
  rw [neg_mul, neg_mul, mul_assoc a]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (degree_budget (level_pos m) ht hd) ha.le)

set_option maxHeartbeats 500000 in
theorem spectral_hit (h₂ : m ≤ Supply.level 2) (r : Root t) (hη : regular η) (hz : z ≠ 0)
    (ha : 0 < a) (ha' : a ≤ 1/1000) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hE : 2 ∣ E) (hM : ∀ y : Expo, residueUnit (modulus m) (y ^ E) = 1)
    (hc : Certified z s) (lo : Lower t η δ (a * (s * universal)) z)
    (hi : Upper t η δ a z m E) : Hit z := by
  obtain ⟨hp,hdg⟩ := hc m E hE hM
  have hh := conditional_hit h₂ r hη hz ha ha' hd' hE hM hp
  have hl := lo E (gateFactor m a δ) (gateFactor_nonneg ha hd)
  obtain ⟨T,hL,hA,hB,ht,hmt⟩ := (hl.and_eventually
    (hh.and (hi.and ((eventually_gt_atTop 1).and (eventually_ge_atTop (idx m)))))).exists
  obtain ⟨N,⟨hN,hn⟩,hL⟩ := ((commensurate T).and_eventually hL).exists
  have h0 : 0 < N := by omega
  let _ : NeZero N := ⟨h0.ne'⟩
  have hmn := Residue.scalar_le ((Nat.dvd_factorial (idx_pos (level_pos m)) hmt).trans hn)
  obtain ⟨hR,hH⟩ := hB N hN hn
  have hm2 := hmt.trans (Nat.le_self_pow (by decide : 2 ≠ 0) T)
  have hm := gate_mass h₂ hE hM hm2 hmn hd (hd'.trans (by norm_num)) hR
  exact hA N hmn (by omega) ((lower_size ht ha hdg).trans (hL hn hm)) hH

end Quartic5.Supply

end
end

section

/-!
Fix the parameters in the order required by the lower and upper bounds.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Supply

open Fejer Orders

def LowerResult (t : ℝ) (z : Quad) :=
  ∀ η : ℝ, regular η → ∀ e : ℝ, 0 < e →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ Lower t η δ e z

def UpperResult (t : ℝ) (z : Quad) :=
  ∃ a : ℝ, 0 < a ∧ a ≤ 1/1000 ∧ ∀ η : ℝ, regular η → 1000*η ≤ a →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
    ∃ R : ℕ, ∀ [NeZero (mainModulus R)] [NeZero (exponent R)]
       [Fintype (Residue.Ring (mainModulus R))] [DecidableEq (Residue.Ring (mainModulus R))],
       Upper t η δ a z (mainModulus R) (exponent R)

theorem from_bands {t : ℝ} {z : Quad} (r : Root t) (hz : z ≠ 0)
    (hev : Parity z) (lo : LowerResult t z) (hi : UpperResult t z) : Hit z := by
  obtain ⟨s,hs,hc⟩ := certified hz hev
  obtain ⟨a,ha,ha',hi'⟩ := hi
  let η := a/2000
  have hη : regular η := ⟨by unfold η; positivity, by unfold η; linarith⟩
  have hs' : 0 < a * (s * universal) := mul_pos ha (mul_pos hs universal_pos)
  obtain ⟨δ,hd,hd',hl⟩ := lo η hη _ hs'
  obtain ⟨R,hu⟩ := hi' η hη (by unfold η; linarith) δ hd hd'
  let _ : NeZero (mainModulus R) := ⟨(mainModulus_pos R).ne'⟩
  let _ : NeZero (exponent R) := ⟨(exponent_pos R).ne'⟩
  let _ : Finite (Residue.Ring (mainModulus R)) := Residue.finite _
  let _ : Fintype (Residue.Ring (mainModulus R)) := Fintype.ofFinite _
  exact spectral_hit (mainModulus_two R) r hη hz ha ha' hd hd' (exponent_even R) (powers R) hc hl hu

theorem representation
    (lo : ∀ {t : ℝ} {z : Quad}, Root t → z ≠ 0 → LowerResult t z)
    (hi : ∀ {t : ℝ} {z : Quad}, Root t → z ≠ 0 → UpperResult t z) :
    ∀ z : Quad, Parity z → Hit z := by
  obtain ⟨t,r⟩ := root_exists
  intro z hev
  by_cases hz : z = 0
  · exact hz.symm ▸ hit_zero
  exact from_bands r hz hev (lo r hz) (hi r hz)

end Quartic5.Supply

end
end
