import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.SupplyCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.CoversCM
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.MainEstimate

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SpectralLink in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


section

/-!
A common lift for each occupied label gives an inner box for every translate.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Supply

open Fejer Net Residue Cell Edge Orders

variable {m N T E : ℕ} {t η : ℝ} {H : Type} [CommGroup H]

lemma pool3_nonempty (r : Root t) (hη : regular η) (ht : 2 ≤ T) :
    (pool3 t η T).Nonempty := by
  rw [← card_pos,pool3_card]
  exact r.primary_pos hη ht

lemma pool3_short (r : Root t) (hη : regular η) (z : Triple) :
    ∀ᶠ T : ℕ in atTop, ∀ v ∈ pool3 t η T, ‖prod v z‖ ≤ (pad η T:ℝ) := by
  filter_upwards [Root.primary_short r hη z] with T h v hv
  obtain ⟨g,hg,rfl⟩ := mem_pool3.mp hv
  exact (h g hg).trans (Nat.le_ceil _)

omit [CommGroup H] in
lemma pick_lift (U : Finset Triple) (z : Triple) (q : Triple → H) {D : ℝ}
    (h : ∀ y ∈ U, ‖prod y z‖ ≤ D) {u : H → Residue.Ring m}
    (hl : ∀ y ∈ U, res m (prod y z) = u (q y)) :
    ∃ l : H → Triple, ∀ v ∈ U,
      ‖Cell.liftDiff z q l v‖ ≤ 2*D ∧ res m (Cell.liftDiff z q l v) = 0 := by
  let p := fun i : H => ∃ y ∈ U, q y = i
  let l : H → Triple := fun i => if hi : p i then prod hi.choose z else 0
  refine ⟨l,fun v hv => ?_⟩
  have hi : p (q v) := ⟨v,hv,rfl⟩
  have hy := hi.choose_spec
  rw [Cell.liftDiff,show l (q v) = prod hi.choose z from dite_eq_left hi]
  constructor
  · exact (norm_sub_le _ _).trans ((add_le_add (h v hv) (h _ hy.1)).trans_eq (two_mul D).symm)
  · rw [map_sub,hl _ hv,hl _ hy.1,hy.2,sub_self]

lemma step_label (he : 2 ∣ E) (hM : ∀ a : Expo, residueUnit (modulus m) (a ^ E) = 1)
    (z : Triple) {v : Triple} (hv : v ∈ pool3 t η T) :
    res m (prod v z) = Covers.displace he hM z (poolLabel (labelMap E) v) := by
  obtain ⟨a,_,rfl⟩ := mem_pool3.mp hv
  rw [poolLabel_eq, Covers.displace_label]

lemma bulk_mem {x : Residue.Ring m} {y : Triple} :
    y ∈ bulk m T x ↔ ‖y‖ ≤ (T:ℝ) ∧ res m y = x := by
  simp only [bulk,Cell.part,mem_filter,box_mem]

variable [NeZero m] [NeZero N] [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)]

omit [DecidableEq (Residue.Ring m)] in
theorem actual_valid (he : 2 ∣ E) (hM : ∀ a : Expo, residueUnit (modulus m) (a ^ E) = 1)
    (t η : ℝ) (z : Triple) (ht : m ≤ T^4) (hn : m ∣ N) :
    (actual t η z (labelMap E) T hn).Valid (supportSet m) (Covers.displace he hM z) := by
  constructor
  · intro y hy
    rw [in_support]
    exact (project_reduce hn y).symm ▸ primeBox_unit (NeZero.pos m) ht hy
  · intro y hy
    rw [in_support]
    exact (project_reduce hn y).symm ▸ (outer_mem.mp hy).2
  · intro v hv
    exact (project_reduce hn (prod v z)).trans (step_label he hM z hv)

omit [NeZero m] [Fintype (Residue.Ring m)] in
lemma surrounding_point {x : Residue.Ring m} (hx : IsUnit x) {D : ℕ} (hd : D ≤ T)
    {y : Triple} (hy : y ∈ bulk m (T-D) x) {d : Triple} (hn : ‖d‖ ≤ 2*(D:ℝ))
    (hr : res m d = 0) :
    y + d ∈ Cell.part (res m) (outer m (T+D)) x := by
  obtain ⟨hb,hx'⟩ := bulk_mem.mp hy
  have hr' : res m (y+d) = x := by rw [map_add,hr,add_zero,hx']
  refine mem_filter.mpr ⟨outer_mem.mpr ⟨(norm_add_le _ _).trans ?_,hr'.symm ▸ hx⟩,hr'⟩
  rw [Nat.cast_sub hd] at hb
  rw [Nat.cast_add]
  linarith

theorem actual_surround {z : Triple} {q : Expo →* H} (ht : 0 < T) (hp : m ≤ T^4)
    (hη : regular η) (hn : m ∣ N) (hN : 4*T < N)
    (hshort : ∀ v ∈ pool3 t η T, ‖prod v z‖ ≤ (pad η T:ℝ)) {u : H → Residue.Ring m}
    (hs : (actual t η z q T hn).Valid (supportSet m) u) :
    ∃ l : H → Triple, Surround (actual t η z q T hn) (supportSet m)
      ((T+pad η T:ℕ):ℝ) (padCost m T (pad η T)) l (bulk m (T-pad η T)) := by
  have hD := pad_le hη.1 ht
  have hres : ∀ v ∈ pool3 t η T, res m (prod v z) = u (poolLabel q v) :=
    fun v hv => (project_reduce hn _).symm.trans (hs.step v hv)
  obtain ⟨l,hl⟩ := pick_lift _ _ _ hshort hres
  refine ⟨l,⟨?_,fun _ hy => (outer_mem.mp hy).1,?_,?_,?_,?_⟩⟩
  · intro y hy
    exact outer_mem.mpr ⟨(primeBox_mem.mp hy).1.trans (Nat.cast_le.mpr (Nat.le_add_right _ _)),
      primeBox_unit (NeZero.pos m) hp hy⟩
  · exact_mod_cast (show 2*(T+pad η T) < N by omega)
  · intro y hy g hg d hd h
    rw [actual_r] at h
    have hr : ‖d‖ ≤ (pad η T:ℝ) := by
      rcases hd with rfl | rfl
      · exact hshort g hg
      · rw [NineCM.metric_neg]
        exact hshort g hg
    refine outer_mem.mpr ⟨(norm_add_le _ _).trans ?_,?_⟩
    · rw [Nat.cast_add]
      exact add_le_add (primeBox_mem.mp hy).1 hr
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
      (le_add_of_nonneg_right (Nat.cast_nonneg m)) (by positivity))

end NineCM.Supply

end
end

section

/-!
Pass from continuous marked bounds to simultaneous inequalities on all finite frequencies.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Supply

open Fejer Net Residue Cell Edge Orders

variable {m E : ℕ} {t η a : ℝ} {z : Triple}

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
    (z : Triple) (h : Orders.Label E) :
    Overlap.arcs (supportSet m) (Covers.displace he hM z h) =
      degree (supportSet m) (Covers.displace he hM z) :=
  by
    exact calc_degree (S:=supportSet m) (H:=Orders.Label E) (fun _ => in_support) (res m z)
      (fun x => labelUnit E he (modulus m) hM x) h

theorem hit_from_score {T N : ℕ} [NeZero N] (ht : 0 < T) (hn : 4*T < N)
    (hη : regular η) (hshort : ∀ v ∈ pool3 t η T, ‖prod v z‖ ≤ (pad η T:ℝ))
    (h : 0 < score N (primeBox T) (pool3 t η T) z) : Hit z := by
  apply hit_box (primeBox_sub T) _ (by omega) h
  intro v hv
  refine ⟨?_,(hshort v hv).trans (Nat.cast_le.mpr (pad_le hη.1 ht))⟩
  obtain ⟨g,_,rfl⟩ := mem_pool3.mp hv
  exact unitVec_norm g

end NineCM.Supply

end
end

section

/-!
Reduction to two spectral bounds for a fixed pool, with all geometric and main terms discharged.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Supply

open Fejer Net Residue Cell Edge Orders Balance

variable {m E N : ℕ} {t η a δ : ℝ} {z : Triple} [NeZero E] [NeZero m]
    [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)]

def indicator (t η δ : ℝ) (z : Triple) (E T : ℕ) [NeZero E] [NeZero N] (ξ : Freq N) :=
  gate δ (adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ)

def remainder (t η δ : ℝ) (z : Triple) (E T N : ℕ) [NeZero E] [NeZero N] :=
  charge ((1 - indicator t η δ z E T) * Edge.symbol z (pool3 t η T))
    (Edge.wave (N:=N) (primeBox T))

def rated (t η δ : ℝ) (z : Triple) (E T : ℕ) [NeZero E] [NeZero N]
    (c : (Orders.Label E → ℂ) → ℝ) (ξ : Freq N) :=
  indicator t η δ z E T ξ * min 1 (c (adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ))

def slice_bound (t η δ a : ℝ) (z : Triple) (m E T N : ℕ) [NeZero E] [NeZero N]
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
lemma high_transfer {T : ℕ} [NeZero N] (hn : m ∣ N) (ha : 0 < a)
    (hB : 0 < budget m T) (u : Orders.Label E → Residue.Ring m)
    (hh : ∀ j, slice_bound t η δ (-100*a) z m E T N (Budget.single j)) :
    ∀ i ∈ posts (supportSet m) u,
      charge (atPost a δ (actual t η z (labelMap E) T hn) i)
        ((actual t η z (labelMap E) T hn).FX (owner u i)) ≤ (2-90*a)*budget m T := by
  intro i hi
  have hf : (actual t η z (labelMap E) T hn).FX (owner u i) =
      Edge.wave (Cell.part (res m) (primeBox T) (owner u i)) := by
    funext ξ
    rw [Trial.FX,actual_r]
    rfl
  rw [hf]
  have h := hh i.1.2 _ (in_support.mp (owner_mem hi))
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
lemma low_identity {N T : ℕ} [NeZero N] (hn : m ∣ N) :
    remainder t η δ z E T N =
      let s := actual t η z (labelMap E) T hn
      charge ((1-s.a δ)*s.m) s.f := by
  unfold remainder indicator Trial.a Trial.f Trial.m
  rfl

end NineCM.Supply
end
end

section

/-!
Rescale the main term on a common logarithmic scale, independent of the modulus.
-/

open Finset Filter NumberField
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Supply

open Residue Real Cell Net NineCM.Field

def primeCap : ℝ := 2 * constant 1

lemma primeCap_pos : 0 < primeCap := mul_pos zero_lt_two (constant_pos Nat.one_pos)

theorem prime_upper :
    ∀ᶠ T : ℕ in atTop, ((primeBox T).card:ℝ) ≤ primeCap * (volume T / log T) := by
  have e : ∀ y, res 1 y = 1 := by
    obtain ⟨u,hu⟩ := res_onto 1 1
    exact fun y => ((res_eq _ _ _).mpr (by simp [congruent,Cubic81.Supply.congruent])).trans hu
  have h := cut_relative Nat.one_pos (isUnit_one : IsUnit (1 : Residue.Ring 1))
  filter_upwards [eventually_gt_atTop 1,h.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
    with T ht hh
  have hp := (div_lt_iff₀ (mul_pos (rate_pos Nat.one_pos ht) (share_pos Nat.one_pos T))).mp hh
  have he : Cell.part (res 1) (primeBox T) 1 = primeBox T :=
    filter_true_of_mem fun y _ => e y
  rw [he] at hp
  refine hp.le.trans_eq ?_
  simp only [primeCap,rate,share,Nat.cast_one,one_pow,div_one]
  ring

def sizeTwo (T : ℕ) := volume T / log T ^ 2
def factor (m : ℕ) := constant m ^ 2 / (m:ℝ)^6
def universal : ℝ := ((6 * dedekindZeta_residue K)⁻¹)^2

lemma sizeTwo_pos {T : ℕ} (ht : 1 < T) : 0 < sizeTwo T :=
  div_pos (volume_pos T) (sq_pos_of_pos (log_pos (by exact_mod_cast ht)))

lemma factor_pos {m : ℕ} (hm : 0 < m) : 0 < factor m :=
  div_pos (sq_pos_of_pos (constant_pos hm)) (by positivity)

lemma universal_pos : 0 < universal := by
  have ha := dedekindZeta_residue_pos K
  unfold universal
  positivity

lemma budget_eq (m T : ℕ) : budget m T = factor m * sizeTwo T := by
  unfold budget factor sizeTwo rate share
  rw [div_pow]
  ring

lemma cancel_classes {m : ℕ} (hm : 0 < m) :
    ((m:ℝ)^6 * proportion m ^ 2) * factor m = universal := by
  have hp := proportion_pos hm
  have hk := dedekindZeta_residue_pos K
  unfold factor constant universal
  field_simp

lemma degree_budget {m T : ℕ} (hm : 0 < m) (ht : 1 < T) {s D : ℝ}
    (hs : s * (m:ℝ)^6 * proportion m ^ 2 ≤ D) :
    s * universal * sizeTwo T ≤ D * budget m T := by
  rw [budget_eq,← mul_assoc,← cancel_classes hm]
  apply mul_le_mul_of_nonneg_right _ (sizeTwo_pos ht).le
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (factor_pos hm).le

lemma support_density (m : ℕ) [NeZero m] [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)] :
    Covers.density (supportSet m) = proportion m := by
  have he : supportSet m = univ.filter (IsUnit : Residue.Ring m → Prop) := by
    ext x
    simp only [in_support,mem_filter,mem_univ,true_and]
  rw [he]
  exact Covers.units_density m

end NineCM.Supply

end
end

section

/-!
Choose a residue graph with a degree lower bound uniform over the exponent.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Supply

open Fejer Net Residue Cell Edge Orders

def Certified (z : Triple) (s : ℝ) := ∀ (m E : ℕ) [NeZero m] [NeZero E]
    [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)]
    (he : 2 ∣ E) (hM : ∀ y : Expo, residueUnit (modulus m) (y ^ E) = 1),
    let d := degree (supportSet m) (Covers.displace he hM z)
    0 < d ∧ s * (m:ℝ)^6 * proportion m ^ 2 ≤ d

theorem certified {z : Triple} (hz : z ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ Certified z s := by
  obtain ⟨s,hs,h⟩ := Covers.uniform_cover hz
  refine ⟨s,hs,?_⟩
  intro m E _ _ _ _ he hM
  have hp := h m E he hM
  dsimp only at hp ⊢
  have heq : univ.filter (IsUnit : Residue.Ring m → Prop) = supportSet m := by
    ext x
    simp only [in_support, mem_filter, mem_univ, true_and]
  have hcard : (Fintype.card (Residue.Ring m):ℝ) = (m:ℝ)^6 := by
    rw [← Nat.card_eq_fintype_card,ring_card,Nat.cast_pow]
  rw [heq,support_density,hcard] at hp
  have hm := NeZero.pos m
  have hρ := proportion_pos hm
  have hd : 0 < s * (m:ℝ)^6 * proportion m ^ 2 := by positivity
  exact ⟨hd.trans_le hp,hp⟩

theorem powers (R : ℕ) :
    ∀ y : Expo, residueUnit (modulus (mainModulus R)) (y ^ exponent R) = 1 :=
  (poweredOrder_eq_one_iff _ _).mp (poweredOrder_mainModulus R)

end NineCM.Supply

end

namespace NineCM.Fejer
export Cubic81.Fejer (Shape lift le_lift lift_nonneg lift_le_one continuous_lift)
end NineCM.Fejer
