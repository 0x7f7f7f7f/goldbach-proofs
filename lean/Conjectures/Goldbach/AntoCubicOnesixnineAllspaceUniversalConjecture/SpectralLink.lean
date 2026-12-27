import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.MetricFacts
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.BoxControl
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.UnitPrimes
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.MarkTheory
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.GraphTransfer

section

/-!
A common lift for each occupied label gives an inner box for every translate.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Supply

open Fejer Net Residue Cell Edge Orders

variable {m N T E : ℕ} {t η : ℝ} {H : Type} [CommGroup H]

lemma pool3_nonempty (r : Root t) (hη : regular η) (ht : 2 ≤ T) :
    (pool3 t η T).Nonempty := by
  rw [← card_pos,pool3_card]
  exact r.pool_pos hη ht

lemma pool3_short (r : Root t) (hη : regular η) (z : Triple) :
    ∀ᶠ T : ℕ in atTop, ∀ v ∈ pool3 t η T, ‖prod v z‖ ≤ (pad η T:ℝ) := by
  filter_upwards [r.pool_short hη z] with T h v hv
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
    (t η : ℝ) (z : Triple) (ht : m ≤ T^2) (hn : m ∣ N) :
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

theorem actual_surround {z : Triple} {q : Expo →* H} (ht : 0 < T) (hp : m ≤ T^2)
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
      · rw [Cubic169.metric_neg]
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

end Cubic169.Supply

end
end

section

/-!
Pass from continuous marked bounds to simultaneous inequalities on all finite frequencies.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Supply

open Fejer Net Residue Cell Edge Orders

variable {m E : ℕ} {t η a : ℝ} {z : Triple}

lemma finite_cost_bound {H : Type} [CommGroup H] [Fintype H] [DecidableEq H]
    (r : Root t) (hη : regular η) {q : Expo →* H} (hq : Function.Surjective q)
    (hz : z ≠ 0) {c : (H → ℂ) → ℝ} (hc : Marked.Cost q c) (ha : 0 < a) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (ξ : Freq N),
      c (adjusted z (poolLabel q) (pool3 t η T) ξ) ≤ 1+a := by
  let _ : TopologicalSpace H := ⊥
  let _ : DiscreteTopology H := ⟨rfl⟩
  let _ : MeasurableSpace H := borel H
  let _ : BorelSpace H := ⟨rfl⟩
  have h := Marked.cost_ready r q hq (show 0 < 1 by decide) hz hc ha
  filter_upwards [r.finite_cost hη q z hc.cont h ha] with T ht N hn ξ
  exact (ht N ξ).le

variable [NeZero m] [NeZero E] [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)]
  {Q : Type} {u : Orders.Label E → Residue.Ring m}

omit [NeZero m] in
theorem all_expense (r : Root t) (hη : regular η) (hz : z ≠ 0) (ha : 0 < a)
    (P : Packing (supportSet m) u (Covers.allow (labelMap E)) Q) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (ξ : Freq N), ∀ i ∈ P.posts,
      P.expense i (adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ) ≤ 1+a := by
  have h := P.posts.eventually_all.mpr fun _ hi =>
    finite_cost_bound r hη (labelMap_surjective E) hz (P.expense_cost hi) ha
  filter_upwards [h] with T hT N hn ξ i hi
  exact hT i hi N ξ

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

end Cubic169.Supply

end
end

section

/-!
Reduction to two spectral bounds for a fixed pool, with all geometric and main terms discharged.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Supply

open Fejer Net Residue Cell Edge Orders Balance

variable {m E N : ℕ} {t η a ε δ : ℝ} {z : Triple} [NeZero E] [NeZero m]
    [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)] {Q : Type}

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

omit [NeZero m] in
lemma high_transfer {T : ℕ} [NeZero N] (hn : m ∣ N) {u : Orders.Label E → Residue.Ring m}
    (P : Packing (supportSet m) u (Covers.allow (labelMap E)) Q)
    (hh : ∀ i ∈ P.posts, slice_bound t η δ a z m E T N (P.expense i)) :
    ∀ i ∈ P.posts,
      charge (P.atPost δ (actual t η z (labelMap E) T hn) i)
        ((actual t η z (labelMap E) T hn).FX (P.owner i)) ≤ (2+a)*budget m T := by
  intro i hi
  have hf : (actual t η z (labelMap E) T hn).FX (P.owner i) =
      Edge.wave (Cell.part (res m) (primeBox T) (P.owner i)) := by
    funext ξ
    rw [Trial.FX,actual_r]
    rfl
  rw [hf]
  exact hh i hi _ (in_support.mp (P.owner_mem hi))

omit [NeZero m] [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)] in
lemma low_identity {N T : ℕ} [NeZero N] (hn : m ∣ N) :
    remainder t η δ z E T N =
      let s := actual t η z (labelMap E) T hn
      charge ((1-s.a δ)*s.m) s.f := by
  unfold remainder indicator Trial.a Trial.f Trial.m
  rfl

set_option maxHeartbeats 400000 in
theorem conditional_hit (r : Root t) (hη : regular η) (hz : z ≠ 0)
    (ha : 0 < a) (he : 100*a ≤ ε) (hd : δ ≤ 1/2)
    (hE : 2 ∣ E) (hM : ∀ y : Expo, residueUnit (modulus m) (y ^ E) = 1)
    (P : Packing (supportSet m) (Covers.displace hE hM z) (Covers.allow (labelMap E)) Q)
    (hp : 0 < degree (supportSet m) (Covers.displace hE hM z))
    (hw : ε * degree (supportSet m) (Covers.displace hE hM z) ≤ ∑ c ∈ P.C, P.wt c) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], m ∣ N → 4*T < N →
      -a*(degree (supportSet m) (Covers.displace hE hM z) * budget m T) ≤
        remainder t η δ z E T N →
      (∀ i ∈ P.posts, slice_bound t η δ a z m E T N (P.expense i)) →
      Hit z := by
  obtain ⟨v,hv,hva,hvD⟩ := Net.tolerance (supportSet m) (show 0 < a/3 by positivity) hp
  have hj : ((supportSet m).card:ℝ)*v ≤ a*degree (supportSet m) (Covers.displace hE hM z) :=
    hvD.trans (mul_le_mul_of_nonneg_right (show a/3 ≤ a by linarith only [ha]) hp.le)
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 2,
    pool3_short r hη z,actual_counts (m:=m) hη.1 ha hv hva t z (labelMap E),
    all_expense r hη hz ha P] with T htm ht hshort hw' hcap N _ hn hN hlo hhi
  have ht' : 1 < T := ht
  have ht0 : 0 < T := lt_trans Nat.zero_lt_one ht'
  have hmt := htm.trans (Nat.le_self_pow (by decide : 2 ≠ 0) T)
  have hu := pool3_nonempty r hη ht
  have hs := actual_valid hE hM t η z hmt hn
  obtain ⟨l,hsu⟩ := actual_surround ht0 hmt hη hn hN hshort hs
  have hc := rate_pos (NeZero.pos m) ht'
  have hC := budget_pos (NeZero.pos m) ht'
  have hva' : v ≤ a := by linarith only [hva,ha]
  rw [low_identity hn] at hlo
  have hyp := high_transfer hn P hhi
  have with_score := P.scored (δ:=δ) (a:=a) (ε:=ε) (v:=v) (C:=budget m T)
    hs hsu (hw' N hn) hc hu hj hva' hd hC ha he hp hw
    (actual_degree hE hM z) (hcap N) hlo hyp
  exact hit_from_score ht0 hN hη hshort with_score

end Cubic169.Supply

end
end

section

/-!
Rescale the main term on a common logarithmic scale, independent of the modulus.
-/

open Finset Filter NumberField
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Supply

open Residue Real Cell Net Cubic169.Field

def primeCap : ℝ := 2 * constant 1

lemma primeCap_pos : 0 < primeCap := mul_pos zero_lt_two (constant_pos Nat.one_pos)

theorem prime_upper :
    ∀ᶠ T : ℕ in atTop, ((primeBox T).card:ℝ) ≤ primeCap * (volume T / log T) := by
  have e : ∀ y, res 1 y = 1 := by
    obtain ⟨u,hu⟩ := res_onto 1 1
    exact fun y => ((res_eq _ _ _).mpr (by simp [congruent])).trans hu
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
def factor (m : ℕ) := constant m ^ 2 / (m:ℝ)^3
def universal : ℝ := ((3 * dedekindZeta_residue K)⁻¹)^2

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
    ((m:ℝ)^3 * proportion m ^ 2) * factor m = universal := by
  have hp := proportion_pos hm
  have hk := dedekindZeta_residue_pos K
  unfold factor constant universal
  field_simp

lemma degree_budget {m T : ℕ} (hm : 0 < m) (ht : 1 < T) {s D : ℝ}
    (hs : s * (m:ℝ)^3 * proportion m ^ 2 ≤ D) :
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

end Cubic169.Supply

end
end

section

/-!
Choose a residue graph with density and cycle savings uniform over the exponent.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Supply

open Fejer Net Residue Cell Edge Orders

def Certified (z : Triple) (s ε : ℝ) := ∀ (m E : ℕ) [NeZero m] [NeZero E]
    [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)]
    (he : 2 ∣ E) (hM : ∀ y : Expo, residueUnit (modulus m) (y ^ E) = 1),
    let d := degree (supportSet m) (Covers.displace he hM z)
    0 < d ∧ s * (m:ℝ)^3 * proportion m ^ 2 ≤ d ∧
    ∃ P : Packing (supportSet m) (Covers.displace he hM z) (Covers.allow (labelMap E))
        (Residue.Ring m × Covers.Draw (Orders.Label E)), ε * d ≤ ∑ c ∈ P.C, P.wt c

theorem certified {z : Triple} (hz : z ≠ 0) :
    ∃ s ε : ℝ, 0 < s ∧ 0 < ε ∧ Certified z s ε := by
  obtain ⟨s,U,ε,hs,hU,hε,h⟩ := Covers.uniform_cover hz
  refine ⟨s,ε,hs,hε,?_⟩
  intro m E _ _ _ _ he hM
  have hp := h m E he hM
  dsimp only at hp ⊢
  have heq : univ.filter (IsUnit : Residue.Ring m → Prop) = supportSet m := by
    ext x
    simp only [in_support, mem_filter, mem_univ, true_and]
  have hcard : (Fintype.card (Residue.Ring m):ℝ) = (m:ℝ)^3 := by
    rw [← Nat.card_eq_fintype_card,ring_card,Nat.cast_pow]
  rw [heq,support_density,hcard] at hp
  have hm := NeZero.pos m
  have hρ := proportion_pos hm
  have hd : 0 < s * (m:ℝ)^3 * proportion m ^ 2 := by positivity
  exact ⟨hd.trans_le hp.1,hp.1,hp.2.2⟩

theorem powers (R : ℕ) :
    ∀ y : Expo, residueUnit (modulus (mainModulus R)) (y ^ exponent R) = 1 :=
  (poweredOrder_eq_one_iff _ _).mp (poweredOrder_mainModulus R)

end Cubic169.Supply

end
end

section

/-! The three kinds of uniform costs needed at the individual vertices. -/

noncomputable section
namespace Cubic169.Fejer

variable {L : Type} [Fintype L]

def Shape (c : (L → ℂ) → ℝ) : Prop :=
  (∃ h, c = Budget.single h) ∨ (∃ f, c = Budget.circle f) ∨ c = Cell.rms

theorem Shape.major {c : (L → ℂ) → ℝ} (hc : Shape c) (b : L → ℂ) : Cell.rms b ≤ c b := by
  rcases hc with ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl
  · exact le_max_left _ _
  · exact le_max_left _ _
  · exact le_rfl

end Cubic169.Fejer

end
end

section

/-!
The total energy above the marked threshold is bounded by combining the residue slices.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Supply

open Fejer Net Residue Cell Edge Orders Balance

variable {m E N T : ℕ} {t η δ a : ℝ} {z : Triple} [NeZero E] [NeZero N]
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
    (ht : m ≤ T^2) (hn : m ∣ N) (t η δ : ℝ) (z : Triple) :
    charge (indicator t η δ z E T) (Edge.wave (N:=N) (primeBox T)) =
      ∑ x ∈ supportSet m, charge (indicator t η δ z E T)
        (Edge.wave (N:=N) (Cell.part (res m) (primeBox T) x)) := by
  have hs := actual_valid he hM t η z ht hn
  refine Twist.disjoint (Residue.project hn) (supportSet m) (indicator t η δ z E T)
    ?_ _ (fun ξ x => Edge.wave (Cell.part (res m) (primeBox T) x) ξ) ?_
  · intro ξ u
    exact gate_turn _ _ _ _ _ _ hs.step ξ u
  · intro ξ u
    rw [Cell.wave_turn (Residue.project hn) (supportSet m) (primeBox T) hs.p,project_comp]
    rfl

def gateFactor (m : ℕ) [Fintype (Residue.Ring m)] (a δ : ℝ) :=
  ((supportSet m).card:ℝ) * ((2+a)*factor m) / δ

omit [DecidableEq (Residue.Ring m)] in
lemma gateFactor_nonneg [NeZero m] (ha : 0 < a) (hd : 0 < δ) :
    0 ≤ gateFactor m a δ := by
  have := factor_pos (NeZero.pos m)
  unfold gateFactor
  positivity

theorem gate_mass [NeZero m] (he : 2 ∣ E)
    (hM : ∀ y : Expo, residueUnit (modulus m) (y ^ E) = 1)
    (ht : m ≤ T^2) (hn : m ∣ N) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hr : slice_bound t η δ a z m E T N rms) :
    charge (indicator t η δ z E T) (Edge.wave (N:=N) (primeBox T)) ≤
      gateFactor m a δ * sizeTwo T := by
  rw [gate_mass_sum he hM ht hn,gateFactor,div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ δ,
    mul_sum]
  refine le_trans (sum_le_sum (fun x hx => gate_mass_local hd' x (in_support.mp hx) hr)) ?_
  rw [sum_const,nsmul_eq_mul,budget_eq]
  exact le_of_eq (by ring)

variable {Q : Type} {u : Orders.Label E → Residue.Ring m}

theorem expense_shape (P : Packing (supportSet m) u (Covers.allow (labelMap E)) Q)
    (i : Packing.Post (Residue.Ring m) (Orders.Label E) Q) : Shape (P.expense i) := by
  rcases i with ⟨e,j⟩ | ⟨r,i⟩
  · exact Or.inl ⟨e.2,rfl⟩
  · exact Or.inr (Or.inl ⟨fun k => (P.path r k).2,rfl⟩)

end Cubic169.Supply

end
end

section

/-!
A common choice of the two integer scales for all labels and all spectral estimates.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Supply

open Fejer Net Residue Cell Edge Orders Balance

def Lower (t η δ e : ℝ) (z : Triple) :=
  ∀ (E : ℕ) [NeZero E] (K : ℝ), 0 ≤ K →
    ∃ᶠ T : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
      charge (indicator t η δ z E T) (Edge.wave (N:=N) (primeBox T)) ≤ K * sizeTwo T →
      -e * sizeTwo T ≤ remainder t η δ z E T N

def Upper (t η δ a : ℝ) (z : Triple) (m E : ℕ) [NeZero E] [DecidableEq (Residue.Ring m)] :=
  ∀ c : (Orders.Label E → ℂ) → ℝ, Shape c → Marked.Cost (labelMap E) c →
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N → m ∣ N →
      slice_bound t η δ a z m E T N c

lemma commensurate (T : ℕ) :
    ∃ᶠ N : ℕ in atTop, 32*T < N ∧ T.factorial ∣ N := by
  rw [frequently_atTop]
  intro k
  have h := Nat.le_mul_of_pos_right (k+32*T+1) (Nat.factorial_pos T)
  exact ⟨(k+32*T+1)*T.factorial,by omega,by omega,dvd_mul_left _ _⟩

variable {t η δ e a s ε : ℝ} {z : Triple} {m E : ℕ} [NeZero m] [NeZero E]
    [DecidableEq (Residue.Ring m)] [Fintype (Residue.Ring m)]

omit [NeZero m] in
lemma upper_all (h : Upper t η δ a z m E)
    {Q : Type} {u : Orders.Label E → Residue.Ring m}
    (P : Packing (supportSet m) u (Covers.allow (labelMap E)) Q) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N → m ∣ N →
      slice_bound t η δ a z m E T N rms ∧
      ∀ i ∈ P.posts, slice_bound t η δ a z m E T N (P.expense i) := by
  have hr := h rms (Or.inr (Or.inr rfl)) (Budget.quadratic _)
  have hp := P.posts.eventually_all.mpr fun i hi =>
    h (P.expense i) (expense_shape P i) (P.expense_cost hi)
  filter_upwards [hr,hp] with T hr hp N _ hN hm
  exact ⟨hr N hN hm,fun i hi => hp i hi N hN hm⟩

omit [DecidableEq (Residue.Ring m)] [Fintype (Residue.Ring m)] in
lemma lower_size {T : ℕ} (ht : 1 < T) (ha : 0 < a) {D : ℝ}
    (hd : s * (m:ℝ)^3 * proportion m ^ 2 ≤ D) :
    -a * (D * budget m T) ≤ -(a * (s * universal)) * sizeTwo T := by
  rw [neg_mul, neg_mul, mul_assoc a]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (degree_budget (NeZero.pos m) ht hd) ha.le)

set_option maxHeartbeats 500000 in
theorem spectral_hit (r : Root t) (hη : regular η) (hz : z ≠ 0)
    (ha : 0 < a) (he : 100*a ≤ ε) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hE : 2 ∣ E) (hM : ∀ y : Expo, residueUnit (modulus m) (y ^ E) = 1)
    (hc : Certified z s ε) (lo : Lower t η δ (a * (s * universal)) z)
    (hi : Upper t η δ a z m E) : Hit z := by
  obtain ⟨hp,hdg,P,hw⟩ := hc m E hE hM
  have hh := conditional_hit r hη hz ha he hd' hE hM P hp hw
  have hl := lo E (gateFactor m a δ) (gateFactor_nonneg ha hd)
  obtain ⟨T,hL,hA,hB,ht,hmt⟩ := (hl.and_eventually
    (hh.and ((upper_all hi P).and ((eventually_gt_atTop 1).and (eventually_ge_atTop m))))).exists
  obtain ⟨N,⟨hN,hn⟩,hL⟩ := ((commensurate T).and_eventually hL).exists
  have h0 : 0 < N := by omega
  let _ : NeZero N := ⟨h0.ne'⟩
  have hmn := (Nat.dvd_factorial (NeZero.pos m) hmt).trans hn
  obtain ⟨hR,hH⟩ := hB N hN hmn
  have hm2 := hmt.trans (Nat.le_self_pow (by decide : 2 ≠ 0) T)
  have hm := gate_mass hE hM hm2 hmn hd (hd'.trans (by norm_num)) hR
  exact hA N hmn (by omega) ((lower_size ht ha hdg).trans (hL hn hm)) hH

end Cubic169.Supply

end
end

section

/-!
Fix the parameters in the order required by the lower and upper bounds.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Cubic169.Supply

open Fejer Orders

def LowerResult (t : ℝ) (z : Triple) :=
  ∀ η : ℝ, regular η → ∀ e : ℝ, 0 < e →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ Lower t η δ e z

def UpperResult (t : ℝ) (z : Triple) :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ η : ℝ, regular η → 1000*η ≤ a →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
    ∃ R : ℕ, ∀ [NeZero (mainModulus R)] [NeZero (exponent R)]
       [Fintype (Residue.Ring (mainModulus R))] [DecidableEq (Residue.Ring (mainModulus R))],
       Upper t η δ a z (mainModulus R) (exponent R)

theorem from_bands {t : ℝ} {z : Triple} (r : Root t) (hz : z ≠ 0)
    (lo : LowerResult t z) (hi : UpperResult t z) : Hit z := by
  obtain ⟨s,ε,hs,hε,hc⟩ := certified hz
  let a := min 1 (ε/100)
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha' : a ≤ 1 := min_le_left _ _
  have hε' : 100*a ≤ ε := by linarith only [show a ≤ ε/100 from min_le_right _ _]
  let η := a/2000
  have hη : regular η := ⟨by unfold η; positivity, by unfold η; linarith⟩
  have hs' : 0 < a * (s * universal) := mul_pos ha (mul_pos hs universal_pos)
  obtain ⟨δ,hd,hd',hl⟩ := lo η hη _ hs'
  obtain ⟨R,hu⟩ := hi a ha ha' η hη (by unfold η; linarith) δ hd hd'
  let _ : NeZero (mainModulus R) := ⟨(mainModulus_pos R).ne'⟩
  let _ : NeZero (exponent R) := ⟨(exponent_pos R).ne'⟩
  let _ : Finite (Residue.Ring (mainModulus R)) := Residue.finite _
  let _ : Fintype (Residue.Ring (mainModulus R)) := Fintype.ofFinite _
  exact spectral_hit r hη hz ha hε' hd hd' (exponent_even R) (powers R) hc hl hu

theorem representation
    (lo : ∀ {t : ℝ} {z : Triple}, Root t → z ≠ 0 → LowerResult t z)
    (hi : ∀ {t : ℝ} {z : Triple}, Root t → z ≠ 0 → UpperResult t z) :
    ∀ z : Triple, Hit z := by
  obtain ⟨t,r⟩ := root_exists
  intro z
  by_cases hz : z = 0
  · exact hz.symm ▸ hit_zero
  exact from_bands r hz (lo r hz) (hi r hz)

end Cubic169.Supply

end
end
