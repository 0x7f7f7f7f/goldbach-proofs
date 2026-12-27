import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.MatchDensity
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.TestCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.OverlapCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BlendCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.TotalCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.SignedCM

section

-- SPDX-License-Identifier: Apache-2.0
/- Fix the six sites before choosing the common analytic cutoff. -/

open Finset NumberField Filter Real
open scoped Classical BigOperators Topology
noncomputable section
namespace NineCM.Matching
open NineCM.Field Orders Supply Covers Semi
open Sieve (primeDensity Residues)
variable {D M : ℕ} {I : Ideal O} {x : Residue.Ring M}

open Fejer

lemma prime_divides_late {p : ℕ} (hp : p.Prime) :
    ∀ᶠ R : ℕ in atTop, p ∣ mainModulus R := by
  let A := Cubic81.Field.O ⧸ Cubic81.Supply.modulus p
  let _ : Finite A := Cubic81.Supply.quot_finite hp.pos
  filter_upwards [eventually_ge_atTop (Nat.card Aˣ)] with R hr
  have h : p ∈ Cubic81.Orders.periodPrimes (exponent R) := by
    refine (Cubic81.Orders.mem_periodPrimes (exponent_pos R)).mpr ⟨hp,?_⟩
    apply Cubic81.Orders.poweredOrder_of_dvd (dvd_exponent Nat.card_pos hr)
    rw [Cubic81.Orders.poweredOrder_eq_one_iff]
    intro a
    rw [map_pow]
    exact pow_card_eq_one'
  exact Finset.dvd_prod_of_mem id h

lemma res_late {z : Triple} (hz : z ≠ 0) : ∀ᶠ R : ℕ in atTop, Residue.res (mainModulus R) z ≠ 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes n
  filter_upwards [prime_divides_late hp'] with R hR
  intro he
  have h₁ : ‖z‖ < (mainModulus R : ℝ) :=
    hn.trans_le (Nat.cast_le.mpr (hp.trans (Nat.le_of_dvd (mainModulus_pos R) hR)))
  apply hz
  apply Edge.small_eq_zero h₁
  rw [← map_zero (Edge.reduce _),Residue.reduce_eq,← Residue.res_eq,map_zero,he]

structure Sites (z : Triple) (M : ℕ) where
  left : Fin 3 → Residue.Ring M
  right : Fin 3 → Residue.Ring M
  hu : ∀ i, IsUnit (left i)
  hv : ∀ i, IsUnit (right i)
  active : ∀ d, Residue.res M (orient z d) ≠ 0
  link : ∀ i d, Residue.res M (prod (unitVec (sideLabel (i+d))) (orient z d)) =
    right (i + 2*d) - left i

theorem sites {z : Triple} (hM : 0 < M) (hz : Residue.res M z ≠ 0) : Nonempty (Sites z M) := by
  obtain ⟨b,hb⟩ := CycloNine.centers (ofTriple z) (modulus M) (modulus_ne hM)
  let f := Ideal.Quotient.mk (modulus M)
  refine ⟨⟨fun i => f (b + ofTriple z * CycloNine.blue i),
    fun i => f (b + ofTriple z * CycloNine.red i),
    fun i => (hb i).1, fun i => (hb i).2,?_,?_⟩⟩
  · intro d
    change f (ofTriple (orient z d)) ≠ 0
    rw [of_orient,map_mul]
    have h : IsUnit (f (CycloNine.rot d)) := (CycloNine.wu.pow d.val).map f
    exact (zero_mul_unit _ h.unit).not.mpr hz
  intro i d
  change f (ofTriple _) = _ - _
  rw [← map_sub,ofTriple_mul,unitVec_eval,sideLabel_eq,of_orient]
  apply congrArg f
  rw [add_sub_add_left_eq_sub,← mul_sub,CycloNine.matching]
  ring

namespace Sites

variable {z : Triple} (p : Sites z M)

lemma distinct (i d : Fin 3) : p.left i ≠ p.right (i+2*d) := by
  intro he
  have hh := p.link i d
  rw [he,sub_self,Residue.res_mul,mul_comm] at hh
  have hu : IsUnit (Residue.res M (unitVec (sideLabel (i+d)))) := by
    change IsUnit (Ideal.Quotient.mk (modulus M) (ofTriple _))
    rw [unitVec_eval]
    exact (unitMap _).isUnit.map _
  exact p.active d ((zero_mul_unit _ hu.unit).mp hh)

def domain (i d : Fin 3) : Set Triple :=
  {y | Residue.res M y = p.left i ∨ Residue.res M y = p.right (i+2*d)}

def support [Fintype (Residue.Ring D)] (h : M ∣ D) (i d : Fin 3) :=
  vertices h (p.left i) (p.right (i+2*d))

lemma support_mem [Fintype (Residue.Ring D)] (h : M ∣ D) (i d : Fin 3) (y : Triple) :
    Residue.res D y ∈ p.support h i d ↔ IsUnit (Residue.res D y) ∧ y ∈ p.domain i d := by
  rw [support,vertices_mem,down_res]
  rfl

theorem degree_floor [Fintype (Residue.Ring D)] [DecidableEq (Residue.Ring D)]
    {E : ℕ} [NeZero E] (he : 2 ∣ E)
    (hd : ∀ a : Expo, residueUnit (modulus D) (a ^ E) = 1)
    (hD : 0 < D) (h : M ∣ D) (i d : Fin 3) :
    floorMass M * (D:ℝ)^6 * proportion D ^ 2 ≤
      Net.degree (p.support h i d) (displace he hd (orient z d)) := by
  apply degree_lower he hd hD h (p.hu _) (p.hv _) (p.distinct i d) (p.active d)
  exact ⟨labelMap E (sideLabel (i+d)),by rw [displace_label,down_res,p.link]⟩

end Sites
end NineCM.Matching
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/- Average over the nine edges, selecting the edge only after the
charges of the three spectral tests are known. -/

open Finset NumberField Filter Real
open scoped Classical BigOperators Topology
noncomputable section
namespace NineCM.Matching
open NineCM.Field Orders Supply Covers Semi
open Sieve (primeDensity Residues)
variable {D M : ℕ} {I : Ideal O} {x : Residue.Ring M}

open Fejer Net
lemma select_pair (f g : Fin 3 → Fin 3 → ℝ) (c : ℝ)
    (hf : ∀ i, ∑ d, f i d ≤ 3*c) (hg : ∀ i, ∑ d, g i d ≤ 3*c) :
    ∃ i d : Fin 3, (f i d + g (i+2*d) d)/2 ≤ c := by
  have h (d : Fin 3) : ∑ i, g (i+2*d) d = ∑ i, g i d :=
    Fintype.sum_equiv (Equiv.addRight (2*d)) _ _ fun _ => rfl
  by_contra! hh
  have hv : ∑ _d : Fin 3, ∑ _i : Fin 3, 2*c <
      ∑ d : Fin 3, ∑ i : Fin 3, (f i d + g (i+2*d) d) := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro d _
    apply sum_lt_sum_of_nonempty univ_nonempty
    exact fun i _ => by linarith only [hh i d]
  simp only [sum_add_distrib,h] at hv
  rw [sum_comm (f:=fun d i => f i d),sum_comm (f:=fun d i => g i d)] at hv
  have hv' := hv.trans_le (add_le_add (sum_le_sum fun i _ => hf i) (sum_le_sum fun i _ => hg i))
  norm_num [sum_const] at hv'
  linarith

variable {R E : ℕ} {z : Triple} [NeZero E] [Fintype (Residue.Ring D)]
    [DecidableEq (Residue.Ring D)] (he : 2 ∣ E)
    (hd : ∀ a : Expo, residueUnit (modulus D) (a ^ E) = 1)
    (p : Sites z (mainModulus R)) {e c : ℝ}

theorem select_posts (hD : 0 < D) (h : mainModulus R ∣ D)
    (hacc : Accurate R e) (he₀ : 0 < e)
    (w : Fin 3 → Residue.Ring D → ℝ) (hw : ∀ d y, w d y ∈ Set.Icc (0:ℝ) 1)
    (hcap : ∀ y, IsUnit y → ∑ d, w d y ≤ 3*c) :
    ∃ i d : Fin 3, (∑ j ∈ Packing.posts (p.support h i d) (displace he hd (orient z d)),
      Packing.share j * w d (Packing.owner (displace he hd (orient z d)) j)) ≤
      degree (p.support h i d) (displace he hd (orient z d)) * (c+e) := by
  let f (x : Residue.Ring (mainModulus R)) (d : Fin 3) := 𝔼 y ∈ lifts h x, w d y
  have hf (x : Residue.Ring (mainModulus R)) (hx : IsUnit x) : ∑ d, f x d ≤ 3*c := by
    unfold f
    rw [← expect_sum_comm]
    exact (expect_le_expect fun y hy => hcap y (mem_lifts.mp hy).2).trans_eq
      (expect_const (lifts_nonempty hD h hx) _)
  obtain ⟨i,d,hs⟩ := select_pair (fun i => f (p.left i)) (fun i => f (p.right i)) c
    (fun i => hf _ (p.hu i)) (fun i => hf _ (p.hv i))
  refine ⟨i,d,(post_bound he hd hD h (p.hu i) (p.hv _) (p.distinct i d) (p.active d)
    hacc he₀ (w d) (hw d)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add_left hs e) (by unfold degree; positivity)

end NineCM.Matching
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/- Simultaneous allocation of the spectral budget at one residue.
The maximizing labels may vary from one vertex to another. -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace NineCM.Supply
open Fejer Edge Orders Beam Balance Cell Net.Packing

variable {m E T N : ℕ} [NeZero E] [NeZero N] {z : Triple} {t η δ a : ℝ}

def fee (t η δ : ℝ) (z : Triple) (E T : ℕ) [NeZero E] (j : Label E) (ξ : Freq N) :=
  gate (2*δ) (value t η z E T ξ) * singleCost j (value t η z E T ξ)

omit [NeZero N] in
lemma fee_nn (j : Label E) (ξ : Freq N) : 0 ≤ fee t η δ z E T j ξ :=
  mul_nonneg (gate_nonneg _ _) (single_range _ _).1

lemma fee_bound (hδ : δ ≤ 1) (j : Label E) (ξ : Freq N) :
    δ * indicator t η (2*δ) z E T ξ ≤ fee t η δ z E T j ξ := by
  change δ*gate (2*δ) (value t η z E T ξ) ≤ _
  rw [fee,mul_comm δ]
  unfold gate
  split
  · rename_i h
    rw [one_mul,one_mul]
    exact le_min hδ (le_max_of_le_left (by linarith only [h] : δ ≤ rms (value t η z E T ξ)/2))
  · simp

omit [NeZero N] in
lemma fees_joint (hδ : 0 < δ) (j : Extreme.Ticket E) (ξ : Freq N) :
    ∑ d, fee t η δ (orient z d) E T (j d) ξ ≤ 3*Extreme.toll t η δ z E T j ξ := by
  rw [Extreme.toll]
  split
  · rw [tripleCost,mean_eq,expect_eq_sum_div_card,card_univ,Fintype.card_fin]
    norm_num
    rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact sum_le_sum fun d _ => mul_le_of_le_one_left (single_range _ _).1 (gate_le _ _)
  rename_i hn
  rw [mul_zero]
  apply sum_nonpos
  intro d _
  let b := fun i => rms (value t η (orient z i) E T ξ)
  have hx : b d ^ 2 / 4 ≤ 3 * Beam.score t η z E T ξ := by
    change b d ^ 2 / 4 ≤ 3 * mean (fun i => b i ^ 2 / 4)
    rw [mean_cyclic _ d]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hs : ¬(2*δ ≤ b d) := by
    intro h
    exact hn (by nlinarith only [hx,pow_le_pow_left₀ (by positivity) h 2,sq_nonneg δ])
  change gate (2*δ) (value t η (orient z d) E T ξ) * _ ≤ _
  rw [gate,ite_eq_right hs,zero_mul]

lemma charge_fees (hδ : 0 < δ) (j : Extreme.Ticket E) (F : Freq N → ℂ) :
    ∑ d, charge (fee t η δ (orient z d) E T (j d)) F ≤
      3*charge (Extreme.toll t η δ z E T j) F := by
  unfold charge
  rw [← expect_sum_comm,mul_expect]
  refine expect_le_expect fun ξ _ => ?_
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fees_joint hδ j ξ) (sq_nonneg _)

lemma scale_fees {B : ℝ} (hb : 0 < B) (ha : 0 < a)
    (f : Fin 3 → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i ≤ 3*((2-100*a)*B)) :
    ∃ w : Fin 3 → ℝ, (∀ i, w i ∈ Set.Icc (0:ℝ) 1) ∧
      ∑ i, w i ≤ 3*(1/3-16*a) ∧ ∀ i, (1+2*a)*f i ≤ 6*B*w i := by
  let w := fun i => (1+2*a)*f i/(6*B)
  have hn (i) : 0 ≤ w i := div_nonneg (mul_nonneg (by positivity) (hf i)) (by positivity)
  have hw : ∑ i, w i ≤ 3*(1/3-16*a) := by
    unfold w
    rw [← sum_div,← mul_sum,div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 1+2*a)).trans ?_
    linarith only [mul_nonneg (sq_nonneg a) hb.le]
  refine ⟨w,fun i => ⟨hn i,?_⟩,hw,fun i => ?_⟩
  · exact (single_le_sum (fun k _ => hn k) (mem_univ i)).trans (hw.trans (by linarith))
  · unfold w
    rw [mul_div_cancel₀ _ (by positivity : (6:ℝ)*B ≠ 0)]

def Direct (t η δ a : ℝ) (z : Triple) (E T N : ℕ) [NeZero E] [NeZero N]
    {m : ℕ} [DecidableEq (Residue.Ring m)] :=
  ∀ j : Extreme.Ticket E, ∀ x : Residue.Ring m, IsUnit x →
    charge (Extreme.toll t η δ z E T j)
      (Edge.wave (N:=N) (Cell.part (Residue.res m) (primeBox T) x)) ≤ (2-100*a)*budget m T

variable [DecidableEq (Residue.Ring m)]

def column (T N : ℕ) [NeZero N] (x : Residue.Ring m) : Freq N → ℂ :=
  Edge.wave (Cell.part (Residue.res m) (primeBox T) x)

structure Allocation (t η δ a : ℝ) (z : Triple) (E T N : ℕ) [NeZero E] [NeZero N]
    (w : Fin 3 → Residue.Ring m → ℝ) : Prop where
  bounds : ∀ d x, w d x ∈ Set.Icc (0:ℝ) 1
  total : ∀ x, IsUnit x → ∑ d, w d x ≤ 3*(1/3-16*a)
  pay : ∀ d x, IsUnit x → ∀ j : Label E,
    (1+2*a)*charge (fee t η δ (orient z d) E T j) (column T N x) ≤
      6*budget m T*w d x

theorem allocate (ha : 0 < a) (hδ : 0 < δ) (hb : 0 < budget m T)
    (h : Direct t η δ a z E T N (m:=m)) :
    ∃ w : Fin 3 → Residue.Ring m → ℝ, Allocation t η δ a z E T N w := by
  let f := fun (x : Residue.Ring m) (d : Fin 3) (j : Label E) =>
    charge (fee t η δ (orient z d) E T j) (column T N x)
  have aux (x : Residue.Ring m) :
      ∃ w : Fin 3 → ℝ, (∀ d, w d ∈ Set.Icc (0:ℝ) 1) ∧
        (IsUnit x → ∑ d, w d ≤ 3*(1/3-16*a)) ∧
        (IsUnit x → ∀ d j, (1+2*a)*f x d j ≤ 6*budget m T*w d) := by
    by_cases hx : IsUnit x
    · choose j _ hj using fun d => exists_max_image univ (f x d) univ_nonempty
      have hs := (charge_fees (z:=z) (t:=t) (η:=η) (T:=T) hδ j (column T N x)).trans
        (mul_le_mul_of_nonneg_left (h j x hx) (by norm_num))
      have hn (d) : 0 ≤ f x d (j d) :=
        expect_nonneg fun ξ _ => mul_nonneg (fee_nn _ _) (sq_nonneg _)
      obtain ⟨w,hw,hs',hp⟩ := scale_fees hb ha _ hn hs
      exact ⟨w,hw,fun _ => hs',fun _ d k =>
        (mul_le_mul_of_nonneg_left (hj d k (mem_univ _)) (by positivity)).trans (hp d)⟩
    exact ⟨fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩,fun h => (hx h).elim,fun h => (hx h).elim⟩
  choose w hw hs hp using aux
  exact ⟨fun d x => w x d,fun d x => hw x d,hs,fun d x hx => hp x hx d⟩

end NineCM.Supply
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/- Restrict a trial to any prescribed subset of its vertices.
On those vertices both local signals are unchanged. -/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Net
open Cell Balance Overlap Edge

variable {X H : Type} [AddCommGroup X] [DecidableEq X] {N : ℕ}
    {s : Trial X H N} {S V : Finset X} {u : H → X} {a C B Δ v : ℝ}
    {l : H → Triple} {W : X → Finset Triple}

def narrow (s : Trial X H N) (V : Finset X) : Trial X H N :=
  {s with P := s.P.filter fun y => s.r y ∈ V
          J := s.J.filter fun y => s.r y ∈ V}

lemma narrow_valid (hs : s.Valid S u) (V : Finset X) : (narrow s V).Valid V u :=
  ⟨fun _ hy => (mem_filter.mp hy).2,fun _ hy => (mem_filter.mp hy).2,hs.step⟩

omit [AddCommGroup X] in
lemma part_filter {f : Triple → X} (P : Finset Triple) {x : X} (hx : x ∈ V) :
    part f (P.filter fun y => f y ∈ V) x = part f P x := by
  ext y
  simp only [part,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hx⟩,h.2⟩⟩

lemma narrow_P {x : X} (hx : x ∈ V) :
    part (narrow s V).r (narrow s V).P x = part s.r s.P x :=
  part_filter _ hx

lemma narrow_J {x : X} (hx : x ∈ V) :
    part (narrow s V).r (narrow s V).J x = part s.r s.J x :=
  part_filter _ hx

lemma narrow_FX {x : X} (hx : x ∈ V) : (narrow s V).FX x = s.FX x := by
  funext ξ
  rw [Trial.FX,Cell.slice,narrow_P hx]
  rfl

lemma narrow_counts (g : Counts s S a C v Δ) (hv : V ⊆ S) :
    Counts (narrow s V) V a C v Δ := by
  refine ⟨?_,?_,?_,g.loss,g.nonneg⟩
  · intro x hx
    rw [narrow_P hx]
    exact g.density x (hv hx)
  · intro x hx
    rw [narrow_J hx]
    exact g.box x (hv hx)
  · intro x hx
    rw [narrow_P hx]
    exact g.sample x (hv hx)

lemma narrow_surround (g : Surround s S B Δ l W) (hv : V ⊆ S) :
    Surround (narrow s V) V B Δ l W := by
  refine ⟨filter_subset_filter _ g.sub,fun y hy => g.box y (mem_filter.mp hy).1,
    g.grid,?_,?_,?_⟩
  · intro y hy b hb d hd h
    change s.r y + s.r d ∈ V at h
    exact mem_filter.mpr ⟨g.trans y (mem_filter.mp hy).1 b hb d hd (hv h),
      (map_add s.r y d).symm ▸ h⟩
  · intro x hx
    unfold Overlap.inner
    rw [narrow_J hx]
    exact g.center x (hv hx)
  · intro x hx
    rw [narrow_J hx]
    exact g.shell x (hv hx)

variable [NeZero N] [Fintype H] [DecidableEq H]
theorem gate_sum [Fintype X] (hs : s.Valid S u) (δ : ℝ) :
    charge (s.a δ) s.f = ∑ x ∈ S, charge (s.a δ) (s.FX x) := by
  refine Twist.disjoint s.π S (s.a δ) ?_ _ (fun ξ x => s.FX x ξ) ?_
  · intro ξ η
    exact gate_turn _ _ _ _ _ _ hs.step ξ η
  · intro ξ η
    exact wave_turn s.π S s.P hs.p ξ η

end NineCM.Net
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from GraphTransfer and SpectralLink in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


/- The shift need not preserve the number of surviving arcs. Instead use
the relative frequencies of the labels to recover their average. -/
section

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Overlap

open Cell Net Edge Balance

variable {H : Type*} [Fintype H]

variable [Nonempty H] [DecidableEq H]

lemma reweight (U : Finset Triple) (label : Triple → H) (f : H → ℝ) :
    (𝔼 h, ratio label U h * f h) = 𝔼 v ∈ U, f (label v) := by
  have hs : ∑ v ∈ U, f (label v) = ∑ h, ((packet label U h).card:ℝ)*f h := by
    rw [← sum_fiberwise U label]
    refine sum_congr rfl fun h _ => ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun v hv => congrArg f (mem_filter.mp hv).2
  have hn : (Fintype.card H:ℝ) ≠ 0 := by positivity
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_univ,hs]
  simp_rw [ratio,div_mul_eq_mul_div,mul_assoc]
  rw [← sum_div,← mul_sum]
  by_cases hu : (U.card:ℝ) = 0
  · simp [hu]
  field_simp

variable {N : ℕ} [NeZero N] {X : Type*} [AddCommGroup X] [DecidableEq X]
    {S : Finset X} {u : H → X} {s : Trial X H N}

theorem variable_main (hs : s.Valid S u) (_hu : s.U.Nonempty)
    {a C : ℝ} (ha : a ≤ 1/2) (hC : 0 < C) (hf : ∀ j, |ratio s.label s.U j - 1| < a)
    (hc : 0 ≤ s.c) (hi : Set.InjOn (reduce N) ↑s.J)
    (hk : ∀ y ∈ s.P, ∀ v ∈ s.U, ∀ d : Triple, (d=prod v s.z ∨ d = -(prod v s.z)) →
      s.r y + s.r d ∈ S → y+d ∈ s.J)
    (hP : ∀ x ∈ S, (1-a/3)*C ≤ s.c * (part s.r s.P x).card)
    (hJ : ∀ x ∈ S, s.c^2 * (part s.r s.J x).card ≤ (1+a/3)*C) :
    (1-2*a) * (degree S u*C) ≤ main s.m s.f s.j := by
  unfold Trial.m Trial.f Trial.j
  rw [main_eq]
  apply le_trans (b:=𝔼 h, ratio s.label s.U h * ((1-a)*(arcs S (u h)*C)))
  · rw [degree_arcs,expect_mul,mul_expect]
    refine expect_le_expect fun h _ => ?_
    rw [← mul_assoc (ratio _ _ _)]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [ha,(abs_lt.mp (hf h)).1,sq_nonneg a])
      (mul_nonneg (Nat.cast_nonneg _) hC.le)
  rw [reweight]
  apply expect_le_expect
  intro v hv
  let d := prod v s.z
  have hd : arcs S (s.π (reduce N d)) = arcs S (u (s.label v)) := by rw [hs.step v hv]
  have hp := lower (N:=N) s.π S s.P s.J d hc hs.p
    (fun y hy => hk y hy v hv d (Or.inl rfl)) hP
  have hm := lower (N:=N) s.π S s.P s.J (-d) hc hs.p
    (fun y hy => hk y hy v hv (-d) (Or.inr rfl)) hP
  have hj := upper (N:=N) s.π S s.J d (sq_nonneg s.c) hs.j hi hJ
  rw [hd] at hp hj
  rw [map_neg,map_neg,arcs_neg,hd] at hm
  change _ ≤ s.c * (pairs N s.P s.J d + pairs N s.P s.J (-d)) - s.c^2 * pairs N s.J s.J d
  linarith only [hp,hm,hj]

end NineCM.Overlap

end
end

section
open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Balance

variable {Ω X : Type*} [Fintype Ω] {s C : ℝ}
theorem combine_sum (a m : Ω → ℝ) (f j : Ω → ℂ) (S : Finset X)
    (d : X → ℝ) (w : X → Ω → ℝ) (F J : X → Ω → ℂ)
    (hm : ∀ i, |m i| ≤ 1) (ha : ∀ i, 0 ≤ a i) (ht : ∀ i, a i ≤ 1)
    (hs : 0 < s) (hd : ∀ x ∈ S, 0 ≤ d x) (hw : ∀ x ∈ S, ∀ i, w x i ≤ 1)
    (hk : -(∑ x ∈ S, d x * charge (w x) (F x-J x)) ≤ charge (a*m) (f-j))
    {u D : ℝ} (hC : 0 < C) (hu : 0 < u)
    (hD : (∑ x ∈ S, d x) = (1+u)*D) (hp : 0 < D)
    (hlo : -u*(D*C) ≤ charge ((1-a)*m) f)
    (hh : (1-2*u)*(D*C) ≤ main m f j)
    (hf : s * energy f ≤ u*(D*C)) (hj : (1+s⁻¹) * charge (1-a) j ≤ u*(D*C))
    (hQ : (∑ x ∈ S, d x * charge (w x) (F x)) ≤ (∑ x ∈ S, d x) * ((2-90*u)*C))
    (hJ : ∀ x ∈ S, energy (J x) ≤ (1+u)*C)
    (hX : ∀ x ∈ S, (1-u)*C ≤ mixed (F x) (J x))
    (hF : ∀ x ∈ S, s * energy (F x) ≤ u*C)
    (hB : ∀ x ∈ S, s⁻¹ * miss (w x) (J x) ≤ u*C) :
    0 < charge m f := by
  have hle :
      ∑ x ∈ S, d x * residualCost s (w x) (F x) (J x) ≤
      (∑ x ∈ S, d x) * ((1-85*u)*C) := by
    calc
      _ ≤ ∑ x ∈ S, d x * (charge (w x) (F x) + ((-1+5*u)*C)) := by
        refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hd x hx)
        unfold residualCost
        linarith only [hJ x hx,hX x hx,hF x hx,hB x hx]
      _ ≤ _ := by
        simp_rw [mul_add (d _),sum_add_distrib,← sum_mul]
        linarith only [hQ]
  rw [hD] at hle
  refine lt_of_lt_of_le ?_ (lower a m f j S d w F J hm ha ht hs hd hw hk)
  linarith only [hlo,hh,hf,hj,hle,mul_pos (mul_pos hu hp) hC,
    mul_nonneg (sq_nonneg u) (mul_pos hp hC).le]

end NineCM.Balance

end
end

section
open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Net

open Edge Twist Cell Balance
variable {X H : Type*} [AddCommGroup X] [DecidableEq X] [Fintype H] [DecidableEq H]
    {N : ℕ} [NeZero N] {S : Finset X} {u : H → X}
namespace Packing

variable {H : Type} [CommGroup H] [Fintype H] [DecidableEq H]
    [Fintype X] {u : H → X} {s : Trial X H N}
theorem positive_sum (hs : s.Valid S u) {a δ σ C : ℝ}
    (hσ : 0 < σ) (hC : 0 < C) (ha : 0 < a) (hp : 0 < degree S u)
    (hc : ∀ ξ h, ‖s.b ξ h‖ ≤ 1+a)
    (hlo : -a*(degree S u*C) ≤ charge ((1-s.a δ)*s.m) s.f)
    (hh : (1-2*a)*(degree S u*C) ≤ main s.m s.f s.j)
    (hf : σ * energy s.f ≤ a*(degree S u*C))
    (hj : (1+σ⁻¹) * charge (1-s.a δ) s.j ≤ a*(degree S u*C))
    (hQ : (∑ i ∈ posts S u, price a i * charge (atPost a δ s i) (s.FX (owner u i))) ≤
      (∑ i ∈ posts S u, price a i) * ((2-90*a)*C))
    (hJ : ∀ x ∈ S, energy (s.JX x) ≤ (1+a)*C)
    (hX : ∀ x ∈ S, (1-a)*C ≤ mixed (s.FX x) (s.JX x))
    (hF : ∀ x ∈ S, σ * energy (s.FX x) ≤ a*C)
    (hB : ∀ i ∈ posts S u, σ⁻¹ * miss (atPost a δ s i) (s.JX (owner u i)) ≤ a*C) :
    0 < score N s.P s.U s.z :=
  combine_sum (s.a δ) s.m s.f s.j (posts S u) (price a) (atPost a δ s)
    (fun i => s.FX (owner u i)) (fun i => s.JX (owner u i))
    (symbol_bound s.z s.U) (fun _ => gate_nonneg _ _) (fun _ => gate_le _ _) hσ
    (fun i _ => price_nonneg ha.le i) (fun i _ _ => ticket_le ha.le δ i _)
    (remainder hs ha.le δ hc) hC ha (sum_prices S u a) hp hlo hh hf hj hQ
    (fun _ hi => hJ _ (owner_mem hi)) (fun _ hi => hX _ (owner_mem hi))
    (fun _ hi => hF _ (owner_mem hi)) hB

end Packing
end NineCM.Net

end
end

section
open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Net.Packing

open Edge Balance Cell Overlap

variable {X : Type*} {H : Type} [AddCommGroup X] [DecidableEq X] [CommGroup H]
    [Fintype H] [DecidableEq H] [Fintype X] {S : Finset X} {u : H → X}
    {N : ℕ} [NeZero N] {s : Trial X H N} {a B C v Δ δ : ℝ}
    {lift : H → Triple} {W : X → Finset Triple}

theorem scored_sum (hs : s.Valid S u)
    (g : Surround s S B Δ lift W) (w : Counts s S a C v Δ) (hc : 0 < s.c) (hu : s.U.Nonempty)
    (hv : (S.card:ℝ)*v ≤ a*degree S u) (hva : v ≤ a/3)
    (hd : δ ≤ 1/2) (hC : 0 < C) (ha : 0 < a) (ha' : a ≤ 1/2)
    (hp : 0 < degree S u)
    (hpos : ∀ j, (packet s.label s.U j).Nonempty)
    (hrat : ∀ j, |ratio s.label s.U j - 1| < a)
    (hlo : -a*(degree S u*C) ≤ charge ((1-s.a δ)*s.m) s.f)
    (hhi : (∑ i ∈ posts S u, price a i * charge (atPost a δ s i) (s.FX (owner u i))) ≤
      (∑ i ∈ posts S u, price a i) * ((2-90*a)*C)) :
    0 < score N s.P s.U s.z := by
  have hi := small_grid g.box g.grid
  have hh := variable_main hs hu ha' hC hrat hc.le hi g.trans w.density w.box
  have hcap (ξ : Freq N) (j : H) : ‖s.b ξ j‖ ≤ 1+a := by
    rw [Trial.b,adjusted,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (coeff_bound _ _ _ _ _)).trans ?_
    rw [abs_le]
    constructor <;> linarith only [ha,(abs_lt.mp (hrat j)).1,(abs_lt.mp (hrat j)).2]
  refine positive_sum hs (sq_pos_of_pos hc) hC ha hp hcap hlo hh
    (whole_F hs g w hC hv) (whole_J hs g w hc hu hd hC hv) hhi ?_ ?_ ?_ ?_
  · intro x hx
    change energy (fun ξ : Freq N => (s.c:ℂ) * wave (part s.r s.J x) ξ) ≤ _
    rw [scaled_energy s.c (part s.r s.J x) (fun _ hy => g.box _ (mem_filter.mp hy).1) g.grid]
    exact (w.box x hx).trans (mul_le_mul_of_nonneg_right (by linarith only [ha]) hC.le)
  · intro x hx
    refine le_trans ?_ (mixed_box (part s.r s.P x) (part s.r s.J x) s.c ?_ ?_).ge
    · exact (mul_le_mul_of_nonneg_right (by linarith only [ha] : 1-a ≤ 1-a/3) hC.le).trans
        (w.density x hx)
    · exact filter_subset_filter _ g.sub
    · exact hi.mono (show (↑(part s.r s.J x) : Set Triple) ⊆ ↑s.J from
        fun y hy => (mem_filter.mp hy).1)
  · intro x hx
    change s.c^2 * (𝔼 ξ : Freq N, ‖wave (part s.r s.P x) ξ‖^2) ≤ _
    rw [parseval (P := part s.r s.P x) (fun _ hy => g.box _ (g.sub (mem_filter.mp hy).1)) g.grid]
    exact (w.sample x hx).trans (mul_le_mul_of_nonneg_right (show v ≤ a by linarith only [hva,ha]) hC.le)
  · intro i hi
    have hx := owner_mem hi
    have h := leak_miss s lift i hu (g.center _ hx) g.box g.grid hd ha ha' (hpos _) (hrat _)
    have h' := (miss_budget w hc (t:=miss (atPost a δ s i) (s.JX (owner u i))/2)
      (by linarith only [h]) (g.shell _ hx)).2
    rw [← mul_div_assoc] at h'
    linarith only [h',mul_le_mul_of_nonneg_right hva hC.le,mul_pos ha hC]

end NineCM.Net.Packing

end
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/- A common bound for the mass seen by the filters and a strict
averaged cost bound for a trial with favorable endpoint weights. -/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Supply
open Fejer Orders Net Net.Packing Cell Edge Balance

variable {m E T N : ℕ} [NeZero E] [NeZero N] {z : Triple} {t η δ a : ℝ}
    [DecidableEq (Residue.Ring m)] {V : Finset (Residue.Ring m)}
    {u : Label E → Residue.Ring m} {w : Fin 3 → Residue.Ring m → ℝ}

def Wins (a : ℝ) (V : Finset (Residue.Ring m)) (u : Label E → Residue.Ring m)
    (f : Residue.Ring m → ℝ) :=
  (∑ j ∈ posts V u, Packing.share j * f (owner u j)) ≤ degree V u * (1/3-16*a+a/2)

abbrev trial (t η : ℝ) (z : Triple) (E T : ℕ) [NeZero E] (hn : m ∣ N)
    (V : Finset (Residue.Ring m)) :=
  narrow (actual t η z (labelMap E) T hn) V

lemma trial_column (hn : m ∣ N) {x : Residue.Ring m} (hx : x ∈ V) :
    (trial t η z E T hn V).FX x = column T N x := by
  rw [trial,narrow_FX hx]
  funext ξ
  rw [Trial.FX,actual_r]
  rfl

lemma Allocation.post_cost (h : Allocation t η δ a z E T N w) (ha : 0 < a)
    (hn : m ∣ N) (d : Fin 3) (i : Post (Residue.Ring m) (Label E))
    {x : Residue.Ring m} (hx : x ∈ V) (hu : IsUnit x) :
    let s := trial t η (orient z d) E T hn V
    charge (atPost a (2*δ) s i) (s.FX x) ≤ 6*budget m T*w d x := by
  dsimp only
  rw [trial_column hn hx]
  apply le_trans _ (h.pay d x hu i.1.2)
  unfold charge
  rw [mul_expect]
  refine expect_le_expect fun ξ _ => ?_
  rw [← mul_assoc (1+2*a)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  let b := Beam.value t η (orient z d) E T ξ
  change gate (2*δ) b * cap a i.1.2 b ≤ (1+2*a)*(gate (2*δ) b * Beam.singleCost i.1.2 b)
  rw [mul_left_comm (1+2*a)]
  exact mul_le_mul_of_nonneg_left (cap_le_single ha b _) (gate_nonneg _ _)

lemma Allocation.high_sum (h : Allocation t η δ a z E T N w)
    (ha : 0 < a) (hB : 0 < budget m T) (hn : m ∣ N)
    (hv : ∀ x ∈ V, IsUnit x) (d : Fin 3) (hw : Wins a V u (w d)) :
    let s := trial t η (orient z d) E T hn V
    (∑ i ∈ posts V u, price a i * charge (atPost a (2*δ) s i) (s.FX (owner u i))) ≤
      (∑ i ∈ posts V u, price a i) * ((2-90*a)*budget m T) := by
  dsimp only
  have hu : 0 ≤ degree V u := by unfold degree; positivity
  calc
    _ ≤ (1+a) * (6*budget m T) * ∑ i ∈ posts V u, Packing.share i * w d (owner u i) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      apply (mul_le_mul_of_nonneg_left (h.post_cost ha hn d i (owner_mem hi)
        (hv _ (owner_mem hi))) (price_nonneg ha.le i)).trans
      unfold price
      exact le_of_eq (by ring)
    _ ≤ (1+a) * (6*budget m T) * (degree V u * (1/3-16*a+a/2)) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ _ := by
      rw [sum_prices]
      linarith only [mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ 1+a by positivity) hu) hB.le) ha.le]

lemma Allocation.mass_column (h : Allocation t η δ a z E T N w)
    (hδ : δ ≤ 1) (ha : 0 < a) (hB : 0 < budget m T) (d : Fin 3)
    (x : Residue.Ring m) (hx : IsUnit x) :
    δ*charge (indicator t η (2*δ) (orient z d) E T) (column T N x) ≤ 6*budget m T := by
  let j : Label E := 1
  have hn : 0 ≤ charge (fee t η δ (orient z d) E T j) (column T N x) :=
    expect_nonneg fun _ _ => mul_nonneg (fee_nn _ _) (sq_nonneg _)
  refine le_trans ?_ ((le_mul_of_one_le_left hn (by linarith only [ha] : 1 ≤ 1+2*a)).trans
    ((h.pay d x hx j).trans (mul_le_of_le_one_right (by positivity) (h.bounds d x).2)))
  unfold charge
  rw [mul_expect]
  refine expect_le_expect fun ξ _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fee_bound hδ _ _) (sq_nonneg _)

variable [Fintype (Residue.Ring m)]

def gateLimit (m : ℕ) [Fintype (Residue.Ring m)] (δ : ℝ) :=
  (Fintype.card (Residue.Ring m):ℝ) * (6*factor m) / δ

omit [DecidableEq (Residue.Ring m)] in
lemma gateLimit_pos (hm : 0 < m) (hd : 0 < δ) : 0 < gateLimit m δ := by
  have := factor_pos hm
  unfold gateLimit
  positivity

lemma Allocation.mass_trial (h : Allocation t η δ a z E T N w)
    (hd : 0 < δ) (hδ : δ ≤ 1) (ha : 0 < a) (hB : 0 < budget m T)
    (hn : m ∣ N) (hv : ∀ x ∈ V, IsUnit x) (d : Fin 3)
    (hs : (trial t η (orient z d) E T hn V).Valid V u) :
    let s := trial t η (orient z d) E T hn V
    charge (s.a (2*δ)) s.f ≤ gateLimit m δ * sizeTwo T := by
  dsimp only
  rw [gate_sum hs,gateLimit,div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ δ,mul_sum]
  calc
    _ ≤ ∑ _x ∈ V, 6*budget m T := by
      refine sum_le_sum fun x hx => ?_
      rw [trial_column hn hx]
      exact h.mass_column hδ ha hB d x (hv x hx)
    _ ≤ (Fintype.card (Residue.Ring m):ℝ) * (6*budget m T) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
    _ = _ := by rw [budget_eq]; ring

end NineCM.Supply
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SpectralLink in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Supply
open Fejer Orders Net Net.Packing Cell Edge Balance Covers

variable {m E T N : ℕ} [NeZero E] [NeZero m] {z : Triple} {t η δ a s : ℝ}
    [DecidableEq (Residue.Ring m)] {V : Finset (Residue.Ring m)} {Ω : Set Triple}

lemma trial_primes [NeZero N] (hn : m ∣ N) (hT : m ≤ T^4)
    (hc : ∀ y, Residue.res m y ∈ V ↔ IsUnit (Residue.res m y) ∧ y ∈ Ω) :
    (trial t η z E T hn V).P = pruned Ω T := by
  change (primeBox T).filter (fun y => (actual t η z (labelMap E) T hn).r y ∈ V) = _
  rw [actual_r]
  exact filter_congr fun y hy => (hc y).trans (and_iff_right (primeBox_unit (NeZero.pos m) hT hy))

omit [DecidableEq (Residue.Ring m)] in
lemma lower_size (ht : 1 < T) (ha : 0 < a) {D : ℝ}
    (hd : s * (m:ℝ)^6 * proportion m ^ 2 ≤ D) :
    -a * (D * budget m T) ≤ -(a * (s * universal)) * sizeTwo T := by
  rw [neg_mul,neg_mul,mul_assoc a]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (degree_budget (NeZero.pos m) ht hd) ha.le)

variable [Fintype (Residue.Ring m)]

theorem usable_trial (r : Root t) (hη : regular η) (ha : 0 < a) (ha' : a ≤ 1/1000)
    (hd : 0 < δ) (hd' : 2*δ ≤ 1/2) (hs : 0 < s)
    (he : 2 ∣ E) (hm : ∀ y : Expo, residueUnit (modulus m) (y ^ E) = 1)
    (hv : ∀ x ∈ V, IsUnit x)
    (hΩ : ∀ y, Residue.res m y ∈ V ↔ IsUnit (Residue.res m y) ∧ y ∈ Ω)
    (d : Fin 3)
    (hdeg : s * (m:ℝ)^6 * proportion m ^ 2 ≤ degree V (displace he hm (orient z d)))
    (lo : Lower Ω t η (2*δ) (a * (s * universal)) (orient z d)) :
    ∀ᶠ T : ℕ in atTop, Blend.Scale t T → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      32*T < N → T.factorial ∣ N → ∀ w : Fin 3 → Residue.Ring m → ℝ,
      Allocation t η δ a z E T N w → Wins a V (displace he hm (orient z d)) (w d) → Hit z := by
  let u := displace he hm (orient z d)
  have hm₀ := NeZero.pos m
  have hp : 0 < degree V u := by
    have := proportion_pos hm₀
    exact lt_of_lt_of_le (by positivity) hdeg
  obtain ⟨v,hv₀,hva,hvD⟩ := Net.tolerance V (show 0 < a/3 by positivity) hp
  have hj : (V.card:ℝ)*v ≤ a*degree V u :=
    hvD.trans (mul_le_mul_of_nonneg_right (show a/3 ≤ a by linarith only [ha]) hp.le)
  have hsub : V ⊆ supportSet m := fun x hx => in_support.mpr (hv x hx)
  have hl := lo E (gateLimit m δ) (gateLimit_pos hm₀ hd).le
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 2,
    pool3_short r hη (orient z d),
    actual_counts (m:=m) hη.1 ha hv₀ hva t (orient z d) (labelMap E),
    Root.packet_pos r hη (labelMap_surjective E),
    Root.packet_balanced r hη (labelMap_surjective E) ha,hl] with T htm ht hshort hw' hpos hrat hl' hscale
  filter_upwards [hl' hscale] with N hlo _ hN hf w hw hwins
  have ht' : 1 < T := ht
  have ht0 : 0 < T := lt_trans Nat.zero_lt_one ht'
  have hmt := htm.trans (Nat.le_self_pow (by decide : 4 ≠ 0) T)
  have hn := (Nat.dvd_factorial hm₀ htm).trans hf
  have hu := pool3_nonempty r hη ht
  have hx := actual_valid he hm t η (orient z d) hmt hn
  have hh := narrow_valid hx V
  obtain ⟨l,hsu⟩ := actual_surround ht0 hmt hη hn (by omega) hshort hx
  have hc := rate_pos hm₀ ht'
  have hC := budget_pos hm₀ ht'
  let b := trial t η (orient z d) E T hn V
  have hpr : b.P = pruned Ω T := trial_primes hn hmt hΩ
  have hg := hw.mass_trial hd (by linarith) ha hC hn hv d hh
  have hlow : -a*(degree V u*budget m T) ≤ charge ((1-b.a (2*δ))*b.m) b.f := by
    apply (lower_size ht' ha hdeg).trans
    have hpr' : b.f = Edge.wave (N:=N) (pruned Ω T) := by rw [Trial.f,hpr]
    change charge (b.a (2*δ)) b.f ≤ _ at hg
    rw [hpr'] at hg ⊢
    exact hlo hf hg
  have hhigh := hw.high_sum ha hC hn hv d hwins
  have hscore := scored_sum (δ:=2*δ) (a:=a) (v:=v) (C:=budget m T)
    hh (narrow_surround hsu hsub) (narrow_counts (hw' N hn) hsub)
    hc hu hj hva hd' hC ha (by linarith only [ha']) hp
    (fun j => card_pos.mp (hpos j)) hrat hlow hhigh
  apply hit_of_orient (i:=d)
  have hpp : b.P ⊆ countSet 1 0 T := by
    rw [hpr]
    exact (pruned_sub Ω T).trans (primeBox_sub T)
  apply hit_box hpp _ (by omega) hscore
  intro y hy
  refine ⟨?_,(hshort y hy).trans (Nat.cast_le.mpr (pad_le hη.1 ht0))⟩
  obtain ⟨g,_,rfl⟩ := mem_pool3.mp hy
  exact unitVec_norm g

end NineCM.Supply
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/- Choose the coarse modulus first, then a single cutoff for the nine
lower estimates, then a refining modulus and common physical scales. -/

open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Matching

open Fejer Orders Supply Covers Net

variable {z : Triple} {R m E : ℕ} {t η δ a : ℝ}

def margin (R : ℕ) (a : ℝ) := a * (floorMass (mainModulus R) * universal)

lemma margin_pos (R : ℕ) (ha : 0 < a) : 0 < margin R a :=
  mul_pos ha (mul_pos (floorMass_pos (mainModulus_pos R)) universal_pos)

def Common (p : Sites z (mainModulus R)) (t η δ a : ℝ) :=
  ∀ i d : Fin 3, Lower (p.domain i d) t η (2*δ) (margin R a) (orient z d)

theorem common (p : Sites z (mainModulus R)) (r : Root t) (hz : z ≠ 0)
    (hη : regular η) (ha : 0 < a) : ∃ δ : ℝ, 0 < δ ∧ 2*δ ≤ 1/2 ∧ Common p t η δ a := by
  choose D hp hb hl using fun k : Fin 3 × Fin 3 =>
    signed_lower (p.domain k.1 k.2) r (orient_ne hz k.2) η hη _ (margin_pos R ha)
  obtain ⟨k,_,hk⟩ := exists_min_image univ D univ_nonempty
  refine ⟨D k/2,half_pos (hp k),by rw [mul_div_cancel₀ _ two_ne_zero]; exact hb k,?_⟩
  intro i d
  rw [mul_div_cancel₀ _ two_ne_zero]
  exact hl (i,d) _ (hp k) (hk _ (mem_univ _))

theorem finish (p : Sites z (mainModulus R)) (r : Root t) (hη : regular η)
    (ha : 0 < a) (ha' : a ≤ 1/1000) (hd : 0 < δ) (hd' : 2*δ ≤ 1/2)
    (hacc : Accurate R (a/2)) (lo : Common p t η δ a)
    [NeZero m] [NeZero E] [DecidableEq (Residue.Ring m)] [Fintype (Residue.Ring m)]
    (he : 2 ∣ E) (hm : ∀ y : Expo, residueUnit (modulus m) (y ^ E) = 1)
    (h : mainModulus R ∣ m) (hi : Upper t η δ a z m E) : Hit z := by
  have h₀ := NeZero.pos m
  have trials := fun i d : Fin 3 =>
    usable_trial r hη ha ha' hd hd' (floorMass_pos (mainModulus_pos R)) he hm
      (V:=p.support h i d) (fun _ hx => vertices_unit hx) (p.support_mem h i d) d
      (p.degree_floor he hm h₀ h i d) (lo i d)
  have allT := eventually_all.mpr fun i => eventually_all.mpr (trials i)
  obtain ⟨T,hsc,hT,hu,ht⟩ := ((Blend.scales r).and_eventually
    (allT.and (hi.and (eventually_gt_atTop 1)))).exists
  have allN := eventually_all.mpr fun i => eventually_all.mpr fun d => hT i d hsc
  obtain ⟨N,⟨hN,hn⟩,hl⟩ := ((Cubic81.Supply.commensurate T).and_eventually allN).exists
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨w,hw⟩ := allocate (z:=z) (t:=t) (η:=η) (E:=E) (N:=N) ha hd
    (budget_pos h₀ ht) (hu N hN hn)
  obtain ⟨i,d,hs⟩ := select_posts he hm p h₀ h hacc (half_pos ha) w hw.bounds hw.total
  exact hl i d hN hn w hw hs

theorem hit (r : Root t) (hz : z ≠ 0) : Hit z := by
  obtain ⟨a,ha,ha',hi⟩ := upper_result r hz (Sparse.goal r)
  let η := a/2000
  have hη : regular η := ⟨by unfold η; positivity,by unfold η; linarith⟩
  obtain ⟨R,hacc,hz'⟩ := ((accurate_late (half_pos ha) (by linarith)).and (res_late hz)).exists
  obtain ⟨p⟩ := sites (mainModulus_pos R) hz'
  obtain ⟨δ,hd,hd',lo⟩ := common p r hz hη ha
  obtain ⟨S,h,hU⟩ := ((refines_late R).and (hi η hη (by unfold η; linarith) δ hd
    (by linarith))).exists
  let _ : NeZero (mainModulus S) := ⟨(mainModulus_pos S).ne'⟩
  let _ : NeZero (exponent S) := ⟨(exponent_pos S).ne'⟩
  let _ : Finite (Residue.Ring (mainModulus S)) := Residue.finite _
  let _ : Fintype (Residue.Ring (mainModulus S)) := Fintype.ofFinite _
  exact finish p r hη ha ha' hd hd' hacc lo (exponent_even S) (powers S) h hU

theorem representation (z : Triple) : Hit z := by
  obtain ⟨t,r⟩ := root_exists
  by_cases hz : z = 0
  · exact hz.symm ▸ hit_zero
  exact hit r hz

end NineCM.Matching
end

end
