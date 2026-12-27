import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup010
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup026
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup027

-- SPDX-License-Identifier: Apache-2.0

section
-- ClusterGrid
/- Adapted from the degree-eight cone argument, itself based on
    @zhengjieji, Seven (108bb05fa). The positions are all 256 subset sums. -/
open NumberField CMGold Seven Filter
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front
noncomputable section

set_option maxRecDepth 4096 in
abbrev Γ := ConeSelection.Γ
namespace Cluster
variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : Cluster m z ε δ c C T h S)

set_option maxRecDepth 4096 in
def lattice := coneLattice (frozenLevel m) z (splitTuple q.φ)
set_option maxRecDepth 4096 in
def cell := coneCell h q.n
set_option maxRecDepth 4096 in
def price := dedekindZeta_residue K * coneCost (frozenLevel m) q.D (shellX T)
set_option maxRecDepth 4096 in
def density := ((frozenLevel m).absNorm : ℝ) * splitB q.D / q.price

set_option maxRecDepth 4096 in
theorem D_prime (p : ℕ) (hp : p ∈ q.D) : Nat.Prime p := (q.hS p (q.hD hp)).1

set_option maxRecDepth 4096 in
theorem lattice_index : q.lattice.index = (frozenLevel m).absNorm * splitB q.D := by
  have hu := (splitTuple_unit q.φ (fun p => q.D_prime p p.property)
    (z := z) (fun p => (q.hS p (q.hD p.property)).2.2.2.2)).2
  rw [lattice, coneLattice_index _ q.A q.hA hu, halfRing_card _ q.D_prime, splitB]

set_option maxRecDepth 4096 in
theorem price_pos (ht : 0 < T) : 0 < q.price := by
  let _ : Finite (O ⧸ frozenLevel m) :=
    (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos (frozenLevel_ne m)).ne'
  have hc := dedekindZeta_residue_pos K
  have hw : 0 < Nat.card (O ⧸ frozenLevel m)ˣ := Nat.card_pos
  have hb := splitB_pos q.D_prime
  have he := splitEta_pos q.D_prime
  have hx : 1 < shellX T :=
    one_lt_pow₀ (show 1 < 8 * T by omega) (by decide : 8 ≠ 0)
  have hl : 0 < Real.log (shellX T : ℝ) := Real.log_pos (by exact_mod_cast hx)
  rw [price, coneCost_split _ q.D_prime]
  positivity

set_option maxRecDepth 4096 in
theorem density_pos (ht : 0 < T) : 0 < q.density :=
  div_pos (mul_pos (Nat.cast_pos.mpr (absNorm_pos (frozenLevel_ne m)))
    (Nat.cast_pos.mpr (splitB_pos q.D_prime))) (q.price_pos ht)

set_option maxRecDepth 4096 in
def P (i : Vertex) (x : O) : ℝ :=
  if x ∈ q.cell then latticeWeight q.lattice (site z q.b₀ i) x else 0

set_option maxRecDepth 4096 in
lemma P_prime (i : Vertex) (x : O) (hx : q.P i x ≠ 0) :
    Prime (x + (q.b₀ + z * position i)) := by
  unfold P at hx
  split at hx
  · exact (latticeWeight_ne_zero.mp hx).2
  · exact (hx rfl).elim

set_option maxRecDepth 4096 in
lemma P_support (i : Vertex) (x : O) (hx : x ∉ q.cell) : q.P i x = 0 :=
  ite_eq_right hx

set_option maxRecDepth 4096 in
lemma P_indicator (i : Vertex) (x : O) : q.P i x = 0 ∨ q.P i x = 1 := by
  unfold P latticeWeight
  split
  · split <;> simp
  · simp

set_option maxRecDepth 4096 in
def Δ (n : ℕ) : AddSubgroup (Γ n) := q.lattice.map (gridMap n)
set_option maxRecDepth 4096 in
def F (n : ℕ) (i : Vertex) : Γ n → ℝ := liftWeights (gridMap n) q.cell (q.P i)

set_option maxRecDepth 4096 in
theorem Δ_card {n : ℕ} (hn : principalGrid n ≤ spanI (coneLevel (frozenLevel m) q.D)) :
    Nat.card (q.Δ n) * ((frozenLevel m).absNorm * splitB q.D) = n ^ 8 := by
  have hk : (gridMap n).ker ≤ q.lattice := by
    intro x hx
    apply coneLattice_level _ q.A q.hA z
    exact hn (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have hs : Function.Surjective (gridMap n) := qModMk_surjective _
  rw [← q.lattice_index, ← AddSubgroup.index_map_eq _ hs hk, Δ,
    AddSubgroup.card_mul_index, ← principal_grid_norm, Ideal.absNorm_apply,
    Submodule.cardQuot_apply]

set_option maxRecDepth 4096 in
theorem F_support (n : ℕ) (i : Vertex) (y : Γ n) (hy : y ∉ q.Δ n) : q.F n i y = 0 := by
  unfold F liftWeights
  refine Finset.sum_eq_zero fun x hx => ?_
  split
  · rename_i he
    rw [P, ite_eq_left hx]
    by_contra! hn
    exact hy ⟨x, (latticeWeight_ne_zero.mp hn).1, he⟩
  · rfl

set_option maxRecDepth 4096 in
theorem F_indicator {n : ℕ} (hi : Set.InjOn (gridMap n) (↑q.cell : Set O))
    (i : Vertex) (y : Γ n) : q.F n i y = 0 ∨ q.F n i y = 1 := by
  by_cases hy : y ∈ q.cell.image (gridMap n)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [F, lift_at _ _ _ (q.P_support i) x (fun t ht he => hi ht hx he)]
    exact q.P_indicator i x
  · refine Or.inl (Finset.sum_eq_zero fun x hx => ite_eq_right fun he => ?_)
    exact hy (Finset.mem_image.mpr ⟨x,hx,he⟩)

set_option maxRecDepth 4096 in
theorem F_mass (n : ℕ) [Fintype (Γ n)] :
    (∑ x, mass (q.F n) x) =
      ∑ i, ∑ x ∈ q.cell, latticeWeight q.lattice (site z q.b₀ i) x := by
  unfold mass F liftWeights
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), P, ite_eq_left hx]


set_option maxRecDepth 4096 in
lemma shift_mem (n : ℕ) {u : O} (hu : Ideal.Quotient.mk (frozenLevel m) u = 1)
    (x : Vertex) (i : Fin 8) : gridMap n (shift z x i u) ∈ q.Δ n := by
  have : Subsingleton (HalfRing q.D) := by
    rw [q.dempty]
    exact ⟨fun f g => funext fun i => False.elim (Finset.notMem_empty _ i.1.property)⟩
  refine ⟨_,?_,rfl⟩
  change shift z x i u ∈ q.lattice
  rw [lattice,coneLattice_mem]
  exact ⟨by rw [shift,map_mul,map_sub,hu,map_one,sub_self,mul_zero],Subsingleton.elim ..⟩

end Cluster

set_option maxRecDepth 4096 in
structure Grid {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : Cluster m z ε δ c C T h S) where
  n : ℕ
  finite : Finite (Γ n)
  level : principalGrid n ≤ spanI (coneLevel (frozenLevel m) q.D)
  lo : (1+ε/2)*h < n
  hi : (n : ℝ) ≤ (1+ε)*h

set_option maxRecDepth 4096 in
theorem grid_eventually {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ h : ℕ, a*T ≤ h →
      ∀ {m z δ c C S} (q : Cluster m z ε δ c C T h S), Nonempty (Grid q) := by
  filter_upwards [shellBudget_small (by positivity : 0 < ε/2*a)]
    with T ht h hh m z δ c C S q
  let J := spanI (coneLevel (frozenLevel m) q.D)
  have hJ : 0 < J.absNorm := absNorm_pos (spanI_eq_zero.not.mpr q.hd)
  have hJ' : (J.absNorm : ℝ) ≤ ε/2*h := by
    unfold J
    rw [absNorm_spanI, coneLevel_norm]
    refine (Nat.cast_le.mpr (splitCost_mono q.hS q.hD)).trans (q.hbudget.trans (ht.trans ?_))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  obtain ⟨n, hn, hn', hj, hf⟩ := principal_grid_choose J hJ
    (by positivity : 0 ≤ (1+ε/2)*h)
  exact ⟨⟨n,hf,hj,hn,by linarith only [hn',hJ']⟩⟩

namespace Grid

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
  {q : Cluster m z ε δ c C T h S} (g : Grid q)

set_option maxRecDepth 4096 in
lemma cell_spacing (he : 0 < ε) : Set.InjOn (gridMap g.n) (↑q.cell : Set O) := by
  intro x hx y hy hxy
  have hh : (h:ℝ) ≤ (1+ε/2)*h := by nlinarith
  exact gridMap_eq_of_ht ((coneCell_ht hx hy).trans_lt (hh.trans_lt g.lo)) hxy

set_option maxRecDepth 4096 in
lemma distant {d : O} (hd : ht d ≤ ε/2*h) :
    ∀ x ∈ q.cell, ∀ y ∈ q.cell, gridMap g.n y = gridMap g.n (x+d) → y = x+d := by
  intro x hx y hy he
  apply gridMap_eq_of_ht _ he
  rw [← sub_sub]
  exact (ht_sub_le _ _).trans_lt (by linarith only [coneCell_ht hy hx,g.lo,hd])

end Grid
end
end Sixteen.Front

end

section
-- ClusterMass
/- Adapted from the degree-eight cone argument, itself based on
    @zhengjieji, Seven (108bb05fa). The positions are all 256 subset sums. -/
open NumberField CMGold Seven Filter
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front
noncomputable section

open scoped Topology
open Cluster

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    {q : Cluster m z ε δ c C T h S}

set_option maxRecDepth 4096 in
private lemma mass_parameter {B : ℝ} (hB : B < 256) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/1000 ∧
      (1 + ε) * (max B 0 * (1 + ε)^8) ≤ 256 * (1 - 2 * ε) := by
  let f : ℝ → ℝ := fun x => 256 * (1 - 2 * x) - (1 + x) * (max B 0 * (1 + x)^8)
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : 0 < f 0 := by simpa [f, sub_pos] using (max_lt hB (by norm_num : (0:ℝ) < 256))
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousWithinAt
  obtain ⟨x, hx, hy, hz⟩ := ((eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
      (show (0:ℝ) < 1/1000 by norm_num))).and
      (ht.eventually (lt_mem_nhds h₀)))) : ∀ᶠ x in 𝓝[>] (0:ℝ),
        x ∈ Set.Ioi 0 ∧ x < 1/1000 ∧ 0 < f x).exists
  exact ⟨x,hx,hy.le,(sub_pos.mp hz).le⟩


set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
lemma full_mass {B : ℝ} (hB : B < 256) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/1000 ∧ 
    ∀ {m T h : ℕ} {z : O} {δ c C : ℝ} {S : Finset ℕ}
    {q : Cluster m z ε δ c C T h S} (g : Grid q) [Fintype (Γ g.n)],
    0 < T → B * q.density * Fintype.card (q.Δ g.n) ≤ ∑ x, mass (q.F g.n) x := by
  obtain ⟨ε,he,he',hnum⟩ := mass_parameter hB
  refine ⟨ε,he,he',?_⟩
  intro m T h z δ c C S q g inst ht
  have hc : (Fintype.card (q.Δ g.n) : ℝ) *
      ((frozenLevel m).absNorm * (splitB q.D : ℝ)) = (g.n : ℝ)^8 := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast q.Δ_card g.level
  have hl : 256 * (1 - 2 * ε) * (h : ℝ)^8 ≤
      (1 + ε) * q.price * (∑ x, mass (q.F g.n) x) := by
    rw [F_mass, price, ← mul_assoc]
    exact q.hmass
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg g.n) g.hi 8
  rw [mul_pow] at hpow
  rw [density, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (q.price_pos ht),
    mul_assoc B, mul_comm _ (Fintype.card (q.Δ g.n) : ℝ), hc, mul_comm (∑ x, mass (q.F g.n) x)]
  apply le_of_mul_le_mul_left _ (show 0 < 1 + ε by positivity)
  calc
    _ ≤ (1 + ε) * (max B 0 * ((1 + ε)^8 * (h : ℝ)^8)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (le_max_left _ _) hpow (by positivity)
        (le_max_right _ _)) (by positivity)
    _ ≤ 256 * (1 - 2 * ε) * (h : ℝ)^8 := by
      rw [← mul_assoc (max B 0), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    _ ≤ _ := hl.trans_eq (mul_assoc _ _ _)



set_option maxRecDepth 4096 in
structure Fits {I : Type} (z : O) (m h : ℕ) (ε : ℝ) (U : I → O) : Prop where
  units : ∀ u, IsUnit (U u)
  frozen : ∀ u, Ideal.Quotient.mk (frozenLevel m) (U u) = 1
  small : ∀ x i u, ht (shift z x i (U u)) ≤ ε/2*h

namespace Grid

variable (g : Grid q) [Fintype (Γ g.n)] {I : Type} [Fintype I] [Nonempty I]
   {U : I → O} (hu : Fits z m h ε U)

include hu in
set_option maxRecDepth 4096 in
lemma missing (hn : ¬ Represents z) (x : Vertex) (i : Fin 8) :
    (𝔼 ξ, signed (gridMap g.n) z U (q.F g.n) x i ξ) = 0 := by
  rw [signed_eq]
  refine Finset.expect_eq_zero fun u _ => ?_
  rw [Cluster.F,Cluster.F,lift_product _ _ _ _ (q.P_support _) _ (g.distant (hu.small x i u))]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hi : q.P x y = 0
  · exact mul_eq_zero_of_left hi _
  apply mul_eq_zero_of_right
  by_contra hj
  apply hn
  apply of_unit_difference (q.P_prime _ _ hi) (q.P_prime _ _ hj) ((unit_edge i x).mul (hu.units u))
  unfold shift
  ring

include hu in
set_option maxRecDepth 4096 in
theorem heavy {p : ℝ} (he : 0 < ε) (hp : 0 < p)
    (hm : 256*p*Fintype.card (q.Δ g.n) ≤ ∑ x, mass (q.F g.n) x) (hn : ¬ Represents z) :
    ∃ x, 0 < mass (q.F g.n) x ∧
    2*p*mass (q.F g.n) x ≤ loss (gridMap g.n) z U (q.F g.n x) := by
  refine cost_witness _ _ _ _ _ hp ?_ (q.F_support g.n) hm
    (fun x i u => q.shift_mem g.n (hu.frozen u) x i) (g.missing hu hn)
  intro x y
  rcases q.F_indicator (g.cell_spacing he) x y with hx|hx <;> rw [hx] <;> norm_num

end Grid

set_option maxRecDepth 4096 in
theorem grid_selection (m : ℕ) (hz : Admissible z) (he : 0 < ε) (he' : ε ≤ 1/1000) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∃ q : Cluster m z ε δ c C T (gridSide δ T) ∅, Nonempty (Grid q) := by
  obtain ⟨δ,c,C,hδ,hc,hC,hs⟩ := select_cluster m z hz he (by linarith)
  refine ⟨δ,c,C,hδ,hc,hC,?_⟩
  filter_upwards [hs,shellSplit_bound m, gridSide_bounds hδ,
    grid_eventually (by positivity : 0 < 4 * δ) he] with T hT hS hside hg
  obtain ⟨q⟩ := hT _ hside.1 hside.2.2 ∅ rfl (by intro p hp; simp at hp) hS
  exact ⟨q,hg _ hside.2.1 q⟩

end
end Sixteen.Front

end

section
-- ClusterGoal
/- A reduction to estimates on one indicator at a time, allowing arbitrary
   choices of unit averages at each sufficiently large scale. -/
open Filter Polynomial
open scoped Classical
namespace Sixteen.Front
noncomputable section

def Success {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    {q : Cluster m z ε δ c C T h S} (g : Grid q) [Fintype (Γ g.n)] (B : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (U : I → O), Fits z m h ε U ∧
    ∀ x, 0 < mass (q.F g.n) x →
      loss (gridMap g.n) z U (q.F g.n x) ≤ B * q.density * mass (q.F g.n) x

def Estimate (z : O) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/1000 → ∃ m : ℕ,
    ∀ δ c C : ℝ, 0 < δ → 0 < c → 0 < C →
      (∀ᶠ T : ℕ in atTop, ∃ q : Cluster m z ε δ c C T (gridSide δ T) ∅, Nonempty (Grid q)) →
      ∃ᶠ T : ℕ in atTop, ∃ (q : Cluster m z ε δ c C T (gridSide δ T) ∅) (g : Grid q),
        let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
        Success g B

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem of_estimate {z : O} (ha : Admissible z) {B : ℝ} (hb : B < 2) (hs : Estimate z B) :
    Represents z := by
  let r := (max B 0+2)/4
  have h₀ : max B 0 < 2 := max_lt hb (by norm_num)
  have h₁ : 0 < r := by unfold r; linarith [le_max_right B (0:ℝ)]
  have h₂ : B < 2*r := by unfold r; linarith [le_max_left B (0:ℝ)]
  obtain ⟨ε,he,he',hm⟩ := full_mass (show 256*r < 256 by unfold r; linarith)
  obtain ⟨m,h⟩ := hs ε he he'
  obtain ⟨δ,c,C,hd,hc,hC,hg⟩ := grid_selection m ha he he'
  obtain ⟨T,⟨q,g,hu⟩,ht⟩ := ((h δ c C hd hc hC hg).and_eventually (eventually_gt_atTop 0)).exists
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  obtain ⟨I,hI,hI',U,hU,hU'⟩ := hu
  let _ : Fintype I := hI
  let _ : Nonempty I := hI'
  have hp := q.density_pos ht
  have hp' := hm g ht
  rw [mul_assoc 256] at hp'
  by_contra hn
  obtain ⟨x,hx,hx'⟩ := g.heavy hU he (mul_pos h₁ hp) hp' hn
  rw [← mul_assoc 2] at hx'
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h₂ hp) hx).not_ge
    (hx'.trans (hU' x hx))

theorem reduce_cluster (hs : ∀ z : O, z ≠ 0 → Admissible z → ∃ B : ℝ, B < 2 ∧ Estimate z B) :
    (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 8 + 1}
    let mk16 : (Fin 8 → ℤ) → Polynomial ℤ ⧸ I := fun a =>
      Ideal.Quotient.mk I (∑ k : Fin 8, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ))
    ∀ a : Fin 8 → ℤ,
      Even (∑ k : Fin 8, a k) →
      ∃ p q : Polynomial ℤ ⧸ I, Prime p ∧ Prime q ∧ p + q = mk16 a) := by
  intro I mk16 a ha
  change Represents (vector16 a)
  apply represents_ringEquiv quotientEquiv
  by_cases hz : quotientEquiv (vector16 a) = 0
  · rw [hz]
    exact represents_zero
  have had := even_admissible a ha
  obtain ⟨B,hB,h⟩ := hs _ hz had
  exact of_estimate had hB h

end
end Sixteen.Front

end

section
-- AxisBounds
open scoped Classical ComplexConjugate
open NumberField CMGold
namespace Sixteen.Front
noncomputable section

set_option maxRecDepth 4096 in
lemma spin_injective : Function.Injective periodRotate := by
  let R := periodRotate
  let f := R.comp (R.comp (R.comp R))
  have he : f root16 = root16 := by
    simp only [f,R,RingHom.comp_apply,periodRotate_root,map_pow,← pow_mul]
    rw [show 3*(3*(3*3)) = 16*5+1 by decide,pow_succ,pow_mul, primitive.pow_eq_one,one_pow,one_mul]
  have hf : f.toIntAlgHom = (RingHom.id O).toIntAlgHom :=
    periodBasis.algHom_ext (by rw [periodBasis_gen]; exact he)
  have hh : Function.LeftInverse (R.comp (R.comp R)) R :=
    fun x => DFunLike.congr_fun hf x
  exact hh.injective

set_option maxRecDepth 4096 in
lemma places_injective (i : Fin 4) : Function.Injective (wedgeEmb i) := by
  fin_cases i
  · exact embedO_injective
  · exact embedO_injective.comp spin_injective
  · exact (embedO_injective.comp spin_injective).comp spin_injective
  · exact ((embedO_injective.comp spin_injective).comp spin_injective).comp spin_injective

set_option maxRecDepth 4096 in
lemma real_norm {m : ℕ} {u : Oˣ} (hu : u ∈ coneE (frozenLevel m)) (i : Fin 4) :
    ((wedgeEmb i (u : O)).re : ℂ) = wedgeEmb i (u : O) :=
  wedgeEmb_real ((coneE_mem _ _).mp hu).1 i

set_option maxRecDepth 4096 in
lemma unit_bound {m : ℕ} {u : Oˣ} (hu : u ∈ coneE (frozenLevel m)) {L : ℝ}
    (h : ∀ i, unitLog (wedgeEmb i) u ≤ L) : ‖emb (u : O)‖ ≤ Real.exp L := by
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).mpr
  intro v
  let σ : O →+* ℂ := v.embedding.comp (algebraMap O K)
  have hi : Function.Injective σ := v.embedding.injective.comp RingOfIntegers.coe_injective
  obtain ⟨i,he⟩ := wedgeEmb_complete σ hi ((coneE_mem _ _).mp hu).1
  change ‖σ (u : O)‖ ≤ _
  rw [he]
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr (u.isUnit.map _).ne_zero)).mp (h i)

set_option maxRecDepth 4096 in
def side (p : Fin 4) (i : Fin 8) := wedgeEmb p (direction i)
set_option maxRecDepth 4096 in
def det (x y : ℂ) := x*conj y-y*conj x
set_option maxRecDepth 4096 in
def coef (x y : ℂ) := 2 * ‖y‖ / ‖det x y‖

set_option maxRecDepth 4096 in
lemma by_det (x y a b : ℂ) (h : det x y ≠ 0) (ha : conj a = a) (hb : conj b = b) :
    ‖a‖ ≤ coef x y * ‖x*a + y*b‖ := by
  have he : a*det x y = det (x*a+y*b) y := by
    simp only [det,map_add,map_mul,ha,hb]
    ring
  rw [coef,div_mul_eq_mul_div,le_div_iff₀ (norm_pos_iff.mpr h),← norm_mul,he,det]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul,RCLike.norm_conj]
  exact le_of_eq (by ring)

set_option maxRecDepth 4096 in
theorem uniform_coefficient :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p i j, i ≠ j →
      ∀ a b : ℂ, conj a = a → conj b = b →
        ‖a‖ ≤ C * ‖side p i * a + side p j * b‖ := by
  let f := fun v : Fin 4 × Fin 8 × Fin 8 =>
    coef (side v.1 v.2.1) (side v.1 v.2.2)
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro p i j hij a b ha hb
  have h : det (side p i) (side p j) ≠ 0 :=
    nonparallel _ (places_injective p) hij
  refine (by_det _ _ a b h ha hb).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (hC (Set.mem_range_self (p,i,j))).trans (le_max_right _ _)

end
end Sixteen.Front

end

section
-- Digit
/- A digit at one archimedean place. The spacing estimate is adapted from
   WedgeReal, with roots of unity now giving directions in a complex plane. -/
open scoped Classical ComplexConjugate
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front
noncomputable section

private lemma delta_digit {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ : 1 / (2*k:ℝ) ≤ δ)
    (hδ' : δ ≤ 1/(k:ℝ)) (x : Fin k) :
    Real.exp (x.val*δ) ≤ 3 ∧ ∀ y : Fin k, x < y →
      1 ≤ (2*k:ℝ) * (Real.exp (y.val*δ) - Real.exp (x.val*δ)) := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hδ0 : 0 ≤ δ := (by positivity : (0:ℝ) ≤ 1/(2*k:ℝ)).trans hδ
  constructor
  · apply le_trans _ Real.exp_one_lt_three.le
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr x.isLt.le) hδ0).trans
      ((mul_le_mul_of_nonneg_left hδ' hk'.le).trans_eq (mul_one_div_cancel hk'.ne'))
  intro y h
  have hxy : (x.val:ℝ) + 1 ≤ y.val := by exact_mod_cast (show x.val + 1 ≤ y.val from h)
  have he : Real.exp (x.val*δ) + δ ≤ Real.exp (y.val*δ) := by
    apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hδ0))
    rw [add_mul, one_mul, Real.exp_add]
    have hx := Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg x.val) hδ0)
    linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp δ) (Real.exp_pos (x.val*δ)).le,mul_le_mul_of_nonneg_right hx hδ0]
  rw [mul_comm, ← div_le_iff₀ (by positivity : (0:ℝ) < 2*k)]
  linarith

private lemma delta_diff {k : ℕ} {δ C M : ℝ} (hk : 0 < k) (hδ : 1 / (2*k:ℝ) ≤ δ)
    (hδ' : δ ≤ 1/(k:ℝ)) (hC : 0 < C) (hM : 0 < M)
    {d : ℂ} (hd : ‖d‖ ≤ C) (hd' : 1 ≤ C*‖d‖)
    (u : Fin k → ℂ) (hu : ∀ x, ‖u x‖ = M*Real.exp (x.val*δ))
    (x y : Fin k) :
    ‖d*u x - d*u y‖ ≤ 6*C*M ∧
    (x ≠ y → M ≤ (2*(k:ℝ)*C)*‖d*u x - d*u y‖) := by
  have h (x : Fin k) : ‖d*u x‖ ≤ C*(M*3) := by
    rw [norm_mul, hu]
    exact mul_le_mul hd (mul_le_mul_of_nonneg_left (delta_digit hk hδ hδ' x).1 hM.le)
      (by positivity) hC.le
  have hgap (x y : Fin k) (hxy : x < y) :
      M ≤ (2*(k:ℝ)*C)*‖d*u y - d*u x‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (norm_sub_norm_le (d*u y) (d*u x))
      (by positivity : 0 ≤ 2*(k:ℝ)*C))
    rw [norm_mul, norm_mul, hu, hu]
    refine (le_mul_of_one_le_right hM.le (one_le_mul_of_one_le_of_one_le hd'
      ((delta_digit hk hδ hδ' x).2 y hxy))).trans_eq ?_
    ring
  constructor
  · exact (norm_sub_le _ _).trans (by linarith [h x,h y])
  · intro hxy
    rcases lt_or_gt_of_ne hxy with hxy|hxy
    · rw [norm_sub_rev]
      exact hgap x y hxy
    · exact hgap y x hxy

structure Digit (m : ℕ) (p : Fin 4) (k : ℕ) where
  g : Oˣ
  mem : g ∈ coneE (frozenLevel m)
  lo : 1 / (2*k:ℝ) ≤ unitLog (wedgeEmb p) g
  hi : unitLog (wedgeEmb p) g ≤ 1/(k:ℝ)

variable {m k : ℕ} {p : Fin 4}

theorem digit_exists (hm : 0 < m) (hk : 0 < k) (p : Fin 4) : Nonempty (Digit m p k) := by
  obtain ⟨g,hg,hg',hg''⟩ := slot hm p
    (show 1/(2*k:ℝ) < 1/(k:ℝ) from one_div_lt_one_div_of_lt
      (by positivity) (by have := Nat.cast_pos (α:=ℝ) |>.mpr hk; linarith))
  exact ⟨⟨g,hg,hg'.le,hg''.le⟩⟩

namespace Digit

variable (d : Digit m p k)

def unit (a : Oˣ) (x : Fin k) := a * d.g ^ x.val

lemma mem_unit {a : Oˣ} (ha : a ∈ coneE (frozenLevel m)) (x : Fin k) :
    d.unit a x ∈ coneE (frozenLevel m) :=
  Subgroup.mul_mem _ ha (Subgroup.pow_mem _ d.mem _)

def put (a : Oˣ) (i : Fin 8) (x : Fin k) : O := direction i * d.unit a x

lemma norm (a : Oˣ) (x : Fin k) :
    ‖wedgeEmb p (d.unit a x : O)‖ =
      ‖wedgeEmb p (a : O)‖ * Real.exp (x.val * unitLog (wedgeEmb p) d.g) := by
  simp only [unit,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,norm_mul,norm_pow,Real.exp_nat_mul,
    unitLog,Real.exp_log (norm_pos_iff.mpr (d.g.isUnit.map (wedgeEmb p)).ne_zero)]

lemma gap (a : Oˣ) {x y : Fin k} (h : x ≠ y) :
    ‖wedgeEmb p (a : O)‖ ≤ (2*k:ℝ)*‖wedgeEmb p (d.unit a x : O) - wedgeEmb p (d.unit a y : O)‖ := by
  have ht := (delta_diff (Fin.pos x) d.lo d.hi (C:=1) zero_lt_one
    (norm_pos_iff.mpr (a.isUnit.map (wedgeEmb p)).ne_zero)
    (d:=1) (by simp) (by simp) _ (d.norm a) x y).2 h
  simpa using ht

lemma fixed {a : Oˣ} (ha : a ∈ coneE (frozenLevel m)) (x y : Fin k) :
    conj (wedgeEmb p (d.unit a x : O) - wedgeEmb p (d.unit a y : O)) =
      wedgeEmb p (d.unit a x : O) - wedgeEmb p (d.unit a y : O) := by
  rw [map_sub]
  have h (x : Fin k) : conj (wedgeEmb p (d.unit a x : O)) = wedgeEmb p (d.unit a x : O) := by
    conv_lhs => rw [← real_norm (d.mem_unit ha x) p]
    rw [Complex.conj_ofReal,real_norm (d.mem_unit ha x)]
  rw [h,h]

end Digit

theorem gap_pair :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {m k : ℕ} {p : Fin 4} (d : Digit m p k)
      {a b : Oˣ}, a ∈ coneE (frozenLevel m) → b ∈ coneE (frozenLevel m) →
      ∀ {i j : Fin 8}, i ≠ j → ∀ {w x y z : Fin k}, w ≠ x →
      ‖wedgeEmb p (a : O)‖ ≤ (2*k*C:ℝ)*
        ‖wedgeEmb p (d.put a i w + d.put b j y - (d.put a i x + d.put b j z))‖ := by
  obtain ⟨C,hC,h⟩ := uniform_coefficient
  refine ⟨C,hC,?_⟩
  intro m k p d a b ha hb i j hij w x y z hne
  refine (d.gap a hne).trans ?_
  rw [mul_assoc (2*k:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (h p i j hij _ _ (d.fixed ha w x) (d.fixed hb y z)).trans_eq ?_
  simp only [Digit.put,side,map_sub,map_add,map_mul,mul_sub,add_sub_add_comm]

end
end Sixteen.Front

end

section
-- Stack
/- Assemble independent rows without assuming a full product of active slots.
   Adapted from the real wedge calculation in the conductor-20 proof. -/
open Finset
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front
noncomputable section

lemma sum_gap {N : ℕ} (v : Fin N → ℂ) {b B E A : ℝ}
    (hb : 0 < b) (hB : 0 < B) (hE : 0 < E) (hA : 1 + 2*b*B ≤ A)
    (hu : ∀ i, ‖v i‖ ≤ b*E*A^i.val)
    (hl : ∀ i, v i ≠ 0 → E*A^i.val ≤ B*‖v i‖)
    (hn : ∃ i, v i ≠ 0) :
    E ≤ 2*B*‖∑ i, v i‖ := by
  let s := Finset.univ.filter (fun i => v i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s Fin.val hs
  have ha : 1 ≤ A := by nlinarith [mul_pos hb hB]
  have ha' : 0 < A := zero_lt_one.trans_le ha
  let T := s.erase j
  have hm : T.image Fin.val ⊆ Finset.range j.val := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_range.mpr ((hmax i hmem).lt_of_ne (fun h => hne (Fin.ext h)))
  have hp : ‖∑ i ∈ T, v i‖ ≤ b*E*(∑ n ∈ Finset.range j.val, A^n) := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_injOn Fin.val
      Fin.val_injective.injOn hm (fun i _ => hu i) (fun _ _ _ => by positivity))
  have hg : 2*B*‖∑ i ∈ T, v i‖ ≤ E*(A^j.val - 1) := by
    rw [← geom_sum_mul_of_one_le ha]
    have hsum : (0:ℝ) ≤ ∑ n ∈ Finset.range j.val, A^n := by positivity
    calc
      _ ≤ 2*B*(b*E*(∑ n ∈ Finset.range j.val, A^n)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = E*((∑ n ∈ Finset.range j.val, A^n)*(2*b*B)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) hsum) hE.le
  have hj' := hl j (Finset.mem_filter.mp hj).2
  have he : ∑ i, v i = (∑ i ∈ T, v i) + v j := by
    rw [show T = s.erase j from rfl, Finset.sum_erase_add _ _ hj]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hn =>
      by_contra fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)).symm
  rw [he]
  have hw := norm_sub_le ((∑ i ∈ T, v i) + v j) (∑ i ∈ T, v i)
  rw [add_sub_cancel_left] at hw
  have hi := mul_le_mul_of_nonneg_left hw hB.le
  nlinarith [mul_nonneg hB.le (norm_nonneg (v j))]


variable {L : Type} [Fintype L] [DecidableEq L] {G : Type} [AddCommGroup G] {p : Fin 4}

def stack (W : L → Finset O) : Finset O :=
  (Fintype.piFinset W).image fun w => ∑ i, w i

def Free (W : L → Finset O) : Prop :=
  Set.InjOn (fun w : L → O => ∑ i, w i) (↑(Fintype.piFinset W))

lemma Free.count {W : L → Finset O} (h : Free W) :
    (stack W).card = ∏ i, (W i).card :=
  (card_image_of_injOn h).trans (Fintype.card_piFinset W)

omit [Fintype L] in
private lemma addchar_total (ξ : AddChar G ℂ) (y : L → G) (s : Finset L) :
    ξ (∑ l ∈ s, y l) = ∏ l ∈ s, ξ (y l) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.sum_insert hl, AddChar.map_add_eq_mul, ih, Finset.prod_insert hl]

theorem Free.symbol {W : L → Finset O} (h : Free W) (π : O →+ G) (ξ : AddChar G ℂ) :
    wedgeSymbol π (stack W) ξ = ∏ i, wedgeSymbol π (W i) ξ := by
  simp only [wedgeSymbol,expect_eq_sum_div_card]
  rw [h.count,stack,sum_image h,Nat.cast_prod,prod_div_distrib,prod_univ_sum]
  simp only [map_sum,addchar_total]

def Separated (p : Fin 4) (E B : ℝ) (S : Finset O) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → E ≤ B * ‖wedgeEmb p (x-y)‖

def SizeAt (p : Fin 4) (E : ℝ) (S : Finset O) : Prop :=
  ∀ x ∈ S, ‖wedgeEmb p x‖ ≤ E

def Scaled {N : ℕ} (p : Fin 4) (E A b B : ℝ) (W : Fin N → Finset O) : Prop :=
  0 < E ∧ 0 < b ∧ 0 < B ∧ 1 + 2*(2*b)*B ≤ A ∧
  ∀ j, SizeAt p (b*E*A^j.val) (W j) ∧ Separated p (E*A^j.val) B (W j)

lemma SizeAt.stack {W : L → Finset O} {H : L → ℝ}
    (h : ∀ j, SizeAt p (H j) (W j)) :
    SizeAt p (∑ j, H j) (Front.stack W) := by
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  rw [map_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => h j _ (Fintype.mem_piFinset.mp hx j))

lemma Scaled.gap {N : ℕ} {W : Fin N → Finset O} {E A b B : ℝ}
    (h : Scaled p E A b B W) {x y : Fin N → O}
    (hx : x ∈ Fintype.piFinset W) (hy : y ∈ Fintype.piFinset W) (hn : x ≠ y) :
    E ≤ 2*B*‖wedgeEmb p ((∑ i, x i) - (∑ i, y i))‖ := by
  obtain ⟨hE,hb,hB,hA,hW⟩ := h
  let v i := wedgeEmb p (x i - y i)
  rw [← sum_sub_distrib,map_sum]
  refine sum_gap v (by positivity : 0 < 2*b) hB hE hA ?_ ?_ ?_
  · intro i
    rw [show v i = wedgeEmb p (x i) - wedgeEmb p (y i) by rw [← map_sub]]
    refine (norm_sub_le _ _).trans ?_
    have h₁ := (hW i).1 _ (Fintype.mem_piFinset.mp hx i)
    have h₂ := (hW i).1 _ (Fintype.mem_piFinset.mp hy i)
    linarith only [h₁,h₂]
  · intro i hi
    exact (hW i).2 _ (Fintype.mem_piFinset.mp hx i) _ (Fintype.mem_piFinset.mp hy i)
      (fun he => hi (by simp [v,he]))
  · by_contra! hz
    exact hn (funext fun i => sub_eq_zero.mp (places_injective p ((hz i).trans (map_zero _).symm)))

theorem Scaled.build {N : ℕ} {W : Fin N → Finset O} {E A b B : ℝ}
    (h : Scaled p E A b B W) :
    Free W ∧ Separated p E (2*B) (stack W) := by
  constructor
  · intro x hx y hy he
    by_contra hn
    have hw := h.gap hx hy hn
    change (∑ i, x i) = (∑ i, y i) at he
    rw [he,sub_self,map_zero,norm_zero,mul_zero] at hw
    exact h.1.not_ge hw
  · intro u hu v hv hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact h.gap hx hy (by rintro rfl; exact hn rfl)

end
end Sixteen.Front

end

section
-- Combine
open Finset
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

variable {G : Type} [AddCommGroup G] {p : Fin 4} {A B : Finset O} {R T : ℝ}

def combine (A B : Finset O) := (A ×ˢ B).image (fun x => x.1 + x.2)

def Direct (A B : Finset O) : Prop :=
  Set.InjOn (fun x : O × O => x.1 + x.2) (↑(A ×ˢ B))

lemma Direct.card (h : Direct A B) : (combine A B).card = A.card * B.card :=
  (card_image_of_injOn h).trans (card_product _ _)

lemma Direct.symbol (h : Direct A B) (π : O →+ G) (ξ : AddChar G ℂ) :
    wedgeSymbol π (combine A B) ξ = wedgeSymbol π A ξ * wedgeSymbol π B ξ := by
  simp only [wedgeSymbol,expect_eq_sum_div_card]
  rw [h.card,combine,sum_image h,Nat.cast_mul,div_mul_div_comm,sum_product]
  simp only [map_add,AddChar.map_add_eq_mul,sum_mul,mul_sum]
  rw [sum_comm]

lemma SizeAt.combine (ha : SizeAt p R A) (hb : SizeAt p T B) :
    SizeAt p (R+T) (Front.combine A B) := by
  intro z hz
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hz
  rw [map_add]
  exact (norm_add_le _ _).trans
    (add_le_add (ha _ (mem_product.mp h).1) (hb _ (mem_product.mp h).2))

lemma SizeAt.mono (ha : SizeAt p R A) (h : R ≤ T) : SizeAt p T A :=
  fun x hx => (ha x hx).trans h

theorem Separated.direct {E D : ℝ} (ha : Separated p E D A) (hb : SizeAt p R B)
    (hd : 0 ≤ D) (he : D*(2*R) < E) : Direct A B := by
  rintro ⟨a,b⟩ hab ⟨a',b'⟩ hab' h
  obtain ⟨h₁,h₂⟩ : a ∈ A ∧ b ∈ B := mem_product.mp hab
  obtain ⟨h₃,h₄⟩ : a' ∈ A ∧ b' ∈ B := mem_product.mp hab'
  change a+b = a'+b' at h
  have h' : a = a' := by
    by_contra hn
    have hh := ha a h₁ a' h₃ hn
    rw [show a-a' = b'-b by linear_combination h, map_sub] at hh
    refine he.not_ge (hh.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hd))
    rw [two_mul]
    exact add_le_add (hb b' h₄) (hb b h₂)
  exact Prod.ext h' (add_left_cancel ((congrArg (· + b) h'.symm).trans h))

def singletonDigit {m k : ℕ} (d : Digit m p k) (a : Oˣ) (i : Fin 8) : Finset O :=
  univ.image (d.put a i)

variable {m k : ℕ} (d : Digit m p k)

lemma put_eq {a : Oˣ} {i : Fin 8} : Function.Injective (d.put a i) := by
  intro x y hxy
  have h : d.unit a x = d.unit a y :=
    Units.ext (mul_left_cancel₀ (show direction i ≠ 0 from (roots_units i).ne_zero) hxy)
  by_contra hn
  have ht := d.gap a hn
  rw [h,sub_self,norm_zero,mul_zero] at ht
  exact (norm_pos_iff.mpr (a.isUnit.map (wedgeEmb p)).ne_zero).not_ge ht

lemma count_one (a : Oˣ) (i : Fin 8) : (singletonDigit d a i).card = k := by
  rw [singletonDigit,card_image_of_injective _ (put_eq d),card_univ,Fintype.card_fin]

lemma symbol_one (a : Oˣ) (i : Fin 8) (π : O →+ G) (ξ : AddChar G ℂ) :
    wedgeSymbol π (singletonDigit d a i) ξ = 𝔼 x, ξ (π (d.put a i x)) := by
  simp only [wedgeSymbol,expect_eq_sum_div_card,count_one,card_univ,Fintype.card_fin]
  rw [singletonDigit,sum_image (put_eq d).injOn]

lemma direct_pair {a b : Oˣ} (ha : a ∈ coneE (frozenLevel m)) (hb : b ∈ coneE (frozenLevel m))
    {i j : Fin 8} (hij : i ≠ j) :
    Direct (singletonDigit d a i) (singletonDigit d b j) := by
  obtain ⟨C,_,h⟩ := gap_pair
  rintro ⟨v,w⟩ h₁ ⟨u,t⟩ h₂ he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_product.mp h₁).1
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_product.mp h₂).1
  obtain ⟨l,hl,rfl⟩ := mem_image.mp (mem_product.mp h₁).2
  obtain ⟨r,hr,rfl⟩ := mem_image.mp (mem_product.mp h₂).2
  change d.put a i x + d.put b j l = d.put a i y + d.put b j r at he
  have he' : x = y := by
    by_contra hn
    have ht := h d ha hb hij (y:=l) (z:=r) hn
    rw [he,sub_self,map_zero,norm_zero,mul_zero] at ht
    exact (norm_pos_iff.mpr (a.isUnit.map (wedgeEmb p)).ne_zero).not_ge ht
  subst y
  exact Prod.ext rfl (add_left_cancel he)

end
end Sixteen.Front

end
