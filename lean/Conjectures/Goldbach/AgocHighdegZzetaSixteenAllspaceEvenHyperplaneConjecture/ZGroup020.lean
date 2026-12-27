import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup019

-- SPDX-License-Identifier: Apache-2.0

section
-- Spin
/- The price comparison follows the argument of Sixteen.Aux.Region.scale
   adapted from the community conductor 20 proof, d6fe13e96, Apache-2.0. -/
open Seven
open scoped Classical BigOperators
open Real Finset Filter
namespace Sixteen.Three
noncomputable section
open Sixteen.Aux Sixteen.ConeSelection

set_option maxRecDepth 4096 in
def block (m : ℕ) (t : ℝ) (V : Finset ℤ) := baseBox m t ×ˢ V
set_option maxRecDepth 4096 in
def wide (m : ℕ) (t : ℝ) (V : Finset ℤ) := wideBox m t ×ˢ V
set_option maxRecDepth 4096 in
def arms (m : ℕ) (t : ℝ) := block m t {0}
set_option maxRecDepth 4096 in
def swing (m : ℕ) (t v : ℝ) (V : Finset ℤ) := threshold m t v * sqrt V.card
set_option maxRecDepth 4096 in
def step (t v : ℝ) (V : Finset ℤ) := v * lowBase t / sqrt V.card

variable {m n k : ℕ} {t b R S c v A : ℝ} {z : O} {V : Finset ℤ}

set_option maxRecDepth 4096 in
lemma block_sub (m : ℕ) (t : ℝ) (V : Finset ℤ) : block m t V ⊆ wide m t V :=
  product_subset_product (unitSquare_sub m _) (Subset.refl _)

set_option maxRecDepth 4096 in
lemma block_add {j i : I} (hj : j ∈ arms m t) (hi : i ∈ block m t V) :
    i + j ∈ wide m t V := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hj
  obtain ⟨h₃,h₄⟩ := mem_product.mp hi
  exact mem_product.mpr ⟨unitSquare_add h₁ h₃, by rw [Prod.snd_add,mem_singleton.mp h₂,add_zero]; exact h₄⟩

set_option maxRecDepth 4096 in
lemma arms_size (m : ℕ) (t : ℝ) : ((arms m t).card : ℝ) = rankSize m t := by
  simp [arms, block, rankSize]

set_option maxRecDepth 4096 in
lemma block_size (m : ℕ) (t : ℝ) (V : Finset ℤ) :
    ((block m t V).card : ℝ) = rankSize m t * V.card := by
  rw [block, card_product, Nat.cast_mul, rankSize]

set_option maxRecDepth 4096 in
lemma swing_eq (m : ℕ) (t v : ℝ) (hV : V.Nonempty) :
    swing m t v V = step t v V * (block m t V).card := by
  have hp : 0 < (V.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hV)
  rw [swing, step, threshold, block_size, div_mul_eq_mul_div,
    eq_div_iff (sqrt_pos.mpr hp).ne', mul_assoc, mul_self_sqrt hp.le]
  ring

set_option maxRecDepth 4096 in
structure Supply (m : ℕ) (z : O) (t c : ℝ) (V : Finset ℤ) : Prop where
  base : Ready m z t c 1
  sample : V.Nonempty
  narrow : (V.card : ℝ) ≤ sqrt t
  small : (V.card : ℝ) * 16 ≤ t^100
  box : ∀ i ∈ wide m t V, Box m i (1*t^100)
  house : ∀ σ : K →+* ℂ, ∀ i ∈ block m t V, ‖σ (unitFrequency m z i)‖ ≤ exp (t^100)
  height : ∀ i ∈ block m t V, CMGold.ht (unitFrequency m z i) ≤ ⌊exp (0.0003 * slideBudget t)⌋₊
  large : (t^100)^2 ≤ exp (slideBudget t/10000)
  thin : Thin t 1 1

namespace Supply
variable (a : Supply m z t c V)
include a

set_option maxRecDepth 4096 in
lemma one : 1 ≤ (V.card : ℝ) := by exact_mod_cast card_pos.mpr a.sample

set_option maxRecDepth 4096 in
lemma positive : 0 < (V.card : ℝ) := zero_lt_one.trans_le a.one

set_option maxRecDepth 4096 in
lemma thresh (hv : 1 ≤ v) : 0 < swing m t v V :=
  mul_pos (a.base.thresh hv) (sqrt_pos.mpr a.positive)

set_option maxRecDepth 4096 in
lemma count : ((block m t V).card : ℝ) ≤ (t^100)^3 := by
  rw [block_size,rankSize]
  refine (mul_le_mul_of_nonneg_right a.base.count (Nat.cast_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right a.small (sq_nonneg (t^100))]

set_option maxRecDepth 4096 in
lemma long : 1 ≤ t^100 := by linarith only [a.one,a.small]

set_option maxRecDepth 4096 in
lemma poly : sqrt (V.card : ℝ) ≤ t^100 := by
  have h := le_self_pow₀ a.long (by decide : 2 ≠ 0)
  exact (sqrt_le_iff.mpr ⟨by linarith only [a.long],by linarith only [a.small,h,a.one]⟩)

set_option maxRecDepth 4096 in
lemma narrow_wide : Narrow t (wide m t V) := by
  have h : (wide m t V).image Prod.snd ⊆ V := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_product.mp hj).2
  exact ⟨a.one.trans a.narrow, (Nat.cast_le.mpr (card_le_card h)).trans a.narrow⟩

set_option maxRecDepth 4096 in
lemma window (hv : 1 ≤ v) : exp (-(slideBudget t/10000)) ≤ step t v V := by
  have hl := a.long
  have hp := a.positive
  have ht := a.base.pos
  rw [exp_neg, inv_eq_one_div, step, lowBase, ← mul_div_assoc, div_div]
  apply (one_div_le_one_div_of_le (by positivity) a.large).trans
  rw [sq]
  have h := one_le_mul_of_one_le_of_one_le hv (one_le_sqrt.mpr a.base.scale)
  exact div_le_div₀ (zero_le_one.trans h) h (by positivity)
    (mul_le_mul_of_nonneg_left a.poly (by positivity))

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
lemma scale (s : Region (t^100) b R S k) (hv : 1 ≤ v) (h : Paid (t^100) (threshold m t v) k)
    (i : ℕ) (hi : i ≤ feeRank (t^100)) :
    SectorScale (t^100) (log (t^100)) b (angleGap R) (sqrt (arms m t).card)
      (lowCost (t^100) k * V.card) (topCost (t^100) k * V.card)
      (swing m t v V) k (block m t V).card i (angleOrder (t^100))
      (sampleOrder (t^100) k) (feeRank (t^100) + 1) := by
  rw [arms_size]
  have hm := (Nat.cast_le.mpr hi : (i:ℝ) ≤ feeRank (t^100)).trans s.level.rank
  have ht := s.positive
  have hb := s.many
  have hl := s.large
  have hlog : 0 < log (t^100) := by linarith
  have hρ := a.base.gain
  refine ⟨by linarith,by linarith only [s.big],s.room,(exp_log ht).symm.le,s.index,
    by linarith,s.few,?_,hm,?_,?_,?_,hm.trans hρ,(exp_pos _).le,s.mass_decay a.count hi,
    a.thresh hv,?_,?_,by unfold topCost; positivity,?_⟩
  · exact (mul_le_mul s.few s.angles (Nat.cast_nonneg _) hlog.le).trans_eq (by ring)
  · push_cast
    linarith only [s.level.rank,s.big]
  · exact le_trans (by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hlog.le]) s.sample_lo
  · exact pos_of_mul_pos_right (ht.trans_le hρ) hlog.le
  · unfold lowCost
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) s.kpos) (one_le_pow₀ s.level.one)) a.one
  · rw [mul_pow, swing, mul_pow, show (4:ℕ) = 2*2 by decide, pow_mul (sqrt _),
      sq_sqrt (Nat.cast_nonneg _), mul_right_comm]
    exact mul_le_mul_of_nonneg_right (s.low_paid h) (sq_nonneg _)
  · rw [swing, mul_pow, sq_sqrt (Nat.cast_nonneg _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (s.top_paid h) (Nat.cast_nonneg _)

set_option maxRecDepth 4096 in
lemma low (k : ℕ) :
    8 * (48 * ((2*(100*k):ℕ):ℝ) * ((t^100)^2 + (wide m t V).card)) ≤
      lowCost (t^100) k * V.card := by
  rw [wide,card_product,Nat.cast_mul (wideBox m t).card]
  apply le_trans _ (mul_le_mul_of_nonneg_right (low_price_paid a.base.total) (Nat.cast_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left a.one
    (show 0 ≤ ((2*(100*k):ℕ):ℝ) * (t^100)^2 by positivity)]

set_option maxRecDepth 4096 in
lemma top (k : ℕ) :
    8 * (48 * ((2*sampleOrder (t^100) k:ℕ):ℝ) *
        ((t^100)^2 + 3 * (block m t V).card / 2)) ≤ topCost (t^100) k * V.card := by
  rw [block_size,rankSize]
  apply le_trans _ (mul_le_mul_of_nonneg_right (top_price_paid a.base.count) (Nat.cast_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left a.one
    (show 0 ≤ ((2*sampleOrder (t^100) k:ℕ):ℝ) * (t^100)^2 by positivity)]

end Supply
end
end Sixteen.Three

end

section
-- Swings
/- The slide estimate uses the certificate from the Goldbach community's
   conductor 20 proof (d6fe13e96, Apache-2.0) with a third unit direction. -/
open Seven
open scoped Classical BigOperators
open Finset Real Filter
namespace Sixteen.Three
noncomputable section
open Sixteen.ConeSelection Sixteen.Aux


variable {m n k : ℕ} {t b R S c v A c₀ C : ℝ} {z : O} {V : Finset ℤ} {r : ℚ}

set_option maxRecDepth 4096 in
def hits (n m : ℕ) [Fintype (Γ n)] (z : O) (t : ℝ) (V : Finset ℤ) (a : ℝ) :=
  Finset.univ.filter fun ξ : AddChar (Γ n) ℂ => a * (block m t V).card ≤
    ‖∑ w ∈ block m t V, ξ (unitQ (gridMap n) m z w)‖

set_option maxRecDepth 4096 in
abbrev listOne := ({()} : Finset Unit)
set_option maxRecDepth 4096 in
abbrev ones := fun (_ : Unit) (_ : I) => (1 : ℂ)

set_option maxRecDepth 4096 in
lemma swing_at [Fintype (GridGroup n)] (hV : V.Nonempty)
    (hp : 0 < swing m t v V) {ξ : AddChar (GridGroup n) ℂ}
    (h : ξ ∈ hits n m z t V (2*step t v V)) :
    2 ≤ tableSignal (block m t V) m z listOne ones (swing m t v V) ξ := by
  unfold tableSignal
  apply le_trans _ (upper_ge _ (mem_singleton_self ()))
  rw [le_div_iff₀ hp,swing_eq m t v hV,← mul_assoc]
  simpa only [waveSum,ones,one_mul] using (mem_filter.mp h).2

set_option maxRecDepth 4096 in
lemma square (m : ℕ) (t : ℝ) (V : Finset ℤ) :
    ∀ d ∈ listOne, ∑ i ∈ block m t V, ‖ones d i‖^2 ≤ 3 * (block m t V).card / 2 := by
  intro d hd
  simp only [ones,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one]
  linarith only [Nat.cast_nonneg (α:=ℝ) (block m t V).card]

set_option maxRecDepth 4096 in
def testSet (m : ℕ) (z : O) (D : ℕ) (B : Finset I) :=
  sparseDifferences B (unitFrequency m z) ∪ shortWindow B (unitFrequency m z) (2*D+2)

set_option maxRecDepth 4096 in
theorem test_finite (m : ℕ) (z : O) (D : ℕ) (B : Finset I) :
    (testSet m z D B).Finite :=
  (sparse_differences_finite _ _).union (shortWindow_finite _ _ _)

set_option maxRecDepth 4096 in
def Rare (m : ℕ) (z : O) (t v S : ℝ) (k D : ℕ) (V : Finset ℤ) : Prop :=
  ∀ (N : ℕ) [Fintype (GridGroup N)],
    Set.InjOn (gridMap N) (testSet m z D (block m t V)) →
    chance (fun x : AddChar (GridGroup N) ℂ =>
      1/4 ≤ tableSignal (block m t V) m z listOne ones (swing m t v V) x) ≤ exp (-10*(k+1:ℝ)*S)

set_option maxRecDepth 4096 in
def Setup (n : ℕ) (c t c₀ v : ℝ) (m : ℕ) (z' : O)
    (V : Finset ℤ) : Prop :=
  ∃ (N : ℕ) (_ : Fintype (Γ N)) (P : Type) (_ : Fintype P)
    (J : P → Ideal O) (_ : ∀ p, Fintype (O ⧸ J p)) (_ : ∀ p, Nontrivial (O ⧸ J p))
    (hj : ∀ p, principalGrid N ≤ J p) (R₁ : ℝ) (f : AddChar (Γ N) ℂ → ℝ) (k : ℕ),
      principalGrid N ≤ principalGrid n ∧ n ≤ N ∧
      (∀ p, J p ≠ ⊤ ∧ ((J p).absNorm : ℝ) < (c * (8*scaleT t))^8) ∧
      Pairwise (Function.onFun IsCoprime J) ∧ R₁ ≤ 0.01 * slideBudget t ∧
      sieveB (fun p => O ⧸ J p) ≤ 0.005 * slideBudget t ∧
      0 < sieveB (fun p => O ⧸ J p) ∧ gainRate (fun p => O ⧸ J p) ≤ t^100 ∧
      c₀ * v * sqrt v ≤ gainRate (fun p => O ⧸ J p) ∧
      (∀ ξ ∈ hits N m z' t V (2*step t v V), 2 ≤ f ξ) ∧
      ∀ y ≤ (0:ℝ), ∃ U, RowCertificate (fun p => O ⧸ J p) (slideMap J hj)
        (chargeSet (fun p => O ⧸ J p) (slideBudget t + R₁))
        (fun ξ => rampDiag f (gainRate (fun p => O ⧸ J p)) ξ - y)
        (penaltyRate (fun p => O ⧸ J p) k) (rampMask (fun p => O ⧸ J p) (slideMap J hj) k f)
        (exp (-0.1 * slideBudget t)^2) U


namespace Supply
variable (a : Supply m z t c V)
include a

set_option maxRecDepth 4096 in
lemma card : (listOne.card : ℝ) ≤ log (t^100) := by
  simpa [listOne] using a.base.cap

set_option maxRecDepth 4096 in
lemma derivative (g : Region (t^100) b R S k) (hv : 1 ≤ v) (d : Unit) :
    (∑ j ∈ block m t V, ‖ones d j‖ * (2*Real.pi*CMGold.ht (unitFrequency m z j))) ≤
      exp (t^100)*swing m t v V := by
  have hπ : 2*Real.pi ≤ exp (t^100/2) := by
    linarith only [g.big,pi_lt_four,add_one_le_exp (t^100/2)]
  rw [swing_eq m t v a.sample,← mul_assoc,mul_comm _ ((block m t V).card:ℝ),
    ← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j hj
  rw [ones,norm_one,one_mul]
  refine (mul_le_mul hπ ((a.height j hj).trans (Nat.floor_le (exp_pos _).le))
    (CMGold.ht_nonneg _) (exp_pos _).le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (a.window hv) (exp_pos _).le)
  rw [← exp_add,← exp_add,exp_le_exp]
  unfold slideBudget
  linarith only [a.long]

variable [∀ p : Index R S, Fintype (residue p)] [∀ p : Index R S, Nontrivial (residue p)]
    (g : Region (t^100) (sieveB (residue (R := R) (S := S))) R S k)
include g
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem sector [Fintype (GridGroup n)]
    (hr : |logBeta / logAlpha - (r:ℝ)| < 1 / (r.den : ℝ)^2) (ht : Aligned r t)
    (hv : 1 ≤ v) (hp : Paid (t^100) (threshold m t v) k)
    (hj : ∀ p : Index R S, principalGrid n ≤ ideal p)
    (hi : Set.InjOn (gridMap n)
      (testSet m z (2*sampleOrder (t^100) k) (wide m t V)))
    (β : AddChar (GridGroup n) ℂ) :
    SectorEstimate residue (slideMap ideal hj)
      (fun x => 1 ≤ tableSignal (block m t V) m z listOne ones (swing m t v V) x)
      β (feeRank (t^100)) k (log (t^100)^(10*k))⁻¹ := by
  have he : angleGap R = angleRad R ^ 2 := by
    rw [angleGap,angleRad,sq,← exp_add]
    congr 1
    ring
  exact signal_sector residue (slideMap ideal hj) ideal (fun _ _ h => coprime h) norm_lower
    (slide_zero hj) hr a.thin ht a.base.index a.base.unit (block_sub _ _ _) a.narrow_wide
    (fun _ hb _ hi => block_add hb hi) le_rfl a.box (exp_pos _).le a.house g.sample
    (g.moment_room rfl) (hi.mono Set.subset_union_left) (hi.mono Set.subset_union_right)
    (a.scale g hv hp) g.moment_cover g.level.mass
    (by positivity : 0 ≤ 2*exp (-R)) tiny g.gap_price (exp_pos _)
    he g.gap_small g.radius_small (Nat.lt_succ_self _) (g.angle_price a.count)
    (a.low k) (a.top k) le_rfl (fun _ _ _ _ => by simp [ones]) (square _ _ _) a.card a.base.cap β

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem slide {D : ℕ} (hn : 0 < n)
    (hr : |logBeta / logAlpha - (r:ℝ)| < 1 / (r.den : ℝ)^2) (ht : Aligned r t)
    (hv : 1 ≤ v) (hp : Paid (t^100) (threshold m t v) k)
    (hg : c₀*v*sqrt v ≤ gainRate (residue (R := R) (S := S)))
    (htail : Rare m z t v S k D V) :
    Setup n c t c₀ v m z V := by
  obtain ⟨N,hN,hN',hj,hf,hi⟩ := compatible_grid hn R S
    ((test_finite m z D (block m t V)).union
      (test_finite m z (2*sampleOrder (t^100) k) (wide m t V)))
  let _ : NeZero N := ⟨(hn.trans_le hN).ne'⟩
  let _ : Fintype (GridGroup N) := Fintype.ofFinite _
  let f := tableSignal (n:=N) (block m t V) m z listOne ones (swing m t v V)
  refine ⟨N,inferInstance,Index R S,inferInstance,ideal,inferInstance,inferInstance,hj,
    S,f,k,hN',hN,?_,fun _ _ h => coprime h,g.level.conditions.room,g.level.conditions.size,
    g.level.mass,?_,hg,fun ξ hξ => swing_at a.sample (a.thresh hv) hξ,?_⟩
  · intro p
    exact ⟨nontop p,((data p).2.2.trans (exp_le_exp.mpr g.last)).trans_lt a.base.width⟩
  · exact (div_le_self (exp_pos _).le (by norm_num : (1:ℝ) ≤ 64)).trans g.level.ele
  intro y hy
  refine Level.certificate residue (slideMap ideal hj) g.level g.index g.upper g.lower
    (fun p => (charge_range p).1) (fun p => (charge_range p).2) tiny
    (a.sector g hr ht hv hp hj (hi.mono Set.subset_union_right)) ideal
    (fun _ _ h => coprime h) norm_lower (slide_zero hj) a.base.geo ?_
    (htail N (hi.mono Set.subset_union_left)) hy
  exact signal_step (a.thresh hv) (exp_pos _).le
    (fun d hd => a.derivative g hv d)


end Supply

namespace Supply
variable (a : Supply m z t c V) (h : LowBand t v C m)
include a h

set_option maxRecDepth 4096 in
lemma moment :
    1536 * lowOrder t v * ((t^100)^2 + 3 * (block m t V).card / 2) ≤
      (swing m t v V / 4)^2 := by
  rw [swing,div_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),block_size]
  have he := mul_le_mul_of_nonneg_right (h.moment a.base) (Nat.cast_nonneg (α:=ℝ) V.card)
  rw [div_pow] at he
  linarith only [he,mul_le_mul_of_nonneg_left a.one
    (show 0 ≤ (lowOrder t v:ℝ) * (t^100)^2 by positivity)]

variable (hr : |logBeta / logAlpha - (r:ℝ)| < 1 / (r.den : ℝ)^2) (ht : Aligned r t)
include hr ht

set_option maxRecDepth 4096 in
lemma rare : Rare m z t v (lowEnd t v) (lowK v) (lowOrder t v) V := by
  intro N hN hi
  exact (signal_tail hr a.thin ht a.base.index a.base.unit (a.narrow_wide.mono (block_sub _ _ _))
    le_rfl (fun _ hj => a.box _ (block_sub _ _ _ hj))
    (hi.mono Set.subset_union_left) h.order_pos h.order_room (hi.mono Set.subset_union_right)
    le_rfl (fun _ _ _ _ => by simp [ones]) (a.thresh h.first) (square _ _ _) (a.moment h)).trans
      (h.rare_enough a.card)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem setup (hn : 0 < n) : Setup n c t (exp (-C)/64) v m z V := by
  let _ : ∀ p : Index (lowStart t v) (lowEnd t v), Fintype (residue p) := finiteType
  let _ : ∀ p : Index (lowStart t v) (lowEnd t v), Nontrivial (residue p) := nontrivial
  exact a.slide h.region hn hr ht h.first (h.paid a.base) h.gain (a.rare h hr ht)

end Supply
end
end Sixteen.Three

end

section
-- ThirdLift
/- The lift to a larger grid follows RealTable in the community conductor 20
   proof (d6fe13e96, Apache-2.0), with one rank-three event. -/
open Seven
open scoped Classical BigOperators
open Finset Real Filter CMGold NumberField
namespace Sixteen.Three
noncomputable section
open Sixteen.ConeSelection Sixteen.Aux

variable {N m n k d B : ℕ} {t δ ε c v C : ℝ} {z z' : O} {V : Finset ℤ}

lemma block_nonempty (m : ℕ) (t : ℝ) (hV : V.Nonempty) : (block m t V).Nonempty := by
  have h : (baseBox m t).Nonempty := card_pos.mp (by rw [baseBox, unitSquare_card]; positivity)
  exact h.product hV

theorem slide_hits [Fintype (Γ n)] [Fintype (Γ N)] (hl : principalGrid N ≤ principalGrid n)
    (hd : d < N) (hd' : 0 < d) {a : ℝ} (ha : 0 < a) (he : 32 * (B:ℝ) / d ≤ a^2 / 2)
    (m : ℕ) (t : ℝ) (hV : V.Nonempty) (z : O)
    (hz : ∀ i ∈ block m t V, ht (unitFrequency m z i) ≤ B) (f : Γ n → ℂ) :
    ((slideBox N d).card : ℝ) / 2 * fiberWeight f (hits n m z t V (4*a)) ≤
      ∑ x, fiberWeight (slide (gridDown hl) (slideBox N d) f x) (hits N m z t V (2*a)) := by
  refine slide_weight_lower _ _ _ _ _ _ fun χ hχ => ?_
  have hs := block_nonempty m t hV
  refine windowKernel_lower _ (block m t V) (unitQ (gridMap N) m z) _ _
    (sq_pos_of_pos ha) hs ?_ (fun i hi => slideBox_error hd hd' (hz i hi) he)
  intro ξ hξ
  refine window_loss _ _ (ones ()) (χ.compAddMonoidHom (gridDown hl)) ξ ha hs
    (square _ _ _ _ (mem_singleton_self ())) ?_ ?_
  · simpa only [unitQ,AddChar.compAddMonoidHom_apply,gridDown_mk,ones,one_mul] using (mem_filter.mp hχ).2
  · exact lt_of_not_ge fun hh => hξ (mem_filter.mpr ⟨mem_univ _, by simpa only [ones,one_mul] using hh⟩)

variable (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)]
    {N : ℕ} [Fintype (Γ N)] {P : Type*} [Fintype P] (J : P → Ideal O)
    [∀ p, Fintype (O ⧸ J p)] [∀ p, Nontrivial (O ⧸ J p)]
    (hj : ∀ p, principalGrid N ≤ J p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
theorem slide_grid (ht : SlideReady m z δ t) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hc : 0 ≤ c) (hl : principalGrid N ≤ principalGrid g.n)
    (hN : g.n ≤ N) (hJ : ∀ p, J p ≠ ⊤ ∧ ((J p).absNorm : ℝ) < (c * (8*scaleT t))^8)
    (hcop : Pairwise (Function.onFun IsCoprime J))
    {R₁ : ℝ} (hR : R₁ ≤ 0.01 * slideBudget t)
    (hb : sieveB (fun p => O ⧸ J p) ≤ 0.005 * slideBudget t)
    (hb₀ : 0 < sieveB (fun p => O ⧸ J p))
    (hr : gainRate (fun p => O ⧸ J p) ≤ t^100)

    (h : Supply m z' t c V) (hv : 1 ≤ v) (j₀ : Fin 4)
    (f : AddChar (Γ N) ℂ → ℝ)
    (hf : ∀ ξ ∈ hits N m z' t V (2*step t v V), 2 ≤ f ξ)
    (k : ℕ) (hcert : ∀ y ≤ (0:ℝ), ∃ U,
      RowCertificate (fun p => O ⧸ J p) (slideMap J hj)
        (chargeSet (fun p => O ⧸ J p) (slideBudget t + R₁))
        (fun ξ => rampDiag f (gainRate (fun p => O ⧸ J p)) ξ - y)
        (penaltyRate (fun p => O ⧸ J p) k) (rampMask (fun p => O ⧸ J p) (slideMap J hj) k f)
        (exp (-0.1 * slideBudget t)^2) U) :
    gainRate (fun p => O ⧸ J p) *
      fiberWeight (q.slideSource g.n j₀)
        (hits g.n m z' t V (4*step t v V)) ≤
      4 * totalMass (q.F g.n) := by
  let A := slideBudget t
  let F := fun p => O ⧸ J p
  have hA : 1000000 ≤ A := ht.budget
  have hA₀ : 0 ≤ A := by linarith
  have h₀ : gridSide δ (scaleT t) + 2*slideScale A < g.n := by
    refine Nat.cast_lt (α:=ℝ) |>.mp ?_
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact lt_of_le_of_lt (by gcongr; exact ht.room) g.lo
  have hN' : slideScale A < N := by omega
  have hd := (slide_control_floor hA).1
  have hr₀ := (gainRate_pos F).le
  have hM := q.slide_room (n:=g.n) hA hr₀ (hr.trans ht.large) (ht.price q)
    ht.centers ht.scale he he'
  have hq : ∀ I ∈ chargeSet F (A+R₁), ∀ I' ∈ chargeSet F (A+R₁),
      (∏ p ∈ I ∪ I', Fintype.card (F p)) < ⌊exp A⌋₊^8 := by
    intro I hi I' hi'
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_pow]
    exact (union_volume F hA₀ hR hi hi').trans_lt (slide_crt_size hA).1
  have hL : ((realLabels F (chargeSet F (A+R₁))).card:ℝ) * exp (-4*A) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (labels_bound F hA₀ hR hb) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_one_iff]
    linarith
  have hw := h.window hv
  exact q.slide_final hl J hj h₀ hN' hc hJ hcop hd (slide_control_floor hA).2.1
    (slide_control hA ht.geo) hq (exp_pos _).le (slide_crt_size hA).2 hL hr₀
    (exp_pos _) (exp_le_one_iff.mpr (by unfold A; linarith [ht.budget])) hM _ _ _
    (ramp_lower f hr₀) (penaltyRate_pos F hb₀ k).le (ramp_fixed F (slideMap J hj) k f)
    (fun y hy => hcert y hy.2) j₀ _ _ (ramp_upper f hr₀ hf)
    (slide_hits hl hN' hd ((exp_pos _).trans_le hw) (slide_window_cost hA hw)
      m t h.sample _ h.height _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem weight_bound (ht : SlideReady m z δ t) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hc : 0 ≤ c) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h : Supply m z' t c V) (hv : 1 ≤ v) (j₀ : Fin 4)
    (a : Setup g.n c t c₀ v m z' V) :
    fiberWeight (q.slideSource g.n j₀) (hits g.n m z' t V (4*step t v V)) ≤
      4/c₀ * totalMass (q.F g.n) / (v * sqrt v) := by
  obtain ⟨N, hN₀, P, hP, J, hF, hf₀, hj, R₁, f, k, hl, hN, hJ, hcop,
    hR, hb, hb₀, hr, hgain, hf, hcert⟩ := a
  exact slide_divide hv hc₀ hgain (fiber_weight_nonneg _ _)
    (slide_grid q g J hj ht he he' hc hl hN hJ hcop hR hb hb₀ hr h hv j₀ f hf k hcert)

end
end Sixteen.Three

end

section
-- Climb
open scoped Classical BigOperators
open Real Filter Finset NumberField CMGold
namespace Sixteen.Three
noncomputable section
open Sixteen.Aux Sixteen.ConeSelection


set_option maxRecDepth 4096 in
def levelsV (b : ℕ) (t : ℝ) : Finset ℤ :=
  (range (⌊(log t)^24⌋₊ + 1)).image (fun j => ((b*j:ℕ) : ℤ))

set_option maxRecDepth 4096 in
def vertical (j : ℤ) := realUnit₃ ^ j

variable {b m : ℕ} {t c : ℝ} {V : Finset ℤ} {z : O}

set_option maxRecDepth 4096 in
lemma levels_card (hb : 0 < b) (t : ℝ) :
    (levelsV b t).card = ⌊(log t)^24⌋₊ + 1 := by
  have hi : Function.Injective (fun j : ℕ => ((b*j:ℕ) : ℤ)) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_left hb (Int.ofNat_inj.mp h)
  rw [levelsV,card_image_of_injective _ hi,card_range]

set_option maxRecDepth 4096 in
lemma levels_count (hb : 0 < b) (t : ℝ) :
    (log t)^24 ≤ ((levelsV b t).card : ℝ) := by
  rw [levels_card hb,Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

set_option maxRecDepth 4096 in
lemma short_levels (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, ((levelsV b t).card : ℝ) ≤ sqrt t := by
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    ((tendsto_exp_div_pow_atTop 48).comp tendsto_log_atTop).eventually
    (eventually_ge_atTop 4)] with t ht hl h
  change 4 ≤ exp (log t)/(log t)^48 at h
  rw [exp_log ht, le_div_iff₀ (by have := zero_lt_one.trans_le hl; positivity)] at h
  have h₁ := one_le_pow₀ hl (n:=24)
  apply Real.le_sqrt_of_sq_le
  rw [levels_card hb,Nat.cast_add,Nat.cast_one]
  have ha : 0 ≤ (log t)^24 := by linarith
  apply le_trans _ h
  apply (pow_le_pow_left₀ (by positivity)
    (show (⌊(log t)^24⌋₊:ℝ) + 1 ≤ 2 * (log t)^24 by linarith [Nat.floor_le ha]) 2).trans
  exact le_of_eq (by ring)

set_option maxRecDepth 4096 in
lemma large_scale :
    ∀ᶠ t : ℝ in atTop, (t^100)^2 ≤ exp (slideBudget t/10000) := by
  have ht := slideBudget_top.atTop_div_const (by norm_num : (0:ℝ) < 10000)
  filter_upwards [eventually_gt_atTop 0, ((tendsto_exp_div_pow_atTop 2).comp ht).eventually
    (eventually_ge_atTop (10000000^2))] with t h h'
  change 10000000^2 ≤ exp (slideBudget t/10000)/(slideBudget t/10000)^2 at h'
  rw [le_div_iff₀ (by unfold slideBudget; positivity)] at h'
  apply le_trans _ h'
  unfold slideBudget
  exact le_of_eq (by ring)

set_option maxRecDepth 4096 in
structure SmallV (t : ℝ) (V : Finset ℤ) : Prop where
  sample : V.Nonempty
  narrow : (V.card : ℝ) ≤ sqrt t
  small : (V.card : ℝ) * 16 ≤ t^100
  large : 1000000 ≤ slideBudget t
  logT : log (scaleT t : ℝ) ≤ t^100
  up : ∀ j ∈ V, ∀ σ : K →+* ℂ, ‖σ (vertical j : O)‖ ≤ exp (t^100/100000000)
  turn : ∀ j ∈ V, |(j:ℝ)*logGamma| ≤ t^100/100000000

set_option maxRecDepth 4096 in
theorem smallV_eventually (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, SmallV t (levelsV b t) := by
  let H := house (realUnit₃ : K) + |logGamma|
  have hh : 0 ≤ H := add_nonneg (house_nonneg _) (abs_nonneg _)
  filter_upwards [short_levels hb,slideBudget_top.eventually (eventually_ge_atTop 1000000),
    scaleT_log, eventually_ge_atTop (16:ℝ),
    eventually_ge_atTop (100000000*b*H)] with t h hz hc ht hb'
  have ht' : 1 ≤ t := by linarith
  have hsq := pow_le_pow_right₀ ht' (show 2 ≤ 100 by decide)
  have hs : sqrt t ≤ t := sqrt_le_iff.mpr ⟨zero_le_one.trans ht',le_self_pow₀ ht' (by decide)⟩
  have hne := card_pos.mp (show 0 < (levelsV b t).card by rw [levels_card hb]; omega)
  have hlim (p : ℕ) (hp : p ∈ range (⌊(log t)^24⌋₊ + 1)) :
      ((b*p:ℕ):ℝ) * H ≤ t^100 / 100000000 := by
    have hp' : (p:ℝ) ≤ t := by
      apply le_trans _ (h.trans hs)
      rw [levels_card hb]
      exact Nat.cast_le.mpr (mem_range.mp hp).le
    rw [Nat.cast_mul]
    have hp₁ := mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α:=ℝ) b)
    linarith only [mul_le_mul_of_nonneg_right hp₁ hh,
      mul_le_mul_of_nonneg_right hb' (zero_le_one.trans ht'),hsq]
  refine ⟨hne,h,?_,hz,hc.2.2,?_,?_⟩
  · exact (mul_le_mul (h.trans hs) ht (by norm_num) (zero_le_one.trans ht')).trans
      (by rwa [← sq])
  · intro j hj σ
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    have hσ : ‖σ (realUnit₃ : O)‖ ≤ exp H :=
      (norm_embedding_le_house _ σ).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp H)))
    rw [vertical,zpow_natCast,Units.val_pow_eq_pow_val,RingOfIntegers.coe_eq_algebraMap,
      map_pow,map_pow,norm_pow]
    apply (pow_le_pow_left₀ (norm_nonneg _) hσ _).trans
    rw [← exp_nat_mul,exp_le_exp]
    exact hlim p hp
  · intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    rw [abs_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (house_nonneg (realUnit₃ : K))) (Nat.cast_nonneg _)).trans (hlim p hp)

namespace SmallV
variable (a : SmallV t V)
include a

set_option maxRecDepth 4096 in
lemma box (hm : 0 < m) (i : I) (hi : i ∈ wide m t V) : Box m i (1*t^100) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi
  have h := unitSquare₂_height_small hm h₁
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := cubicHeight_box h
  obtain ⟨hz,hz'⟩ := abs_le.mp (a.turn i.2 h₂)
  have hp : (0 : ℝ) ≤ t^100 := by positivity
  unfold Box
  rw [one_mul,uLog₁_eq,uLog₂_eq]
  exact ⟨h.trans (exp_le_exp.mpr (by linarith only [a.logT,hp])), ⟨by linarith [a.logT],
    by linarith [a.logT]⟩, ⟨by linarith [a.logT],by linarith [a.logT]⟩⟩

set_option maxRecDepth 4096 in
lemma unit_small (hm : 0 < m) (i : I) (hi : i ∈ block m t V) (σ : K →+* ℂ) :
    ‖σ (unitScale m i : O)‖ ≤ exp (slideBudget t/10000) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi
  rw [unitScale,Units.val_mul,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,norm_mul]
  apply (mul_le_mul (unitSquare₂_conjugates_small hm (unitSquare_sub _ _ h₁) σ)
    (a.up _ h₂ σ) (norm_nonneg _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  unfold slideBudget
  linarith only [a.logT,show (0:ℝ) ≤ t^100 by positivity]

set_option maxRecDepth 4096 in
lemma house_le (hm : 0 < m) (hz : house (z:K) ≤ exp (slideBudget t/10000))
    (σ : K →+* ℂ) (i : I) (hi : i ∈ block m t V) :
    ‖σ (unitFrequency m z i)‖ ≤ exp (t^100) := by
  rw [unitFrequency,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,norm_mul]
  apply (mul_le_mul ((norm_embedding_le_house _ σ).trans hz) (a.unit_small hm i hi σ)
    (norm_nonneg _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  unfold slideBudget
  linarith only [show (0:ℝ) ≤ t^100 by positivity]

set_option maxRecDepth 4096 in
lemma height (hm : 0 < m) (hz : geoConst K * ‖emb z‖ ≤ exp (slideBudget t/10000))
    (i : I) (hi : i ∈ block m t V) :
    ht (unitFrequency m z i) ≤ ⌊exp (0.0003 * slideBudget t)⌋₊ := by
  let A := slideBudget t
  have hb : ‖emb (unitScale m i : O)‖ ≤ exp (A/10000) :=
    (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr (fun w => a.unit_small hm i hi w.embedding)
  refine (ht_le_norm_emb _).trans ?_
  rw [unitFrequency,emb_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) (geoConst_pos K).le).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hz (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact slide_floor (by unfold A; linarith only [a.large]) (by unfold A; linarith only [a.large])

end SmallV

set_option maxRecDepth 4096 in
theorem supply_eventually (hb : 0 < b) (hm : 0 < m) (hz : z ≠ 0) (hc : 0 < c) :
    ∀ᶠ t in atTop, Supply m z t c (levelsV b t) := by
  filter_upwards [smallV_eventually hb, ready_eventually hm hz hc (le_refl 1),
    slideRate_top.eventually (eventually_ge_atTop (house (z:K))),
    slideRate_top.eventually (eventually_ge_atTop (geoConst K * ‖emb z‖)),
    large_scale,thin_eventually 1 1] with t a g h h' hs ht
  exact ⟨g,a.sample,a.narrow,a.small,a.box hm,a.house_le hm h,a.height hm h',hs,ht⟩

end
end Sixteen.Three

end
