import Conjectures.TriangleLogSaving.Ig04.Z15Square

/- Adapted from Conjectures.TriangleLogSaving.Is2.Z15Lots.  Include
   quadratic Euler terms in the perturbation, up to the same cutoff. -/

section PartLots
noncomputable section
namespace Weave.ArrayP
open Shape Quarter Finset Complex
open scoped Classical
variable {K j : ℕ}
def allocation (a : ArrayP K) (ω : a.Toss) (j : ℕ) (b : Bool) : ℝ → ℝ :=
  pitch (ledge K j) (16*j) (2*purse K j) (polarity b) (a.adjust ω j)
def ask (a : ArrayP K) (ω : a.Toss) (j : ℕ) (i : Can K j) :=
  pwgt i.2.val * allocation a ω j i.1 (Real.log (place i))

namespace Calm
variable {a : ArrayP K} {ω : a.Toss}

lemma prob (h : a.Calm ω) (hj : 1 ≤ j) (i : Can K j) :
    0 ≤ ask a ω j i ∧ ask a ω j i ≤ Real.exp ((-0.75+fat/4)*(age K j:ℝ)) := by
  have hh := (h.adjust_smooth hj).pitch_bounds (polarity_abs i.1) (16*j) (Real.log (place i))
  refine ⟨mul_nonneg (pwgt_nn _) hh.1,?_⟩
  apply (mul_le_mul (barrel_cost a.scale.toScale hj i.2.prop)
    (hh.2.trans (a.scale.twin_purse hj)) hh.1 (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp]
  unfold fat;linarith [Nat.cast_nonneg (α:=ℝ) (age K j)]

def issue (h : a.Calm ω) (hj : 1 ≤ j) : Lot (age K j) where
  key := Can K j
  num := place
  q := ask a ω j
  inj := place_inj K j
  size := a.scale.toScale.age_huge hj
  localize := fun i => barrel_bounds a.scale.toScale hj i.2.prop
  allowed := fun i => mount_venue (barrel_prime i.2.prop) i.1
  prob := h.prob hj

lemma ask_zero (h : a.Calm ω) (hj : 1 ≤ j) {p : ℕ} {b : Bool}
    (hp : p ∈ primes (wall K j)) (hn : p ∉ barrel K j b) :
    allocation a ω j b (Shape.offset b + Real.log p) = 0 := by
  have hu : Real.log (mount b p) < (age K j:ℝ) :=
    lt_of_not_ge fun hh => hn (mem_filter.mpr ⟨hp,hh⟩)
  rw [mount_log (mem_filter.mp hp).2] at hu
  have hz : deck (ledge K j) (16*j) (Shape.offset b+Real.log p) = 0 := by
    by_contra he
    linarith [(deck_out he).1,(a.scale.toScale.range hj).2.1]
  rw [allocation,pitch,hz,zero_mul]

lemma issue_side (h : a.Calm ω) (hj : 1 ≤ j) (b : Bool) (t : ℝ) :
    (∑ p : ↥(barrel K j b),
      letter (mount b p.val) (direction (mount b p.val)*ask a ω j ⟨b,p⟩) t) =
    (polarity b:ℂ)*atPr (wall K j) (Shape.offset b) (allocation a ω j b) t := by
  let g := fun p : ℕ => ((pwgt p * allocation a ω j b (Shape.offset b + Real.log p):ℝ):ℂ) *
    atom (Shape.offset b + Real.log p) t
  have he : (∑ p ∈ barrel K j b, g p) = ∑ p ∈ primes (wall K j), g p :=
    sum_subset (filter_subset _ _) fun p hp hn => by simp [g,h.ask_zero hj hp hn]
  unfold atPr
  rw [←he,←sum_attach (barrel K j b),mul_sum]
  change _ = ∑ p : ↥(barrel K j b), (polarity b:ℂ) * g p.val
  refine sum_congr rfl fun p _ => ?_
  have hp := barrel_prime p.prop
  dsimp only [ask,place,letter,Shape.val,Pi.mul_apply,g]
  rw [mount_sign hp,mount_log hp,ofReal_mul,mul_assoc]

lemma issue_signal (h : a.Calm ω) (hj : 1 ≤ j) (t : ℝ) :
    (h.issue hj).signal t = atPr (wall K j) (Real.log 2) (allocation a ω j true) t -
      atPr (wall K j) 0 (allocation a ω j false) t := by
  rw [Lot.signal,wave_sum]
  change (∑ i : Can K j, letter (place i) (direction (place i)*ask a ω j i) t) = _
  rw [Fintype.sum_sigma]
  simp only [place,h.issue_side hj]
  simp [polarity,Shape.offset,sub_eq_add_neg,add_comm]

lemma issue_error (h : a.Calm ω) (hRH : RiemannHypothesis) (hj : 1 ≤ j) (t : ℝ) :
    ‖(h.issue hj).signal t - a.adjust ω j t‖ ≤
      2 * Real.exp (-(age K j:ℝ)/5) * growth t := by
  rw [h.issue_signal hj]
  have hu := pitch_pair (h.adjust_smooth hj) hRH (a.scale.toScale.range hj).1 (wall_eq K j).le (wall_eq K j).ge t
  exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (a.scale.twin_toll hj)
    (by norm_num)) (growth_pos _).le)


def residual (h : a.Calm ω) (hj : 1 ≤ j) :=
  (h.issue hj).signal + PowerSeries.coeff j (a.squareJet ω) -
    PowerSeries.coeff j (reflect (a.repair ω))

theorem residual_bound {M : ℕ} (h : a.Calm ω) (hRH : RiemannHypothesis)
    (he : a.Exact M) (hp : a.Priced) (hj : 1 ≤ j) (hm : j ≤ M) :
    Residue (age K j) (h.residual hj) := by
  refine ⟨a.scale.toScale.age_huge hj,?_,?_⟩
  · have hh := (h.issue hj).signal_encl.mono le_rfl le_rfl (h.issue hj).weight
    have hc : Encl (age K j) (top (age K j)) (packetMass (age K j))
        (PowerSeries.coeff j (reflect (a.repair ω))) := by
      rw [reflect_coeff]
      split
      · exact (h.repair_encl hj).neg
      · exact h.repair_encl hj
    exact ((hh.add (h.square_encl hj)).sub hc).mono le_rfl le_rfl (le_of_eq (by unfold Shape.packetMass; ring))
  intro t
  have hz : Real.exp (-(age K j:ℝ)/5) ≤ Real.exp (0.13*(age K j:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (age K j)])
  have hr : h.residual hj t =
      ((h.issue hj).signal t - a.adjust ω j t) +
      (PowerSeries.coeff j (a.squareJet ω) t - meanQ K j t) := by
    simp only [residual,adjust,Pi.add_apply,Pi.sub_apply]
    ring
  rw [hr]
  apply (norm_add_le ..).trans
  refine (add_le_add ((h.issue_error hRH hj t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) (growth_pos _).le))
    (h.square_diff hRH he hp hj hm t)).trans_eq ?_
  ring
end Calm
end Weave.ArrayP
end
end PartLots

section PartBank
noncomputable section
namespace Weave
open Shape Quarter Finset PowerSeries
open scoped Classical
variable {K j M : ℕ}
lemma Strong.rent_total (h : Strong K) (M : ℕ) :
    ∑ i : Fin M, rent (age K (i.val+1)) ≤ dust := by
  simp_rw [rent_pow]
  apply (geom_half (rent_pos _).le (rent_small h.toScale.huge) M).trans
  rw [rent,neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) dust_pos.le)
  unfold dust fat;linarith [h.vast,h.toScale.bounds.2]

namespace ArrayP
variable {a : ArrayP K} {ω : a.Toss}
namespace Panel
def tune (h : a.Panel ω) (M : ℕ) : PS :=
  ∑ i : Fin M, mon (age K (i.val+1)) (h.calm.issue (Nat.succ_pos i.val)).signal
def fume (h : a.Panel ω) (M : ℕ) : PS :=
  ∑ i : Fin M, mon (age K (i.val+1)) (h.calm.residual (Nat.succ_pos i.val))
def bank (h : a.Panel ω) (M : ℕ) : Batch where
  idx := Fin M
  grade := fun i => age K (i.val+1)
  lot := fun i => h.calm.issue (Nat.succ_pos i.val)
  charge := a.scale.rent_total M
lemma linear (h : a.Panel ω) (M : ℕ) : (h.bank M).linear = h.tune M := by
  rw [Batch.linear,Fintype.sum_sigma]
  change (∑ p : Fin M, ∑ i : (h.calm.issue (Nat.succ_pos p.val)).key,
      leadP (age K (p.val+1)) ((h.calm.issue (Nat.succ_pos p.val)).num i)
        ((h.calm.issue (Nat.succ_pos p.val)).q i)) = _
  refine sum_congr rfl fun i _ => ?_
  rw [Lot.signal,mon_sum];rfl

lemma fume_cost (h : a.Panel ω) {M : ℕ} (he : a.Exact M) (hp : a.Priced) : Budgeted dust (h.fume M) :=
  (Budgeted.sum univ _ _ fun i _ =>
    (h.calm.residual_bound h.env.rh he hp (Nat.succ_pos i.val) i.isLt).mon).mono (a.scale.rent_total M)
lemma tune_clear (h : a.Panel ω) (M : ℕ) : constantCoeff (h.tune M) = 0 := by
  rw [tune,map_sum];exact sum_eq_zero fun i _ => mon_const (a.age_pos (Nat.succ_pos i.val)).ne' _
lemma fume_eq (h : a.Panel ω) (M : ℕ) :
    h.fume M = h.tune M + a.liftP (crop M (a.squareJet ω)) -
      a.liftP (crop M (reflect (a.repair ω))) := by
  rw [fume,tune,crop,crop,map_sum,map_sum,←sum_add_distrib,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [Calm.residual,mon_sub,mon_add,a.lift_mon,a.lift_mon]

lemma fume_same (h : a.Panel ω) (M : ℕ) :
    Same M (h.tune M + a.liftP (a.squareJet ω)) (a.liftP (reflect (a.repair ω)) + h.fume M) := by
  have hq := a.lift_same (crop_same M _ (a.square_zero ω))
  have hz := (reflect_const _).trans (a.repair_zero ω)
  have hr := a.lift_same (crop_same M _ hz)
  apply ((Same.refl M (h.tune M)).add hq.symm).trans
  apply Same.trans _ (hr.add (Same.refl M (h.fume M)))
  rw [h.fume_eq]
  apply Same.of_eq;ring
end Panel
end ArrayP
end Weave
end
end PartBank

section PartModel
noncomputable section
namespace Weave
open Shape Quarter Finset PowerSeries
open scoped Classical
variable {K M : ℕ}
def reserveCost (K : ℕ) := Real.exp (0.26*blockL K)
lemma reserveCost_pos (K : ℕ) : 0 < reserveCost K := Real.exp_pos _
lemma Strong.shade_cost (h : Strong K) :
    1 + disc thetaA ^ tick K * (sizeW K*2) ≤ reserveCost K := by
  have ht := h.vast
  have hh : disc thetaA ^ tick K * sizeW K ≤ Real.exp (0.255*blockL K) := by
    apply (mul_le_mul_of_nonneg_left (show sizeW K ≤ Real.exp (alpha*blockL K)
      from min_le_left _ _) (pow_nonneg (disc_pos _).le _)).trans
    rw [disc,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp,thetaA,alpha,chip]
    linarith [h.toScale.bounds.2]
  have h3 : 3 ≤ Real.exp (0.005*blockL K) := by linarith [Real.add_one_le_exp (0.005*blockL K)]
  apply le_trans _ ((mul_le_mul_of_nonneg_right h3 (Real.exp_pos (0.255*blockL K)).le).trans_eq
    (show _ = reserveCost K by rw [reserveCost,←Real.exp_add];congr 1;ring))
  linarith [Real.add_one_le_exp (0.255*blockL K)]

namespace ArrayP
variable {a : ArrayP K} {ω : a.Toss}
lemma shade_limit (a : ArrayP K) : Limited thetaA (reserveCost K) (a.liftP (reflect (shade K))) := by
  have hu := (a.scale.toScale.range (by decide : 1 ≤ 1))
  simp only [age,one_mul,ledge,wall,Nat.cast_one] at hu
  have he : Encl (tick K) (top (tick K)) (sizeW K * 2) (seed K) :=
    (seed_encl K).mono (by linarith [hu.2.1]) (by linarith [hu.2.2]) le_rfl
  rw [shade,hollow,map_add,map_one,reflect_mon,ite_eq_left (by exact odd_one),neg_neg,
    map_add,map_one,a.lift_mono]
  exact ((Limited.one _).add (Limited.mon thetaA he)).mono a.scale.shade_cost

namespace Panel
def basisP (h : a.Panel ω) (M : ℕ) :=
  a.liftP (reflect (shade K)) * (a.major ω * ex (h.fume M))
def rawP (h : a.Panel ω) (M : ℕ) :=
  (a.liftP (reflect (a.canvas ω)) * a.liftP (reflect (paper K))) *
    ex (h.tune M + a.liftP (a.squareJet ω))
lemma basis_same (h : a.Panel ω) {M : ℕ} (hx : a.Exact M) (hp : a.Priced) :
    Same M (h.rawP M) (h.basisP M) := by
  have he := (h.fume_same M).ex (by
    rw [map_add,h.tune_clear,a.lift_const,a.square_zero,add_zero])
  have hz : constantCoeff (reflect (a.repair ω)) = 0 :=
    (reflect_const _).trans (a.repair_zero ω)
  have hc : constantCoeff (a.liftP (reflect (a.repair ω))) = 0 := (a.lift_const _).trans hz
  rw [ex_add hc (h.fume_cost hx hp).clear,←a.lift_ex hz,←reflect_ex (a.repair_zero ω)] at he
  apply ((Same.refl M (a.liftP (reflect (a.canvas ω)) * a.liftP (reflect (paper K)))).mul he).trans
  apply Same.of_eq
  rw [basisP,major,front,←a.repair_eq,paper_eq]
  simp only [map_mul]
  ring

lemma basis_count (h : a.Panel ω) (hs : callCost (tick K) ≤ 2) {M : ℕ}
    (he : a.Exact M) (hp : a.Priced) :
    Accurate (reserveCost K * firstCost) (h.basisP M) :=
  (h.main_count hs (h.fume_cost he hp).cloud).mul a.shade_limit
end Panel
end ArrayP
end Weave
end
end PartModel

section PartPeers
noncomputable section
namespace Weave
open Shape Quarter Finset BH04
open scoped Classical
variable {K M l : ℕ}
lemma Strong.round_size (h : Strong K) (j : ℕ) :
    0.99*ledge K j ≤ (age K j:ℝ) := by
  have he := h.toScale.ledge_hi j
  unfold top dust at he
  linarith [Nat.cast_nonneg (α:=ℝ) (age K j)]
lemma Strong.crowd (h : Strong K) (hl : 1 ≤ l) :
    (↑(2*l:ℕ):ℝ) ≤ Real.exp (0.01*ledge K l) := by
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply le_trans _ (Real.add_one_le_exp _)
  have hh := h.narrow l
  unfold dust at hh
  linarith [h.large l]

namespace ArrayP
variable (a : ArrayP K)
def peers (i : a.key) := univ.filter fun j => a.p i = a.p j ∧ i ≠ j
def keep (ω : a.Toss) := (voted ω).filter fun i => ∀ j ∈ a.peers i, ω j ≠ true
def rejected (ω : a.Toss) := voted ω \ a.keep ω
def label (i : a.key) := age K (a.d i)
def tollD (i : a.key) := Shape.radius (a.label i)
lemma mark (i : a.key) : Placed (a.label i) (a.p i) := by
  have hu := a.scale.ceil_le (a.d i)
  refine ⟨a.scale.toScale.age_huge (a.pos i),(a.scale.age_le _).trans (a.window i).1,
    (a.window i).2.trans ?_⟩
  change ceilL K (a.d i) ≤ _
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hu

lemma peer_degree {i j : a.key} (hj : j ∈ a.peers i) :
    a.d j ≤ 2*a.d i ∧ ledge K (a.d i) ≤ 1.01*ledge K (a.d j) := by
  have he := (mem_filter.mp hj).2.1
  have hi := a.window i
  have hj := a.window j
  rw [he] at hi
  change _ ∧ Real.log (a.p j) ≤ ceilL K (a.d i) at hi
  change _ ∧ Real.log (a.p j) ≤ ceilL K (a.d j) at hj
  have h1 := a.scale.ceil_small (a.d i)
  have h2 := a.scale.ceil_small (a.d j)
  unfold dust at h1 h2
  constructor
  · have hh : ledge K (a.d j) ≤ 2*ledge K (a.d i) := by linarith [a.scale.large (a.d i)]
    rw [ledge,ledge,←mul_assoc] at hh
    exact_mod_cast le_of_mul_le_mul_right hh a.scale.toScale.Lpos
  linarith [a.scale.large (a.d j)]
lemma peer_count (i : a.key) : (a.peers i).card ≤ 2*a.d i := by
  suffices (a.peers i).card ≤ (Icc 1 (2*a.d i)).card by simpa using this
  apply card_le_card_of_injOn a.d (fun j hj => mem_Icc.mpr ⟨a.pos j,(a.peer_degree hj).1⟩)
  intro j hj k hk he
  exact a.unique j k ((mem_filter.mp hj).2.1.symm.trans (mem_filter.mp hk).2.1) he

lemma peer_price (i : a.key) : ∑ j ∈ a.peers i, a.q j ≤ Real.exp (-0.45*ledge K (a.d i)) := by
  have hh (j) (hj : j ∈ a.peers i) : a.q j ≤ Real.exp (-0.46*ledge K (a.d i)) := by
    apply (a.rate j).2.trans
    rw [Real.exp_le_exp,limitQ,chip]
    linarith [(a.peer_degree hj).2,a.scale.large (a.d j)]
  apply (sum_le_sum hh).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (a.peer_count i)).trans
    (a.scale.crowd (a.pos i))) (Real.exp_pos _).le).trans_eq
  rw [←Real.exp_add];congr 1;ring

lemma keep_sub (ω : a.Toss) : a.keep ω ⊆ voted ω := filter_subset _ _
lemma inj_keep (ω : a.Toss) : Set.InjOn a.p (a.keep ω) := by
  intro i hi j hj he
  by_contra hn
  exact (mem_filter.mp hi).2 j (mem_filter.mpr ⟨mem_univ _,he,hn⟩)
    (mem_filter.mp (a.keep_sub ω hj)).2
lemma rejection (ω : a.Toss) {i : a.key} (hi : i ∈ a.rejected ω) :
    ω i = true ∧ ∃ j ∈ a.peers i, ω j = true := by
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hi
  have hh : ¬∀ j ∈ a.peers i, ω j ≠ true := fun h => hn (mem_filter.mpr ⟨hv,h⟩)
  push Not at hh
  exact ⟨(mem_filter.mp hv).2,hh⟩
end ArrayP
end Weave
end
end PartPeers
