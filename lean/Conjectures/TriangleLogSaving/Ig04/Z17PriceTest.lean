import Conjectures.TriangleLogSaving.Ig04.Z16Margins
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z42Rounded
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z43LocalAF

/- Adapted from Conjectures.TriangleLogSaving.Is2.Z17PriceTest.
   Count rows before rejecting the repeated generators. -/
section PartPriceTest
noncomputable section
namespace Weave
open Shape Quarter Finset BH04
open scoped Classical
variable {K p M : ℕ} {P : PS} {C : ℝ}

lemma scaled_test (a : Batch) (h : Accurate (C*scaleB) P) (hC : 0 < C) (M : ℕ)
    (hp : 1 ≤ p) (hc : 1 ≤ (p:ℝ)*chip) (b : Bool) (n : ℕ) :
    High a.q (2/safety * summand n) (fun ω =>
      ‖probePS M (a.randomP ω * P) (screen b (n+1))‖ ≤ C*finalCost p * ((n+1:ℕ):ℝ)^thetaB) := by
  have hh := a.probe_high h M (screen_reads b (Nat.succ_pos n)) (screenS_nonneg (Nat.succ_pos n))
    hp (mul_pos hC (stake_pos p (n+1)))
  rw [mul_assoc C scaleB,mul_assoc C,mul_div_mul_left _ _ hC.ne'] at hh
  refine (hh.weaken (stake_tail hp hc n)).map ?_
  intro ω hw
  exact hw.trans (by linarith only [mul_le_mul_of_nonneg_left (stake_upper p (Nat.succ_pos n)) hC.le])

lemma scaled_all (a : Batch) (h : Accurate (C*scaleB) P) (hC : 0 < C) (M : ℕ)
    (hp : 1 ≤ p) (hc : 1 ≤ (p:ℝ)*chip) :
    High a.q (1/10) (fun ω => Checked (C*finalCost p) M (a.randomP ω * P)) := by
  have hu (b : Bool) := high_all a.prob (summand_sum.hasSum.mul_left (2/safety))
    (scaled_test a h hC M hp hc b)
  refine ((hu true).both (hu false)).weaken ?_ |>.map ?_
  · change (2/safety*riskSum + 2/safety*riskSum) ≤ 1/10
    have hs := safety_pos
    field_simp
    unfold safety
    linarith [riskSum_pos]
  · intro ω hh b m hm
    rcases m with _|n
    · omega
    cases b
    · exact hh.2 n
    · exact hh.1 n

namespace ArrayP
variable {a : ArrayP K} {ω : a.Toss}
lemma Good.output_high (h : a.Good M ω) (hs : callCost (tick K) ≤ 2)
    (hp : 1 ≤ p) (hc : 1 ≤ (p:ℝ)*chip) :
    High (h.toPanel.bank M).q (1/10) (fun v =>
      Checked (reserveCost K * finalCost p) M (h.toPanel.output M v)) :=
  (scaled_all _ (h.final_count hs) (reserveCost_pos K) M hp hc).map fun v hh =>
    hh.congr (h.toPanel.output_same h.exactRows h.price v)
end ArrayP
end Weave
end
end PartPriceTest

section PartStore
noncomputable section
namespace Weave
open Shape Quarter Finset BH04
open scoped Classical
variable {K M : ℕ}

namespace ArrayP
variable (a : ArrayP K)
def store (ω : a.Toss) := (a.keep ω).image a.p

def ensemble (ω : a.Toss) (j : ℕ) :=
  ((a.row j).filter fun i => ω i = true).image a.p

lemma row_inj (j : ℕ) : Set.InjOn a.p (a.row j) :=
  fun i hi k hk he => a.unique _ _ he ((a.in_row.mp hi).trans (a.in_row.mp hk).symm)

lemma ensemble_eq (ω : a.Toss) (j : ℕ) :
    (∑ n ∈ a.ensemble ω j, atom (Real.log n)) = a.chorus ω j := by
  rw [ensemble,sum_image ((a.row_inj j).mono (filter_subset _ _)),sum_filter,chorus]
  refine sum_congr rfl fun i _ => ?_
  ext t : 1
  cases ho : ω i <;> simp [bit,ho,Shape.val]

lemma Good.ensemble_close {a : ArrayP K} {ω : a.Toss} {j : ℕ}
    (h : a.Good M ω) (hj : 1 ≤ j) (hm : j ≤ M) (t : ℝ) :
    ‖(∑ n ∈ a.ensemble ω j, atom (Real.log n) t) - layer K j t‖ ≤
      Real.exp (0.26 * ledge K j) * growth t := by
  have he := congrFun (a.ensemble_eq ω j) t
  rw [wave_sum] at he
  rw [he]
  apply (h.calm.chorus_bound h.env.rh h.exactRows h.price hj hm t).trans
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [a.scale.large j]))
    (growth_pos _).le

lemma Good.rejected_light {a : ArrayP K} {ω : a.Toss} (h : a.Good M ω) :
    (∑ i ∈ a.rejected ω, light (a.p i)) ≤ 1/100 := by
  refine le_trans ?_ h.low
  unfold losses
  refine sum_le_sum fun i _ => ?_
  rw [light,tollD,Shape.radius_eq,Real.exp_le_exp,thetaA,chip]
  linarith only [(a.mark i).left,Nat.cast_nonneg (α:=ℝ) (a.label i)]

lemma store_info (ω : a.Toss) {n : ℕ} (hn : n ∈ a.store ω) :
    eligible n ∧ (tick K:ℝ) ≤ Real.log n := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hn
  have hh := a.mark i
  obtain ⟨p,hp,_,he⟩ := a.prime i
  have hv : venue (a.p i) := by rw [he];exact mount_venue hp _
  exact ⟨Shape.venue_ok hh.start hv,
    le_trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (a.pos i))) hh.left⟩
lemma store_real (ω : a.Toss) : Realizes (a.keptEuler ω) (changes (a.store ω)) := by
  rw [changes,store,prod_image (a.inj_keep ω)]
  exact Realizes.prod _ _ _ fun i _ => (a.mark i).realize
lemma shadow_row (ω : a.Toss) (hc : a.Calm ω) (j : ℕ) :
    (∑ i ∈ a.row j, shadow (a.p i)*bit (ω i)) ≤ 50*skim K j*ceilingQ K j := by
  have hs (i) (hi : i ∈ a.row j) : shadow (a.p i) ≤ skim K j := by
    rw [←a.in_row.mp hi,Shape.shadow,skim,Real.exp_le_exp]
    linarith [(a.window i).1]
  apply (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hs i hi) (bit_nonneg (ω i))).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (hc.taken j) (skim_pos K j).le).trans
  linarith only [mul_pos (skim_pos K j) (ceilingQ_pos K j)]

variable {a} {ω : a.Toss}
lemma Good.store_cost (h : a.Good M ω) : (∑ n ∈ a.store ω, shadow n) ≤ dust := by
  rw [store,sum_image (a.inj_keep ω)]
  apply (sum_le_sum_of_subset_of_nonneg (a.keep_sub ω) (fun i _ _ => (shadow_pos (a.p i)).le)).trans
  rw [voted,sum_filter]
  apply le_trans _ (h.exactRows.small_sum (fun j _ => a.shadow_row ω h.calm j))
  exact sum_le_sum fun i _ => by cases hh : ω i <;> simp [hh,bit]
end ArrayP
end Weave
end
end PartStore

section PartExtra
noncomputable section
namespace Weave
open Shape Quarter Finset BH04
open scoped Classical
variable {K M p : ℕ} {a : ArrayP K} {ω : a.Toss}

def lightLoad (b : Batch) (v : b.key → Bool) := ∑ i, light (b.n i)*bit (v i)
lemma light_high (b : Batch) : High b.q (100*dust) (fun v => lightLoad b v ≤ 1/100) := by
  apply mostly_small b.prob (fun v => sum_nonneg fun i _ =>
    mul_nonneg (light_pos _).le (bit_nonneg _))
  rw [probE_sum _ _ (fun i v => light (b.n i)*bit (v i))]
  apply le_trans _ b.affordable
  exact sum_le_sum fun i _ => by rw [probE_const_mul,bit_expect,mul_comm]
lemma light_eq (b : Batch) {v : b.key → Bool} (hu : b.Unique v) :
    (∑ n ∈ b.extra v, light n) = lightLoad b v := by
  rw [Batch.extra,sum_image (b.inj_voted hu),voted,sum_filter,lightLoad]
  exact sum_congr rfl fun i _ => by cases h : v i <;> simp [bit,h]

namespace ArrayP
namespace Panel
def collect (h : a.Panel ω) (M : ℕ) (v : (h.bank M).key → Bool) :=
  a.store ω ∪ (h.bank M).extra v
structure Result (h : a.Panel ω) (p M : ℕ) (v : (h.bank M).key → Bool) : Prop where
  checked : Checked (reserveCost K * finalCost p) M (h.output M v)
  unique : (h.bank M).Unique v
  avoid : (h.bank M).Avoid (a.store ω) v
  cheap : lightLoad (h.bank M) v ≤ 1/100
variable {h : a.Panel ω} {v : (h.bank M).key → Bool}
lemma extra_info {n : ℕ} (hn : n ∈ (h.bank M).extra v) :
    eligible n ∧ (tick K:ℝ) ≤ Real.log n := by
  refine ⟨(h.bank M).extra_ok hn,?_⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hn
  apply le_trans _ ((h.bank M).placed i).left
  change (tick K:ℝ) ≤ ↑(age K (i.1.val+1))
  exact Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
lemma collect_info {n : ℕ} (hn : n ∈ h.collect M v) :
    eligible n ∧ (tick K:ℝ) ≤ Real.log n := by
  rcases mem_union.mp hn with hi|hi
  · exact a.store_info ω hi
  exact extra_info hi
lemma Result.candidates (hv : h.Result p M v) :
    ∑ n ∈ (h.bank M).extra v, light n ≤ 1/100 := by
  rw [light_eq _ hv.unique];exact hv.cheap
lemma Result.shadow_cost (hv : h.Result p M v) (hs : ∑ n ∈ a.store ω, shadow n ≤ dust) :
    ∑ n ∈ h.collect M v, shadow n ≤ 1/50 := by
  rw [collect,sum_union ((h.bank M).extra_disj hv.avoid)]
  exact (add_le_add hs ((sum_le_sum fun n _ => shadow_le n).trans hv.candidates)).trans
    (by norm_num [dust])
lemma Result.real (hv : h.Result p M v) : Realizes (h.output M v) (changes (h.collect M v)) := by
  rw [output,changes,collect,prod_union ((h.bank M).extra_disj hv.avoid)]
  exact Realizes.mul (a.store_real ω)
    (realize_selected v (h.bank M).placed ((h.bank M).inj_voted hv.unique))
end Panel

theorem Good.draw (h : a.Good M ω) (hs : callCost (tick K) ≤ 2) (hp : 1 ≤ p)
    (hc : 1 ≤ (p:ℝ)*chip) : ∃ v, h.toPanel.Result p M v := by
  have ha := ((h.toPanel.bank M).avoid_high (a.store ω)).weaken h.store_cost
  have hh := (((h.output_high hs hp hc).both (h.toPanel.bank M).unique_high).both ha).both
    (light_high (h.toPanel.bank M))
  obtain ⟨v,⟨⟨ht,hu⟩,hv⟩,hw⟩ := hh.exists (by norm_num [dust])
  exact ⟨v,ht,hu,hv,hw⟩
end ArrayP
end Weave
end
end PartExtra

