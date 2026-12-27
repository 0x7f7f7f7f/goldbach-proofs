import Conjectures.TriangleLogSaving.Ig04.Z02Pulse
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z11Fourier

/- Adapted from Conjectures.TriangleLogSaving.Is2.Z03Zone. -/

section PartZone
noncomputable section
namespace Weave
open Shape Quarter Finset
open scoped Classical

variable {K j p : ℕ}
def zone (K j : ℕ) := Icc ⌈Real.exp (ledge K j)⌉₊ ⌊Real.exp (ceilL K j)⌋₊
def yard (K j : ℕ) := (zone K j).filter (mark j)
lemma in_zone : p ∈ zone K j ↔ Real.exp (ledge K j) ≤ (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (ceilL K j) := by
  rw [zone,mem_Icc,Nat.ceil_le,Nat.le_floor_iff (Real.exp_pos _).le]
lemma zone_pos (hp : p ∈ zone K j) : 0 < p := by
  exact_mod_cast (Real.exp_pos _).trans_le (in_zone.mp hp).1
lemma zone_log (hp : p ∈ zone K j) :
    ledge K j ≤ Real.log p ∧ Real.log p ≤ ceilL K j := by
  have h : (0:ℝ) < p := by exact_mod_cast zone_pos hp
  rw [Real.le_log_iff_exp_le h,Real.log_le_iff_le_exp h];exact in_zone.mp hp
lemma in_yard : p ∈ yard K j ↔ p ∈ zone K j ∧ mark j p := mem_filter
lemma zone_of_log (hp : 0 < p) (h : Real.log p ∈ Set.Icc (ledge K j) (ceilL K j)) :
    p ∈ zone K j := by
  have hv : (0:ℝ) < p := by exact_mod_cast hp
  rw [in_zone,←Real.le_log_iff_exp_le hv,←Real.log_le_iff_le_exp hv];exact h
lemma grade_bound (K j : ℕ) :
    ((zone K j).card:ℝ) ≤ Real.exp (ceilL K j) := by
  have h : zone K j ⊆ Icc 1 ⌊Real.exp (ceilL K j)⌋₊ :=
    fun _ hp => mem_Icc.mpr ⟨zone_pos hp,(mem_Icc.mp hp).2⟩
  exact (Nat.cast_le.mpr (card_le_card h)).trans (by rw [Nat.card_Icc,Nat.add_sub_cancel];exact Nat.floor_le (Real.exp_pos _).le)
lemma yard_bound (K j : ℕ) :
    ((yard K j).card:ℝ) ≤ Real.exp (ceilL K j) :=
  (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (grade_bound ..)

def preZone (K j : ℕ) :=
  (Icc 0 ⌊Real.exp (ceilL K j)⌋₊).filter fun p => mount (tag j) p ∈ zone K j

lemma in_preZone : p ∈ preZone K j ↔ mount (tag j) p ∈ zone K j := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_Icc.mpr ⟨Nat.zero_le _,(mount_le j p).trans (mem_Icc.mp h).2⟩

lemma exp_two : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]

lemma child_bound (hp : p ∈ zone K j) : Real.exp (ledge K j - 1) ≤ (child j p:ℝ) := by
  rw [Real.exp_sub,div_le_iff₀ (Real.exp_pos _)]
  exact (in_zone.mp hp).1.trans
    ((show (p:ℝ) ≤ child j p * (2:ℝ) by
      rw [mul_comm]
      exact_mod_cast child_large j p).trans (mul_le_mul_of_nonneg_left exp_two (by positivity)))

lemma pre_bound (hp : p ∈ preZone K j) : Real.exp (ledge K j-1) ≤ (p:ℝ) :=
  by simpa only [child_mounted] using child_bound (in_preZone.mp hp)

lemma pre_pos (hp : p ∈ preZone K j) : 0 < p := by
  exact_mod_cast (Real.exp_pos _).trans_le (pre_bound hp)

lemma pre_up (hp : p ∈ preZone K j) : (p:ℝ) ≤ Real.exp (ceilL K j) :=
  (Nat.cast_le.mpr (mount_le j p)).trans (in_zone.mp (in_preZone.mp hp)).2

lemma pre_odd (h : Strong K) (hj : 1 ≤ j) (hp : p ∈ preZone K j) : p ≠ 2 := by
  rintro rfl
  have hb := (Real.add_one_le_exp _).trans (pre_bound hp)
  push_cast at hb
  linarith [h.long hj]

lemma sum_yard {A : Type} [AddCommMonoid A] (h : Strong K) (hj : 1 ≤ j) (f : ℕ → A) :
    ∑ n ∈ yard K j, f n =
      ∑ p ∈ (preZone K j).filter Nat.Prime, f (mount (tag j) p) := by
  symm
  refine sum_bij (fun p _ => mount (tag j) p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hz,ht⟩ := mem_filter.mp hp
    exact in_yard.mpr ⟨in_preZone.mp hz,p,ht,pre_odd h hj hz,rfl⟩
  · intro p _ q _ he
    simpa only [child_mounted] using congrArg (child j) he
  · intro n hn
    obtain ⟨hz,p,hp,_,rfl⟩ := in_yard.mp hn
    exact ⟨p,mem_filter.mpr ⟨in_preZone.mpr hz,hp⟩,rfl⟩

namespace Strong
variable (h : Strong K)
include h
lemma narrow (j : ℕ) : (j:ℝ) ≤ dust*ledge K j := by
  rw [ledge,mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) (by unfold dust;linarith [h.vast])
lemma ceil_small (j : ℕ) : ceilL K j ≤ (1+dust)*ledge K j := by
  rw [ceil_decomp];linarith [h.narrow j]
lemma small (hj : 1 ≤ j) {a : ℝ} (ha : a ≤ 200*ledge K j) :
    a ≤ Real.exp (chip/2 * ledge K j) := by
  have hu : 0 ≤ chip/2 * ledge K j := mul_nonneg (by linarith [chip_pos]) (h.large _)
  apply ha.trans
  apply le_trans _ (Real.pow_div_factorial_le_exp _ hu 2)
  norm_num [Nat.factorial,chip]
  nlinarith only [mul_le_mul_of_nonneg_right (h.long hj) (h.large j)]
lemma baseQ_max (hj : 1 ≤ j) (hp : p ∈ zone K j) :
    baseQ K j p ≤ Real.exp (limitQ*ledge K j) := by
  have hh := h.layer_smooth hj
  have h1 := h.small hj ((zone_log hp).2.trans ((h.ceil_small _).trans
    (mul_le_mul_of_nonneg_right (by norm_num [dust]) (h.large _))))
  have hg := h.toScale.qabsorbs hj h.pay
  have hn := Real.exp_pos (ledge K j-1)
  have hc := child_bound hp
  have h2 := (Real.log_le_log (hn.trans_le hc) (Nat.cast_le.mpr (child_le j p))).trans h1
  unfold baseQ pwgt
  apply (mul_le_mul ((div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) hn hc).trans
    (div_le_div_of_nonneg_right h2 hn.le))
    ((le_abs_self _).trans ((hh.density_bound _).trans
      (mul_le_mul_of_nonneg_left hg (amp_pos _ _).le))) (layer_nn _ hj _) (by positivity)).trans
  rw [amp,←Real.exp_sub,←Real.exp_add,←Real.exp_add,Real.exp_le_exp,limitQ]
  unfold dust chip;linarith [h.long hj]
lemma outside (hj : 1 ≤ j) (hp : 0 < p) (hn : p ∉ zone K j) : baseQ K j p = 0 := by
  have hf := h.layer_smooth hj
  rw [baseQ,hf.supp.density_out hf.int (mt (zone_of_log hp) hn),mul_zero]
end Strong
end Weave
end
end PartZone

section PartTable
noncomputable section
namespace Weave
open Shape Quarter Finset
open scoped Classical
variable {K M : ℕ}

abbrev Site (K M : ℕ) := (i : Fin M) × ↥(yard K (i.val+1))
def table (h : Strong K) (M : ℕ) : ArrayP K where
  key := Site K M
  p := fun i => i.2.val
  d := fun i => i.1.val+1
  prime := fun i => (in_yard.mp i.2.prop).2
  pos := fun i => Nat.succ_pos _
  unique := by
    rintro ⟨i,p⟩ ⟨j,q⟩ hp hd
    have he : i = j := Fin.ext (Nat.succ.inj hd)
    subst j
    rw [show p = q from Subtype.ext hp]
  q := fun i => baseQ K (i.1.val+1) i.2.val
  scale := h
  window := fun i => zone_log (in_yard.mp i.2.prop).1
  rate := fun i => ⟨baseQ_nn K (Nat.succ_pos _) _,h.baseQ_max (Nat.succ_pos _) (in_yard.mp i.2.prop).1⟩

namespace ArrayP
variable (a : ArrayP K)
def Exact (M : ℕ) :=
  (∀ i, a.d i ≤ M) ∧ ∀ j, 1 ≤ j → j ≤ M → ∀ p ∈ yard K j, ∃ i, a.d i = j ∧ a.p i = p
def Priced := ∀ i, a.q i = baseQ K (a.d i) (a.p i)
end ArrayP
lemma table_exact (h : Strong K) (M : ℕ) : (table h M).Exact M := by
  refine ⟨fun i => i.1.isLt,?_⟩
  rintro (_|j) hj hm p hp
  · omega
  exact ⟨⟨⟨j,hm⟩,⟨p,hp⟩⟩,rfl,rfl⟩
lemma table_priced (h : Strong K) (M : ℕ) : (table h M).Priced := fun _ => rfl
end Weave
end
end PartTable
