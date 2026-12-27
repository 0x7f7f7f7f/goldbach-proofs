import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Ring

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace SampleCompression.Potential

noncomputable section

open Finset

variable {I J H D Y A B : Type*}

structure Law (I : Type*) [Fintype I] where
  prob : I → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  total : ∑ i, prob i = 1

abbrev Kernel (H D : Type*) [Fintype D] := H → Law D

def mass [Fintype I] (p : I → ℝ) : ℝ := ∑ i, p i

def normLaw [Fintype I] (p : I → ℝ) (i : I) : ℝ := p i / mass p

def entropy [Fintype I] (p : I → ℝ) : ℝ := ∑ i, p i * (-Real.log (p i))

def kl [Fintype I] (p r : I → ℝ) : ℝ :=
  ∑ i, p i * (Real.log (p i) - Real.log (r i))

def cut [DecidableEq J] (p : I → ℝ) (f : I → J) (j : J) (i : I) : ℝ :=
  if f i = j then p i else 0

def push [Fintype I] [DecidableEq J] (p : I → ℝ) (f : I → J) (j : J) : ℝ :=
  mass (cut p f j)

lemma cut_nonneg [DecidableEq J] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (f : I → J) (j : J) : ∀ i, 0 ≤ cut p f j i := by
  intro i
  unfold cut
  split
  · exact hp i
  · exact le_rfl

lemma mass_nonneg [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    0 ≤ mass p := sum_nonneg fun i _ => hp i

lemma mass_pos [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    {i : I} (hi : 0 < p i) : 0 < mass p :=
  hi.trans_le (single_le_sum (f := p) (fun i _ => hp i) (mem_univ i))

lemma push_pos [Fintype I] [DecidableEq J] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (f : I → J) {i : I} (hi : 0 < p i) :
    0 < push p f (f i) :=
  mass_pos (cut_nonneg hp f _) (i := i) (by simpa [cut] using hi)

lemma push_sum [Fintype I] [Fintype J] [DecidableEq J]
    (p : I → ℝ) (f : I → J) (g : J → ℝ) :
    ∑ j, push p f j * g j = ∑ i, p i * g (f i) := by
  simp only [push, mass, cut, sum_mul]
  rw [sum_comm]
  simp

lemma mass_push [Fintype I] [Fintype J] [DecidableEq J]
    (p : I → ℝ) (f : I → J) : mass (push p f) = mass p := by
  simpa [mass] using push_sum p f (fun _ => 1)

lemma mass_mul_normLaw [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (i : I) : mass p * normLaw p i = p i := by
  by_cases h : p i = 0
  · simp [normLaw, h]
  · exact mul_div_cancel₀ (p i) (mass_pos hp (lt_of_le_of_ne (hp i) (Ne.symm h))).ne'

lemma weighted_sum [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (g : I → ℝ) :
    mass p * (∑ i, normLaw p i * g i) = ∑ i, p i * g i := by
  rw [mul_sum]
  simp only [← mul_assoc, mass_mul_normLaw hp]

lemma mass_mul_entropy [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    mass p * entropy (normLaw p) = ∑ i, p i * (-Real.log (normLaw p i)) :=
  weighted_sum hp _

lemma mass_mul_kl [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (r : I → ℝ) :
    mass p * kl (normLaw p) r =
      ∑ i, p i * (Real.log (normLaw p i) - Real.log (r i)) :=
  weighted_sum hp _

lemma mass_mul_observed [Fintype I] [Fintype J] [DecidableEq J]
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (f : I → J) :
    mass p * entropy (normLaw (push p f)) =
      ∑ i, p i * (-Real.log (push p f (f i) / mass p)) := by
  have h : ∀ j, 0 ≤ push p f j := fun j => mass_nonneg (cut_nonneg hp _ _)
  have h' := mass_mul_entropy h
  rw [push_sum, mass_push] at h'
  simpa only [normLaw, mass_push] using h'

def normalized [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hm : 0 < mass p) : Law I :=
  ⟨normLaw p, fun i => div_nonneg (hp i) hm.le,
    by
      simp only [normLaw, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hm.ne'⟩

def joint [Fintype D] (p : H → ℝ) (K : Kernel H D) (d : D) (h : H) : ℝ :=
  p h * (K h).prob d

def masks [Fintype H] [Fintype D] (p : H → ℝ) (K : Kernel H D) (d : D) : ℝ :=
  mass (joint p K d)

variable [Fintype H] [Fintype D]

omit [Fintype H] in
lemma joint_nonneg {p : H → ℝ} (hp : ∀ i, 0 ≤ p i) (K : Kernel H D) (d : D) :
    ∀ h, 0 ≤ joint p K d h :=
  fun h => mul_nonneg (hp h) ((K h).nonneg d)

omit [Fintype H] in
lemma sum_joint (p : H → ℝ) (K : Kernel H D) (h : H) : ∑ d, joint p K d h = p h := by
  simp only [joint, ← mul_sum, (K h).total, mul_one]

lemma mass_masks (p : H → ℝ) (K : Kernel H D) : mass (masks p K) = mass p := by
  simp only [masks, mass]
  rw [sum_comm]
  simp only [sum_joint]

lemma masks_nonneg {p : H → ℝ} (hp : ∀ h, 0 ≤ p h) (K : Kernel H D) :
    ∀ d, 0 ≤ masks p K d := fun d => mass_nonneg (joint_nonneg hp K d)

def gain [Fintype B] [DecidableEq B] (p r : H → ℝ) (f : H → B) : ℝ :=
  entropy (normLaw (push p f)) - kl (normLaw (push p f)) (normLaw (push r f))

def gainAt [DecidableEq B] (p r : H → ℝ) (f : H → B) (h : H) : ℝ :=
  -Real.log (push p f (f h) / mass p) -
    (Real.log (push p f (f h) / mass p) - Real.log (push r f (f h) / mass r))

lemma gain_expand [Fintype B] [DecidableEq B] {p : H → ℝ}
    (hp : ∀ i, 0 ≤ p i) (r : H → ℝ) (f : H → B) :
    mass p * gain p r f = ∑ h, p h * gainAt p r f h := by
  have h : ∀ j, 0 ≤ push p f j := fun j => mass_nonneg (cut_nonneg hp _ _)
  have h' := mass_mul_kl h (normLaw (push r f))
  rw [push_sum, mass_push] at h'
  rw [gain, mul_sub, mass_mul_observed hp, h', ← sum_sub_distrib]
  simp only [gainAt, normLaw, mass_push, mul_sub]

lemma gain_joint [Fintype B] [DecidableEq B] {p : H → ℝ}
    (hp : ∀ i, 0 ≤ p i) (r : H → ℝ) (f : H → B) (K : Kernel H D) :
    mass p * gain p r f = ∑ d, ∑ h, joint p K d h * gainAt p r f h := by
  rw [gain_expand hp, sum_comm (s := (univ : Finset D))]
  simp only [← sum_mul, sum_joint]

theorem valid_conditionals [Fintype Y] [DecidableEq Y]
    {p r : H → ℝ} (hp : ∀ h, 0 ≤ p h) (hr : ∀ h, 0 ≤ r h)
    (hs : ∀ h, 0 < p h → 0 < r h) (K : Kernel H D) (y : D → H → Y)
    (d : D) (hd : 0 < masks p K d) :
    (∑ h, normLaw (joint p K d) h) = 1 ∧
    (∑ z, normLaw (push (joint p K d) (y d)) z) = 1 ∧
    (∀ h, 0 < normLaw (joint p K d) h → 0 < normLaw r h) := by
  have hj := joint_nonneg hp K d
  have hc : ∀ z, 0 ≤ push (joint p K d) (y d) z :=
    fun z => mass_nonneg (cut_nonneg hj _ _)
  have hm : 0 < mass (push (joint p K d) (y d)) := by rw [mass_push]; exact hd
  refine ⟨(normalized _ hj hd).total, (normalized _ hc hm).total, ?_⟩
  intro h hw
  have hq : 0 < p h := (hp h).lt_of_ne (by
    intro he
    simp [normLaw, joint, ← he] at hw)
  exact div_pos (hs h hq) (mass_pos hr (hs h hq))

def cell [Fintype Y] [DecidableEq Y] (p r : H → ℝ) (μ : Law D)
    (K : Kernel H D) (y : D → H → Y) : ℝ :=
  (∑ d, normLaw (masks p K) d *
    (entropy (normLaw (push (joint p K d) (y d))) -
      kl (normLaw (joint p K d)) (normLaw r))) -
    2 * kl (normLaw (masks p K)) μ.prob

def scoreAt [DecidableEq Y] (p r : H → ℝ) (μ : Law D)
    (K : Kernel H D) (y : D → H → Y) (d : D) (h : H) : ℝ :=
  -Real.log (push (joint p K d) (y d) (y d h) / masks p K d) -
    (Real.log (joint p K d h / masks p K d) - Real.log (r h / mass r)) -
    2 * (Real.log (masks p K d / mass p) - Real.log (μ.prob d))

theorem cell_expand [Fintype Y] [DecidableEq Y] {p : H → ℝ}
    (hp : ∀ h, 0 ≤ p h) (r : H → ℝ) (μ : Law D) (K : Kernel H D)
    (y : D → H → Y) :
    mass p * cell p r μ K y = ∑ d, ∑ h, joint p K d h * scoreAt p r μ K y d h := by
  have h := masks_nonneg hp K
  rw [cell, mul_sub, mul_left_comm (mass p) 2, ← mass_masks p K,
      weighted_sum h, mass_mul_kl h, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  have hj := joint_nonneg hp K d
  rw [mul_sub, show masks p K d = mass (joint p K d) from rfl,
      mass_mul_observed hj, mass_mul_kl hj]
  simp only [scoreAt, normLaw, mass_masks]
  simp only [masks, mass, mul_sub, sum_sub_distrib,
    sum_mul, mul_sum, mul_left_comm (2 : ℝ)]

lemma push_pair [DecidableEq B] [DecidableEq Y] (p : H → ℝ)
    (f : H → B) (v : H → Y) (b : B) (y : Y) :
    push p (fun h => (f h, v h)) (b,y) = push (cut p f b) v y := by
  unfold push mass
  refine sum_congr rfl fun h _ => ?_
  by_cases hb : f h = b <;> simp [cut, hb]

omit [Fintype H] in
lemma cut_joint [DecidableEq B] (p : H → ℝ) (K : Kernel H D) (d : D) (f : H → B) (b : B) :
    cut (joint p K d) f b = joint (cut p f b) K d := by
  funext h
  by_cases hb : f h = b <;> simp [cut, joint, hb]

variable [DecidableEq B] [DecidableEq Y]

lemma split_atom {p r : H → ℝ} (hp : ∀ h, 0 ≤ p h) (hr : ∀ h, 0 ≤ r h)
    (hs : ∀ h, 0 < p h → 0 < r h) (μ : Law D) (K : Kernel H D)
    (f : H → B) (y : D → H → Y) (d : D) (h : H) (hw : 0 < joint p K d h) :
    scoreAt p r μ K (fun i x => (f x, y i x)) d h =
      gainAt p r f h + scoreAt (cut p f (f h)) (cut r f (f h)) μ K y d h := by
  have hp' : 0 < p h := (hp h).lt_of_ne (by
    intro he
    simp [joint, ← he] at hw)
  have hr' := hs h hp'
  have hq := mass_pos hp hp'
  have hq₀ := mass_pos hr hr'
  have hm : 0 < masks p K d := mass_pos (joint_nonneg hp K d) hw
  have hqb := push_pos hp f hp'
  have hq₀b := push_pos hr f hr'
  have hj := joint_nonneg (cut_nonneg hp f (f h)) K d
  have hw' : 0 < joint (cut p f (f h)) K d h := by
    simpa only [← cut_joint, cut, if_true] using hw
  have hmb : 0 < masks (cut p f (f h)) K d := mass_pos hj hw'
  have ht := push_pos hj (y d) hw'
  have hwcut : joint (cut p f (f h)) K d h = joint p K d h := by
    simp [joint, cut]
  have hrcut : cut r f (f h) h = r h := by simp [cut]
  rw [scoreAt, scoreAt, gainAt, push_pair, cut_joint, hwcut, hrcut]
  change 0 < mass (cut p f (f h)) at hqb
  change 0 < mass (cut r f (f h)) at hq₀b
  rw [show push p f (f h) = mass (cut p f (f h)) from rfl,
      show push r f (f h) = mass (cut r f (f h)) from rfl]
  simp only [Real.log_div ht.ne' hm.ne', Real.log_div hw.ne' hm.ne',
    Real.log_div hr'.ne' hq₀.ne', Real.log_div hm.ne' hq.ne',
    Real.log_div hqb.ne' hq.ne', Real.log_div hq₀b.ne' hq₀.ne',
    Real.log_div ht.ne' hmb.ne', Real.log_div hw.ne' hmb.ne',
    Real.log_div hr'.ne' hq₀b.ne', Real.log_div hmb.ne' hqb.ne']
  ring

lemma sum_cuts [Fintype B] (p : H → ℝ) (K : Kernel H D) (f : H → B)
    (g : B → D → H → ℝ) :
    (∑ b, ∑ d, ∑ h, joint (cut p f b) K d h * g b d h) =
      ∑ d, ∑ h, joint p K d h * g (f h) d h := by
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  simp [← cut_joint, cut]

theorem objective_split [Fintype B] [Fintype Y] {p r : H → ℝ}
    (hp : ∀ h, 0 ≤ p h) (hr : ∀ h, 0 ≤ r h) (hs : ∀ h, 0 < p h → 0 < r h)
    (μ : Law D) (K : Kernel H D) (f : H → B) (y : D → H → Y) :
    mass p * cell p r μ K (fun i h => (f h, y i h)) =
      mass p * gain p r f +
        ∑ b, mass (cut p f b) * cell (cut p f b) (cut r f b) μ K y := by
  rw [cell_expand hp, gain_joint hp r f K]
  simp_rw [cell_expand (cut_nonneg hp f _)]
  rw [sum_cuts p K f (fun b => scoreAt (cut p f b) (cut r f b) μ K y),
      ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  by_cases hw : joint p K d h = 0
  · simp [hw]
  · rw [split_atom hp hr hs μ K f y d h ((joint_nonneg hp K d h).lt_of_ne (Ne.symm hw)),
        mul_add]

def flat [Fintype Y] (p r : H → ℝ) (μ : Law D) (K : Kernel H D)
    (y : D → H → Y) : ℝ :=
  ∑ d, (entropy (push (joint p K d) (y d)) + entropy (joint p K d) +
    ∑ h, joint p K d h *
      (Real.log (r h / mass r) + 2 * (Real.log (mass p) + Real.log (μ.prob d))))

lemma flat_eq [Fintype Y] {p : H → ℝ} (hp : ∀ h, 0 ≤ p h)
    (r : H → ℝ) (μ : Law D) (K : Kernel H D) (y : D → H → Y) :
    mass p * cell p r μ K y = flat p r μ K y := by
  rw [cell_expand hp, flat]
  refine sum_congr rfl fun d _ => ?_
  rw [entropy, entropy, push_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  rcases (joint_nonneg hp K d h).eq_or_lt with hw | hw
  · simp only [← hw, zero_mul, add_zero]
  · have hj := joint_nonneg hp K d
    have hm : 0 < masks p K d := mass_pos hj hw
    have hq : 0 < mass p := by
      rw [← mass_masks p K]
      exact mass_pos (masks_nonneg hp K) hm
    have ht := push_pos hj (y d) hw
    rw [scoreAt, Real.log_div ht.ne' hm.ne', Real.log_div hw.ne' hm.ne',
      Real.log_div hm.ne' hq.ne']
    ring

instance lawTopology : TopologicalSpace (Law D) :=
  TopologicalSpace.induced Law.prob inferInstance

instance lawCompact : CompactSpace (Law D) := by
  rw [← isCompact_univ_iff, (Topology.IsInducing.induced (@Law.prob D _)).isCompact_iff,
    Set.image_univ]
  have hrange : Set.range (@Law.prob D _) =
      Set.Icc (0 : D → ℝ) 1 ∩ {p : D → ℝ | ∑ d, p d = 1} := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      refine ⟨⟨q.nonneg, fun d => ?_⟩,q.total⟩
      change q.prob d ≤ (1 : ℝ)
      exact (single_le_sum (f := q.prob) (fun d _ => q.nonneg d) (mem_univ d)).trans_eq q.total
    · rintro ⟨⟨hn,_⟩,ht⟩
      exact ⟨⟨p,hn,ht⟩,rfl⟩
  rw [hrange]
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun d _ => continuous_apply d) continuous_const)

omit [Fintype H] in
lemma continuous_joint (p : H → ℝ) (d : D) (h : H) :
    Continuous fun K : Kernel H D => joint p K d h := by
  have hc : Continuous (fun q : Law D => q.prob) := continuous_induced_dom
  exact continuous_const.mul ((continuous_apply d).comp (hc.comp (continuous_apply h)))

lemma continuous_entropy {X : Type*} [TopologicalSpace X] [Fintype I]
    {p : X → I → ℝ} (hp : ∀ i, Continuous (fun x => p x i)) :
    Continuous fun x => entropy (p x) := by
  apply continuous_finsetSum
  intro i _
  simp only [mul_neg]
  exact (Real.continuous_mul_log.comp (hp i)).neg

lemma continuous_flat [Fintype Y] (p r : H → ℝ) (μ : Law D) (y : D → H → Y) :
    Continuous fun K : Kernel H D => flat p r μ K y := by
  apply continuous_finsetSum
  intro d _
  refine Continuous.add (Continuous.add (continuous_entropy ?_)
    (continuous_entropy (continuous_joint p d))) ?_
  · intro v
    apply continuous_finsetSum
    intro h _
    by_cases hv : y d h = v
    · simpa only [cut, ite_eq_left hv] using continuous_joint p d h
    · simp only [cut, ite_eq_right hv]
      exact continuous_const
  · exact continuous_finsetSum _ fun h _ => (continuous_joint p d h).mul continuous_const

theorem continuous_cell [Fintype Y] {p : H → ℝ} (hp : ∀ h, 0 ≤ p h)
    (r : H → ℝ) (μ : Law D) (y : D → H → Y) :
    Continuous fun K : Kernel H D => cell p r μ K y := by
  by_cases he : mass p = 0
  · have hz : p = fun _ => 0 := by
      funext h
      exact le_antisymm
        ((single_le_sum (f := p) (fun i _ => hp i) (mem_univ h)).trans_eq he) (hp h)
    rw [hz]
    simp [cell, normLaw, masks, mass, joint, kl]
    exact continuous_const
  · have hc := (continuous_flat p r μ y).div_const (mass p)
    simp_rw [← flat_eq hp, mul_div_cancel_left₀ _ he] at hc
    exact hc

def cellPotential [Fintype Y] (p r : H → ℝ) (μ : Law D) (y : D → H → Y) : ℝ :=
  sSup (Set.range (fun K => cell p r μ K y))

theorem cell_attains [Fintype Y] {p : H → ℝ} (hp : ∀ h, 0 ≤ p h) (r : H → ℝ)
    (μ : Law D) (y : D → H → Y) :
    ∃ K : Kernel H D, cell p r μ K y = cellPotential p r μ y ∧
      ∀ L : Kernel H D, cell p r μ L y ≤ cell p r μ K y := by
  obtain ⟨K,_,hK⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set (Kernel H D)).Nonempty from ⟨fun _ => μ,Set.mem_univ _⟩)
    (continuous_cell hp r μ y).continuousOn
  have hmax (L : Kernel H D) := hK (Set.mem_univ L)
  have htop : IsGreatest (Set.range (fun L => cell p r μ L y)) (cell p r μ K y) := by
    refine ⟨⟨K,rfl⟩, ?_⟩
    rintro _ ⟨L,rfl⟩
    exact hmax L
  exact ⟨K,htop.csSup_eq.symm,hmax⟩

lemma cell_paste [Fintype Y] (p r : H → ℝ) (μ : Law D) (Ks : B → Kernel H D)
    (f : H → B) (y : D → H → Y) (b : B) :
    cell (cut p f b) r μ (fun h => Ks (f h) h) y =
    cell (cut p f b) r μ (Ks b) y := by
  have he : joint (cut p f b) (fun h => Ks (f h) h) = joint (cut p f b) (Ks b) := by
    funext d h
    by_cases hf : f h = b <;> simp [joint, cut, hf]
  have hm : masks (cut p f b) (fun h => Ks (f h) h) = masks (cut p f b) (Ks b) := by
    funext d
    rw [masks, masks, he]
  simp only [cell, hm, he]

variable [Fintype B] [Fintype Y]

theorem grouped_sup {p : H → ℝ} (hp : ∀ h, 0 ≤ p h)
    (r : H → ℝ) (μ : Law D) (f : H → B) (y : D → H → Y) :
    IsGreatest (Set.range (fun K =>
      ∑ b, mass (cut p f b) * cell (cut p f b) (cut r f b) μ K y))
      (∑ b, mass (cut p f b) * cellPotential (cut p f b) (cut r f b) μ y) := by
  choose Ks he hmax using
    fun b => cell_attains (cut_nonneg hp f b) (cut r f b) μ y
  constructor
  · refine ⟨fun h => Ks (f h) h, sum_congr rfl fun b _ => ?_⟩
    rw [cell_paste, he b]
  · rintro _ ⟨L,rfl⟩
    exact sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left
      ((hmax b L).trans_eq (he b)) (mass_nonneg (cut_nonneg hp f b)))

theorem cellPotential_split {p r : H → ℝ} (hp : ∀ h, 0 ≤ p h) (hr : ∀ h, 0 ≤ r h)
    (hs : ∀ h, 0 < p h → 0 < r h) (μ : Law D) (f : H → B) (y : D → H → Y) :
    mass p * cellPotential p r μ (fun d h => (f h, y d h)) =
      mass p * gain p r f +
      ∑ b, mass (cut p f b) * cellPotential (cut p f b) (cut r f b) μ y := by
  obtain ⟨K,hK,hmax⟩ := cell_attains hp r μ (fun d h => (f h, y d h))
  have ha := grouped_sup hp r μ f y
  rw [← hK]
  apply le_antisymm
  · rw [objective_split hp hr hs]
    exact add_le_add le_rfl (ha.2 ⟨K,rfl⟩)
  · obtain ⟨L,hL⟩ := ha.1
    rw [← hL, ← objective_split hp hr hs]
    exact mul_le_mul_of_nonneg_left (hmax L) (mass_nonneg hp)

variable [Fintype A] [DecidableEq A]

def potential (q r : Law H) (μ : Law D) (a : H → A) (b : H → B) (y : D → H → Y) : ℝ :=
  sSup (Set.range (fun K : Kernel H D =>
    ∑ i, mass (cut q.prob a i) *
      cell (cut q.prob a i) (cut r.prob a i) μ K (fun d h => (b h, y d h))))

theorem potential_attained (q r : Law H) (μ : Law D) (a : H → A) (b : H → B)
    (y : D → H → Y) :
    ∃ K : Kernel H D, (∑ i, mass (cut q.prob a i) *
      cell (cut q.prob a i) (cut r.prob a i) μ K (fun d h => (b h, y d h))) =
      potential q r μ a b y := by
  have hm := grouped_sup q.nonneg r.prob μ a (fun d h => (b h, y d h))
  rw [potential, hm.csSup_eq]
  exact hm.1

theorem permanent_split (q r : Law H) (μ : {p : Law D // ∀ d, 0 < p.prob d})
    (hs : ∀ h, 0 < q.prob h → 0 < r.prob h)
    (a : H → A) (b : H → B) (y : D → H → Y) :
    potential q r μ a b y =
      (∑ i, mass (cut q.prob a i) * gain (cut q.prob a i) (cut r.prob a i) b) +
      (∑ i, ∑ j, mass (cut (cut q.prob a i) b j) *
        cellPotential (cut (cut q.prob a i) b j) (cut (cut r.prob a i) b j) μ y) := by
  rw [potential, (grouped_sup q.nonneg r.prob μ a (fun d h => (b h, y d h))).csSup_eq,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  apply cellPotential_split (cut_nonneg q.nonneg a i) (cut_nonneg r.nonneg a i)
  intro h
  by_cases ha : a h = i
  · simpa [cut, ha] using hs h
  · simp [cut, ha]

theorem kl_log_ratio (p r : Law H) (hs : ∀ h, 0 < p.prob h → 0 < r.prob h) :
    kl p.prob r.prob = ∑ h, p.prob h * Real.log (p.prob h / r.prob h) := by
  refine sum_congr rfl fun h _ => ?_
  rcases (p.nonneg h).eq_or_lt with hz | hp
  · simp [← hz]
  · rw [Real.log_div hp.ne' (hs h hp).ne']

theorem kl_chain (p r : Law H) (hs : ∀ h, 0 < p.prob h → 0 < r.prob h)
    (f : H → B) :
    kl p.prob r.prob = kl (push p.prob f) (push r.prob f) +
      ∑ b, push p.prob f b * kl (normLaw (cut p.prob f b)) (normLaw (cut r.prob f b)) := by
  have peel (b : B) := mass_mul_kl (cut_nonneg p.nonneg f b) (normLaw (cut r.prob f b))
  have expand (b : B) : push p.prob f b *
      kl (normLaw (cut p.prob f b)) (normLaw (cut r.prob f b)) =
        ∑ h, cut p.prob f b h *
          (Real.log (normLaw (cut p.prob f b) h) -
           Real.log (normLaw (cut r.prob f b) h)) := peel b
  simp_rw [expand]
  rw [kl, kl, push_sum, sum_comm (s := (univ : Finset B)), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_eq_single (f h)]
  · rcases (p.nonneg h).eq_or_lt with hz | hp
    · simp [cut, ← hz]
    · have hr := hs h hp
      have hpb := push_pos p.nonneg f hp
      have hrb := push_pos r.nonneg f hr
      rw [normLaw, normLaw, show mass (cut p.prob f (f h)) = push p.prob f (f h) from rfl,
        show mass (cut r.prob f (f h)) = push r.prob f (f h) from rfl,
        show cut p.prob f (f h) h = p.prob h by simp [cut],
        show cut r.prob f (f h) h = r.prob h by simp [cut],
        Real.log_div hp.ne' hpb.ne', Real.log_div hr.ne' hrb.ne']
      ring
  · intro b _ hb
    simp [cut, Ne.symm hb]
  · simp

theorem represent_joint (q : Law H) (μ : Law D) (P : D → H → ℝ)
    (hP : ∀ d h, 0 ≤ P d h) (hm : ∀ h, ∑ d, P d h = q.prob h) :
    ∃ K : Kernel H D, joint q.prob K = P := by
  let K : Kernel H D := fun h =>
    if hz : q.prob h = 0 then μ else
      ⟨fun d => P d h / q.prob h, fun d => div_nonneg (hP d h) (q.nonneg h),
        by simp only [div_eq_mul_inv, ← sum_mul, hm, mul_inv_cancel₀ hz]⟩
  refine ⟨K, ?_⟩
  funext d h
  by_cases hz : q.prob h = 0
  · have he : P d h = 0 := le_antisymm
      ((single_le_sum (f := fun i => P i h) (fun i _ => hP i h) (mem_univ d)).trans_eq
        ((hm h).trans hz)) (hP d h)
    simp [joint, hz, he]
  · simp [joint, K, hz, mul_div_cancel₀]

end

end SampleCompression.Potential
