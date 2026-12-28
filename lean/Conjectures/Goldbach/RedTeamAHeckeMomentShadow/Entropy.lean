import Mathlib
import Conjectures.Goldbach.Bsd386Dispersion.Volume122
-- SPDX-License-Identifier: Apache-2.0

section
/-! A signed auxiliary reading can be played together with an ordinary reading. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {P : Plane X} (m : Mosaic P) {h k : ℝ} {J : Type} [Fintype J] (K : J → X)
  {f g : J → Score P.Y}

lemma play_block (f : J → Score P.Y) (h t : ℝ) (i : J) :
    (m.play h K f).level t ≤ P.block (K i) ((f i).level t) := by
  rw [m.levels]
  split
  · exact Finset.inf_le (Finset.mem_univ _)
  exact bot_le

lemma played_add (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hf : ∀ i, Box h (f i)) (hg : ∀ i, Box k (g i)) :
    m.play h K f + m.play k K g ≤ m.play (h+k) K (fun i => f i + g i) := by
  rw [Score.le_iff_strict]
  intro t
  refine Score.strict_add_le_iff.mpr fun a b hab => ?_
  by_cases h₁ : h < a
  · rw [Score.level_bot_of_lt (m.box hh K hf).hi h₁]
    simp
  by_cases h₂ : k < b
  · rw [Score.level_bot_of_lt (m.box hk K hg).hi h₂]
    simp
  apply le_trans _ (Score.level_le_strict _ hab)
  rw [m.levels (h+k),ite_eq_left (add_le_add (not_lt.mp h₁) (not_lt.mp h₂))]
  refine Finset.le_inf fun i _ => ?_
  apply (inf_le_inf (play_block m K f h a i) (play_block m K g k b i)).trans
  rw [← P.block_inf_right]
  exact P.block_mono le_rfl (Score.inf_le_level_add le_rfl)

lemma box_add {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    {a b : Score L} (ha : Box h a) (hb : Box k b) : Box (h+k) (a+b) where
  lo := by rw [neg_add,← Score.const_add_const]; exact Score.add_mono ha.lo hb.lo
  hi := by rw [← Score.const_add_const]; exact Score.add_mono ha.hi hb.hi

lemma two_payments (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hf : ∀ i, Box h (f i)) (hg : ∀ i, Box k (g i))
    {A B : Score P.Y} (ha : A.L2) (hb : B.L2)
    (hl : A.shift (-(h+k)) ≤ B) (hu : B ≤ A.shift (h+k))
    (he : ∀ i, A + (f i + g i) = B) (U : P.Z) :
    (raise P A).deg U + ((m.play h K f).deg U + (m.play k K g).deg U) ≤
      (raise P B).deg U + 2*(h+k)*deficit K := by
  have h₀ := (m.box hh K hf).l2.l1
  have h₁ := (m.box hk K hg).l2.l1
  have hx := fun i => box_add (hf i) (hg i)
  have h₂ := (m.box (add_nonneg hh hk) K hx).l2.l1
  apply le_trans _ (m.conserve (add_nonneg hh hk) K ha hb hl hu hx he U)
  exact add_le_add le_rfl ((Score.deg_add h₀ h₁ U).trans
    (Score.deg_mono (h₀.add h₁) h₂ (played_add m K hh hk hf hg) U))

end
end HeckeResearch.Readings
end

section
/-! An energy upper bound from a compensating family of scores. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {I : Type*} [Fintype I] [Nonempty I] {h c : ℝ} (E : Ensemble L I h)

theorem energy_aux (F : I → Score L) (hF : ∀ i, (F i).L2)
    (ht : -c ≤ E.d ⊤ + 𝔼 i, (F i).trace)
    (hd : ∀ U, E.d U + (𝔼 i, (F i).deg U) ≤ c) :
    E.energy ≤ (𝔼 i, (F i).inner (F i)) + 6*h*c := by
  have hh := neg_le_self E.nonneg
  have lo := E.mean_box.lo
  have hi := E.mean_box.hi
  let f i t := (F i).deg (E.mean.level t)
  have hf (i : I) : IntervalIntegrable (f i) volume (-h) h :=
    (hF i).intervalIntegrable_deg hh lo hi
  have hf' : IntervalIntegrable (fun t => 𝔼 i, f i t) volume (-h) h := by
    simp only [Finset.expect_eq_sum_div_card,← Finset.sum_apply]
    exact (IntervalIntegrable.sum _ (fun i _ => hf i)).div_const _
  have hav : (𝔼 i, (F i).inner E.mean) =
      -h * (𝔼 i, (F i).trace) + ∫ t in -h..h, 𝔼 i, f i t := by
    simp_rw [Score.inner_interval (hF _) hh lo hi]
    rw [Finset.expect_add_distrib,Finset.mul_expect]
    congr 1
    simp only [Finset.expect_eq_sum_div_card]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum
      (f := f) (fun i _ => hf i)]
  have k : E.mean.inner E.mean + (𝔼 i, (F i).inner E.mean) ≤ h*c + (h - -h)*c := by
    have hm := E.mean_l2.intervalIntegrable_deg hh lo hi
    rw [hav,Score.inner_interval E.mean_l2 hh lo hi,← E.d_top,add_add_add_comm,
      ← mul_add,← intervalIntegral.integral_add hm hf']
    apply add_le_add
    · rw [neg_mul,← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le.mp ht) E.nonneg
    · rw [← smul_eq_mul,← intervalIntegral.integral_const]
      apply intervalIntegral.integral_mono hh (hm.add hf') intervalIntegrable_const
      intro t
      simpa only [E.d_mean] using hd (E.mean.level t)
  have aux (i) : -(2*(F i).inner E.mean) ≤ (F i).inner (F i) + E.mean.inner E.mean := by
    have a := (neg_le_abs _).trans (Score.abs_inner (hF i) E.mean_l2)
    have b := sq_nonneg ((F i).d₂ 0 - E.mean.d₂ 0)
    rw [sub_sq,Score.d₂_zero_sq,Score.d₂_zero_sq] at b
    linarith only [a,b]
  have v := Finset.expect_le_expect (s := Finset.univ) (fun i _ => aux i)
  rw [Finset.expect_neg_distrib,← Finset.mul_expect,Finset.expect_add_distrib,
    Fintype.expect_const] at v
  rw [E.energy_sq]
  linarith only [v,k]

end
end HeckeResearch.Readings
end

section
/-! An initial offset for core readings whose residual blocks can vary. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

open Prefix

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α β ι I : Type} [Fintype ι] [Fintype I] [Nonempty I] {q : ℕ}
  {n V h : ℝ} (R : Session X α β q n V) {time : ι → ℕ}
  {base e : DigitCode α ι q}

def Same (base e : DigitCode α ι q) (time : ι → ℕ) : Prop :=
  ∀ t a b, (∀ i, time i < t → e a i = e b i) ↔ ∀ i, time i < t → base a i = base b i

def Whole (time : ι → ℕ) (s : Finset ι) : Prop :=
  ∀ i j, time i = time j → i ∈ s → j ∈ s

lemma Same.offset (he : Same base e time) :
    (R.flat base).flag (comb time) = (R.flat e).flag (comb time) := by
  let P f := Measurable f ∧ (R.flat base).flag f = (R.flat e).flag f
  have pre (t) : P (part (before time t)) := by
    have eq : ofCode e (before time t) = ofCode base (before time t) := by
      apply Obs.ext
      funext a b
      apply propext
      simp [before,he _ a b]
    exact ⟨part_meas _,by rw [R.flat_part,R.flat_part,eq]⟩
  have zero : P 0 := ⟨measurable_const,by simp [Pi.zero_def]⟩
  have add : ∀ f g, P f → P g → P (f+g) := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1,?_⟩
    simp [Pi.add_def,Studio.flag_add _ hf.1 hg.1,hf.2,hg.2]
  exact (positive_span time P zero add pre ∅ (by simp)).1.2

lemma Same.corrected (he : Same base e time) (h : ℝ)
    {s : Finset ι} (hs : Whole time s) :
    (R.flat base).flag (comb time + signal h s) = (R.flat e).flag (comb time + signal h s) := by
  have he' : DigitEncoded base time (ofCode e s) s :=
    ⟨hs,e,ofCode_rel _ _,he⟩
  rw [← R.recover he' h,he.offset R,← R.signal_digit]
  exact (Studio.flag_add _ (comb_meas time) (signal_meas _ _)).symm

lemma same_average {Ω L : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    (S T : Studio L μ) {f : I → Ω → ℝ} (hf : ∀ i, Measurable (f i))
    (he : ∀ i, S.flag (f i) = T.flag (f i)) :
    S.flag (fun x => 𝔼 i, f i x) = T.flag (fun x => 𝔼 i, f i x) := by
  have mes (s : Finset I) : Measurable fun x => ∑ i ∈ s, f i x := by fun_prop
  have aux (s : Finset I) :
      S.flag (fun x => ∑ i ∈ s, f i x) = T.flag (fun x => ∑ i ∈ s, f i x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi,S.flag_add (hf i) (mes s),T.flag_add (hf i) (mes s),he i,ih]
  have hp : 0 ≤ (Finset.univ.card (α := I) : ℝ)⁻¹ := by positivity
  simp_rw [Finset.expect_eq_sum_div_card,div_eq_inv_mul]
  rw [S.flag_smul (mes _) hp,T.flag_smul (mes _) hp,aux]

def avgSig (h : ℝ) (s : I → Finset ι) (x : ι → ℝ) := 𝔼 i, signal h (s i) x

def auxSig (h : ℝ) (s : I → Finset ι) (i : I) (a : Finset ι) :=
  signal h (s i) - avgSig h s - signal h a

lemma avgSig_eq (h : ℝ) (s : I → Finset ι) (time : ι → ℕ) :
    comb time + avgSig h s = fun x => 𝔼 i, (comb time + signal h (s i)) x := by
  ext x
  simp [avgSig,Finset.expect_add_distrib]

lemma Same.average (he : Same base e time) (h : ℝ) {s : I → Finset ι}
    (hs : ∀ i, Whole time (s i)) :
    (R.flat base).flag (comb time + avgSig h s) = (R.flat e).flag (comb time + avgSig h s) := by
  rw [avgSig_eq]
  exact same_average _ _ (fun i => (comb_meas _).add (signal_meas _ _))
    (fun i => he.corrected R h (hs i))

end
end HeckeResearch.Readings
end

section
/-! Clipped compensating scores in simultaneous coordinates. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

open Prefix

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α β ι I : Type} [Fintype ι] [Fintype I] [Nonempty I] {q : ℕ}
  {n V h δ : ℝ} (R : Session X α β q n V) {time : ι → ℕ}
  {base e : DigitCode α ι q} {s : I → Finset ι}

omit [Fintype ι] [Nonempty I] in
lemma avg_meas (h : ℝ) (s : I → Finset ι) : Measurable (avgSig h s) := by
  have hm (i) := signal_meas h (s i)
  unfold avgSig
  simp only [Finset.expect_eq_sum_div_card]
  fun_prop

omit [Fintype ι] in
lemma avg_bound (hh : 0 ≤ h) (s : I → Finset ι) (x : ι → ℝ) :
    |avgSig h s x| ≤ h :=
  (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    (fun _ _ => Gaussian.clip_abs hh _))

omit [Fintype ι] [Nonempty I] in
lemma aux_meas (h : ℝ) (s : I → Finset ι) (i : I) (a : Finset ι) :
    Measurable (auxSig h s i a) :=
  ((signal_meas _ _).sub (avg_meas _ _)).sub (signal_meas _ _)

omit [Fintype ι] in
lemma aux_bound (hh : 0 ≤ h) (s : I → Finset ι) (i : I) (a : Finset ι) (x : ι → ℝ) :
    |auxSig h s i a x| ≤ 3*h := by
  have hb (t : Finset ι) : |signal h t x| ≤ h := Gaussian.clip_abs hh _
  rw [auxSig,Pi.sub_apply,Pi.sub_apply]
  apply (abs_sub _ _).trans
  linarith only [abs_sub (signal h (s i) x) (avgSig h s x),hb (s i),avg_bound hh s x,hb a]

lemma bounded_flag {L Ω : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L]
    [CompleteSpace L] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (S : Studio L μ) {f : Ω → ℝ} (hf : Measurable f) (hh : 0 ≤ h) (hb : ∀ x, |f x| ≤ h) :
    Box h (S.flag f) := by
  have he : f = fun x => Gaussian.clip h (f x) := by
    funext x
    obtain ⟨hlo,hhi⟩ := abs_le.mp (hb x)
    simp [Gaussian.clip, min_eq_right hhi,max_eq_right hlo]
  simpa only [← S.flag_clip hf,← he] using clip_box (S.flag f) hh

def companion (e : DigitCode α ι q) (h : ℝ) (s : I → Finset ι) (i : I) (a : Finset ι) :=
  (R.flat e).flag (auxSig h s i a)

lemma companion_box (hh : 0 ≤ h) (e : DigitCode α ι q) (i : I) (a : Finset ι) :
    Box (3*h) (companion R e h s i a) :=
  bounded_flag _ (aux_meas ..) (by positivity) (aux_bound hh _ _ _)

lemma Same.cancel (he : Same base e time) (hs : ∀ i, Whole time (s i)) (h : ℝ)
    (i : I) (a : Finset ι) :
    (R.flat base).flag (comb time + avgSig h s) +
      (clip h (R.digit (ofCode e a).fst) + companion R e h s i a) =
        (R.flat base).flag (comb time + signal h (s i)) := by
  rw [he.average R h hs,he.corrected R h (hs i),← R.signal_digit,companion,
    ← Studio.flag_add _ (signal_meas _ _) (aux_meas ..)]
  change _ + (R.flat e).flag (signal h a + auxSig h s i a) = _
  rw [
    ← Studio.flag_add _ ((comb_meas time).add (avg_meas h s))
      ((signal_meas h a).add (aux_meas ..))]
  congr 1
  ext x
  simp only [Pi.add_apply,auxSig,Pi.sub_apply]
  ring

lemma avg_mem {v : ℝ} (hh : 0 ≤ h) (s : I → Finset ι) :
    MemLp (avgSig h s) 2 (iid ι v) :=
  MemLp.of_bound (avg_meas _ _).aestronglyMeasurable h
    (.of_forall fun x => avg_bound hh s x)

lemma offset_bounds (hh : 0 ≤ h) (base : DigitCode α ι q) (time : ι → ℕ) (s : I → Finset ι) (i : I) :
    let A := (R.flat base).flag (comb time + avgSig h s)
    let B := (R.flat base).flag (comb time + signal h (s i))
    A.shift (-(h+3*h)) ≤ B ∧ B ≤ A.shift (h+3*h) := by
  let D := signal h (s i) - avgSig h s
  have hm : Measurable D := (signal_meas ..).sub (avg_meas ..)
  have hb : Box (h+3*h) ((R.flat base).flag D) := by
    apply bounded_flag _ hm (by positivity)
    intro x
    apply (abs_sub (signal h (s i) x) (avgSig h s x)).trans
    have ht : |signal h (s i) x| ≤ h := Gaussian.clip_abs hh _
    linarith only [ht,avg_bound hh s x,hh]
  have he : (R.flat base).flag (comb time + avgSig h s) + (R.flat base).flag D =
      (R.flat base).flag (comb time + signal h (s i)) := by
    rw [← Studio.flag_add _ ((comb_meas time).add (avg_meas ..)) hm]
    congr 1
    ext x
    simp only [D,Pi.sub_apply,Pi.add_apply]
    ring
  dsimp only
  rw [← Score.add_const,← Score.add_const,← he]
  exact ⟨Score.add_mono le_rfl hb.lo,Score.add_mono le_rfl hb.hi⟩

end
end HeckeResearch.Readings
end

section
/-! Exact expansion of the companion variance in a single digit encoding. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

open Prefix

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α β ι I : Type} [Fintype ι] [Fintype I] [Nonempty I] {q : ℕ}
  {n V h δ : ℝ} (R : Session X α β q n V) {time : ι → ℕ}
  {base e : DigitCode α ι q} {s : I → Finset ι}

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [Nonempty I] in
lemma avg_integral {f : I → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    (∫ x, 𝔼 i, f i x ∂μ) = 𝔼 i, ∫ x, f i x ∂μ := by
  simp only [Finset.expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum _ (fun i _ => hf i)]

def paired (μ : Measure Ω) (f g : Ω → ℝ) := ∫ x, f x * g x ∂μ

lemma paired_comm (μ : Measure Ω) (f g : Ω → ℝ) : paired μ f g = paired μ g f := by
  unfold paired
  simp_rw [mul_comm]

lemma paired_sub {f g k : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hk : MemLp k 2 μ) :
    paired μ (f-g) k = paired μ f k - paired μ g k := by
  unfold paired
  simp only [Pi.sub_apply,sub_mul]
  exact integral_sub (hf.integrable_mul hk) (hg.integrable_mul hk)

lemma paired_sub' {f g k : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hk : MemLp k 2 μ) :
    paired μ f (g-k) = paired μ f g - paired μ f k := by
  rw [paired_comm,paired_sub hg hk hf,paired_comm μ g,paired_comm μ k]

omit [Nonempty I] in
lemma paired_avg {f : I → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ)
    (hg : MemLp g 2 μ) : paired μ (fun x => 𝔼 i, f i x) g = 𝔼 i, paired μ (f i) g := by
  unfold paired
  simp_rw [Finset.expect_mul]
  exact avg_integral (f := fun i x => f i x*g x) (fun i => (hf i).integrable_mul hg)
end

include R in
lemma sig_trace (base : DigitCode α ι q) (hh : 0 ≤ h) (a : Finset ι) :
    ∫ x, signal h a x ∂iid ι (1/n) = 0 := by
  rw [← (R.flat base).trace (signal_meas _ _),R.signal_digit,R.clip_trace hh]

lemma companion_trace (e : DigitCode α ι q) (hh : 0 ≤ h) (i : I) (a : Finset ι) :
    (companion R e h s i a).trace = 0 := by
  have hi (t : Finset ι) : Integrable (signal h t) (iid ι (1/n)) :=
    (signal_mem hh t).integrable (by simp)
  have hm : Integrable (avgSig h s) (iid ι (1/n)) := (avg_mem hh s).integrable (by simp)
  rw [companion,Studio.trace _ (aux_meas ..),auxSig,integral_sub' ((hi _).sub hm) (hi _),
    integral_sub' (hi _) hm]
  unfold avgSig
  rw [avg_integral (f := fun i => signal h (s i)) (fun i => hi _)]
  simp only [sig_trace R e hh,Fintype.expect_const,sub_zero]

def overlap [DecidableEq ι] (n : ℝ) (s : I → Finset ι) : ℝ :=
  𝔼 i, 𝔼 j, ((s i ∩ s j).card : ℝ) / n

variable [DecidableEq ι]
include R in
lemma discrepancy (e : DigitCode α ι q) (hh : 0 < h) (a b : Finset ι) :
    |paired (iid ι (1/n)) (signal h a) (signal h b) - (a ∩ b).card / n| ≤ tail V h := by
  rw [paired,← (R.flat e).inner (signal_meas _ _) (signal_meas _ _),R.signal_digit,
    R.signal_digit,← R.overlap e]
  exact R.clip_pair hh _ _

def Residue (s : I → Finset ι) (i : I) (a : Finset ι) (d : ℕ) : Prop :=
  a.card = (s i).card + d ∧ ∀ j, a ∩ s j = s i ∩ s j

omit [DecidableEq ι] [Nonempty I] in
lemma paired_avgSig (hh : 0 ≤ h) (s : I → Finset ι) {g : (ι → ℝ) → ℝ}
    (hg : MemLp g 2 (iid ι (1/n))) :
    paired (iid ι (1/n)) (avgSig h s) g = 𝔼 i, paired (iid ι (1/n)) (signal h (s i)) g :=
  paired_avg (f := fun i => signal h (s i)) (fun _ => signal_mem hh _) hg

include R in
lemma avg_square (e : DigitCode α ι q) (hh : 0 < h) (s : I → Finset ι) :
    paired (iid ι (1/n)) (avgSig h s) (avgSig h s) ≤ overlap n s + tail V h := by
  have hm (i : I) : MemLp (signal h (s i)) 2 (iid ι (1/n)) := signal_mem hh.le _
  rw [paired_avgSig hh.le s (avg_mem hh.le s),overlap]
  rw [← Fintype.expect_const (ι := I) (tail V h),← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun i _ => ?_
  rw [paired_comm,paired_avgSig hh.le s (hm i),
    ← Fintype.expect_const (ι := I) (tail V h),← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun j _ => ?_
  rw [paired_comm]
  exact le_add_of_sub_left_le ((le_abs_self _).trans (discrepancy R e hh _ _))

end
end HeckeResearch.Readings
end

section
/-! Bound the loss from the arbitrary extra observed block by its length. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

open Prefix

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α β ι I : Type} [Fintype ι] [Fintype I] [Nonempty I] {q : ℕ}
  {n V h δ : ℝ} (R : Session X α β q n V) {time : ι → ℕ}
  {base e : DigitCode α ι q} {s : I → Finset ι}

variable [DecidableEq ι] {i : I} {a : Finset ι} {d : ℕ}

include R in
lemma avg_difference (e : DigitCode α ι q) (hh : 0 < h) (hr : Residue s i a d) :
    paired (iid ι (1/n)) (avgSig h s) (signal h a) -
    paired (iid ι (1/n)) (avgSig h s) (signal h (s i)) ≤ 2 * tail V h := by
  rw [paired_avgSig hh.le s (signal_mem hh.le _),paired_avgSig hh.le s (signal_mem hh.le _),
    ← Finset.expect_sub_distrib]
  refine Finset.expect_le Finset.univ_nonempty fun j _ => ?_
  rw [paired_comm,paired_comm _ _ (signal h (s i))]
  have ha := (abs_le.mp (discrepancy R e hh a (s j))).2
  have hb := (abs_le.mp (discrepancy R e hh (s i) (s j))).1
  rw [hr.2 j] at ha
  linarith only [ha,hb]

include R in
omit [Fintype I] [Nonempty I] in
lemma residual_variance (e : DigitCode α ι q) (hh : 0 < h) (hr : Residue s i a d) :
    paired (iid ι (1/n)) (signal h (s i) - signal h a) (signal h (s i) - signal h a) ≤
      d/n + 4 * tail V h := by
  have hm (t : Finset ι) : MemLp (signal h t) 2 (iid ι (1/n)) := signal_mem hh.le _
  rw [paired_sub (hm _) (hm _) ((hm _).sub (hm _)),
    paired_sub' (hm _) (hm _) (hm _),paired_sub' (hm _) (hm _) (hm _),
    paired_comm _ (signal h (s i)) (signal h a)]
  have ha := (abs_le.mp (discrepancy R e hh a a)).2
  have hb := (abs_le.mp (discrepancy R e hh (s i) (s i))).2
  have hc := (abs_le.mp (discrepancy R e hh a (s i))).1
  rw [Finset.inter_self,hr.1,Nat.cast_add,add_div] at ha
  rw [Finset.inter_self] at hb
  rw [hr.2,Finset.inter_self] at hc
  linarith only [ha,hb,hc]

lemma companion_square (e : DigitCode α ι q) (hh : 0 < h) (hr : Residue s i a d) :
    (companion R e h s i a).inner (companion R e h s i a) ≤
      d/n + overlap n s + 9 * tail V h := by
  have hm := (signal_mem (v := 1/n) hh.le (s i)).sub (signal_mem hh.le a)
  have ht := avg_mem (v := 1/n) hh.le s
  rw [companion,Studio.inner _ (aux_meas ..) (aux_meas ..)]
  change paired (iid ι (1/n)) (auxSig h s i a) (auxSig h s i a) ≤ _
  rw [auxSig,sub_right_comm,paired_sub hm ht (hm.sub ht),paired_sub' hm hm ht,
    paired_sub' ht hm ht,paired_comm _ _ (avgSig h s),
    paired_sub' ht (signal_mem hh.le _) (signal_mem hh.le _)]
  linarith only [avg_square R e hh s,avg_difference R e hh hr,residual_variance R e hh hr]

end
end HeckeResearch.Readings
end

section
/-! Digit readings with a common core and an arbitrary observed residual. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

open Prefix

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α β ι I : Type} [Fintype ι] [Fintype I] [Nonempty I] {q : ℕ}
  {n V h δ : ℝ} (R : Session X α β q n V) {time : ι → ℕ}
  {base e : DigitCode α ι q} {s : I → Finset ι}

variable [DecidableEq ι] {d : ℕ} {i : I}

structure TailCode (base : DigitCode α ι q) (time : ι → ℕ) (δ h : ℝ)
    (s : I → Finset ι) (d : ℕ) (i : I) (F : Score R.Z) where
  J : Type
  [fin : Fintype J]
  K : J → X
  code : J → DigitCode α ι q
  mask : J → Finset ι
  close : deficit K ≤ δ
  same : ∀ j, Same base (code j) time
  extra : ∀ j, Residue s i (mask j) d
  reading : F = R.read h K fun j => (ofCode (code j) (mask j)).fst

def chargeSq (n V h : ℝ) (s : I → Finset ι) (d : ℕ) :=
  d/n + overlap n s + 9*tail V h

namespace TailCode
variable {R} {F : Score R.Z} (T : TailCode R base time δ h s d i F)

instance : Fintype T.J := T.fin

def compensate := R.mosaic.play (3*h) T.K (fun j => companion R (T.code j) h s i (T.mask j))

lemma bounded (hh : 0 < h) : Box (3*h) T.compensate :=
  R.mosaic.box (by positivity) _ (fun _ => companion_box R hh.le _ _ _)

lemma trace (hh : 0 < h) : -(8*h*δ) ≤ F.trace + T.compensate.trace := by
  have hb : 0 ≤ 3*h := by positivity
  have ha := R.trace hh.le T.K (fun j => (ofCode (T.code j) (T.mask j)).fst)
  have hc := R.mosaic.trace hb T.K (fun j =>
    companion_box (s := s) R hh.le (T.code j) i (T.mask j))
  simp only [companion_trace _ _ hh.le,mul_zero,Finset.sum_const_zero] at hc
  rw [congrArg Score.trace T.reading,compensate]
  have hz := (abs_nonneg _).trans ha
  linarith only [(abs_le.mp ha).1,(abs_le.mp hc).1,hz,
    mul_le_mul_of_nonneg_left T.close hh.le]

lemma square (hh : 0 < h) :
    T.compensate.inner T.compensate ≤ (1+δ) * chargeSq n V h s d + 27*h^2*δ := by
  have hb : 0 ≤ 3*h := by positivity
  have hf := fun j => companion_box (s := s) R hh.le (T.code j) i (T.mask j)
  have he := R.mosaic.inner hb T.K hf hf
  have sum : ∑ j, codim (T.K j) ≤ 1+δ := by
    have hd := T.close
    rw [deficit] at hd
    linarith only [hd,size_nonneg (Finset.univ.inf T.K)]
  have hc : 0 ≤ chargeSq n V h s d := by
    have ha := tail_nonneg V hh.le
    have ho : 0 ≤ overlap n s := Finset.expect_nonneg fun _ _ =>
      Finset.expect_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) R.n_pos.le
    unfold chargeSq
    have hn := R.n_pos
    positivity
  apply (le_add_of_sub_left_le (le_trans (le_abs_self _) he)).trans
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_right sum hc)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (companion_square R (T.code j) hh (T.extra j)) (codim_nonneg _)
  · rw [show 3*(3*h)^2=27*h^2 by ring]
    exact mul_le_mul_of_nonneg_left T.close (by positivity)

lemma offset (hh : 0 < h) (hs : ∀ i, Whole time (s i)) (U : R.Z) :
    ((R.high base).flag (comb time + avgSig h s)).deg U + (F.deg U + T.compensate.deg U) ≤
      ((R.high base).flag (comb time + signal h (s i))).deg U + 8*h*δ := by
  have ma := (comb_meas time).add (avg_meas h s)
  have mb := (comb_meas time).add (signal_meas h (s i))
  rw [R.high_flag ma,R.high_flag mb,congrArg (fun x : Score R.Z => x.deg U) T.reading,compensate]
  have hb := offset_bounds R hh.le base time s i
  have he := two_payments R.mosaic T.K hh.le (by positivity : 0 ≤ 3*h)
    (fun j => clip_box (R.digit (ofCode (T.code j) (T.mask j)).fst) hh.le)
    (fun j => companion_box (s := s) R hh.le (T.code j) i (T.mask j))
    ((Studio.l2_iff _ ma).mpr ((comb_mem _).add (avg_mem hh.le _)))
    ((Studio.l2_iff _ mb).mpr ((comb_mem _).add (signal_mem hh.le _)))
    hb.1 hb.2 (fun j => (T.same j).cancel R hs h i _) U
  apply he.trans
  rw [show 2*(h+3*h)=8*h by ring]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left T.close (by positivity))

end TailCode

end
end HeckeResearch.Readings
end

section
/-! Initial block energy estimate with an arbitrarily encoded final block of observations. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

open Prefix

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α β ι I : Type} [Fintype ι] [Fintype I] [Nonempty I] {q : ℕ}
  {n V h δ : ℝ} (R : Session X α β q n V) {time : ι → ℕ}
  {base e : DigitCode α ι q} {s : I → Finset ι}

variable [DecidableEq ι] {d : ℕ}

theorem residual_bound (hh : 0 < h) (E : Ensemble R.Z I h)
    (hs : ∀ i, Whole time (s i))
    (he : ∀ i, Nonempty (TailCode R base time δ h s d i (E.f i))) :
    E.energy ≤ (1+δ) * chargeSq n V h s d + 75*h^2*δ := by
  let T (i : I) := (he i).some
  let F (i : I) := (T i).compensate
  have ht : -(8*h*δ) ≤ E.d ⊤ + 𝔼 i, (F i).trace := by
    rw [Ensemble.d,← Finset.expect_add_distrib]
    refine Finset.le_expect Finset.univ_nonempty fun i _ => ?_
    rw [Score.deg_top]
    exact (T i).trace hh
  have hu (U) : E.d U + (𝔼 i, (F i).deg U) ≤ 8*h*δ := by
    let f (i) := comb time + signal h (s i)
    have hm (i) : Measurable (f i) := (comb_meas time).add (signal_meas _ _)
    have hm' (i) : ((R.high base).flag (f i)).L2 :=
      ((R.high base).l2_iff (hm i)).mpr ((comb_mem _).add (signal_mem hh.le _))
    have hc := (R.high base).deg_expect hm hm' U
    rw [show (fun x => 𝔼 i, f i x) = comb time + avgSig h s from (avgSig_eq ..).symm] at hc
    have hav := Finset.expect_le_expect (s := Finset.univ) fun i _ => (T i).offset hh hs U
    simp only [Finset.expect_add_distrib,Fintype.expect_const] at hav
    unfold f at hc
    unfold Ensemble.d F
    linarith only [hc,hav]
  have hq : (𝔼 i, (F i).inner (F i)) ≤ (1+δ)*chargeSq n V h s d + 27*h^2*δ :=
    Finset.expect_le Finset.univ_nonempty fun i _ => (T i).square hh
  have hp := energy_aux E F (fun i => ((T i).bounded hh).l2) ht hu
  linarith only [hp,hq]

end
end HeckeResearch.Readings
end
