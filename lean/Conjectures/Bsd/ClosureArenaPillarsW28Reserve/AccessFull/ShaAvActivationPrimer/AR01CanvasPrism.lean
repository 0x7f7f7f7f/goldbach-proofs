import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AR00ArchInterface

/- Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0
   ShaFiniteness/Arch, Direct/Ortho, and Direct/Blocks and Mix via
   ShaActivationUpper.AU01LowerInterfaceAndExtract, copyright 2026 Contributors. -/
noncomputable section

namespace Conjectures.Bsd
open ShaAvArenaV2 ShaAvArenaV2.Jets
open ShaAvCoarseV1 ShaAvCoarseV1.SAV
open ShaAvImpossibleV1 ShaAvImpossibleV1.AR
open ShaAvActivationPrimer ShaAvJetsComplete
open ShaAvJetsComplete.ArchExt
open PriceFixed
open ShaAccessExact.SceneVExact (warp warp_eq cut_warp_of_bijective)
open ShaOpsSweetspotV2 (opBlockExact)
open FsRebuildFixed.OpExtras
open Filter MeasureTheory Function
open scoped Topology
open OAI.NumberTheory.ShaFiniteness.Arch (Stripe)
open Stage Stage.Obj

namespace ShaAvActivationPrimer

section
variable {L α:Type*} [RankLat L]

variable {s t:Finset α} {x y:α → L}

lemma redundancy_insert [DecidableEq α] {i} (h:i ∉ s) (x:α → L):
    redundancy (insert i s) x=redundancy s x+len (x i ⊓ s.sup x) := by
  unfold redundancy
  rw [Finset.sum_insert h,Finset.sup_insert]
  linarith [len_val (x i) (s.sup x)]

lemma redundancy_subset (h:s ⊆ t) (x:α → L):
    redundancy s x≤redundancy t x := by
  classical
  rw [← Finset.union_sdiff_of_subset h,redundancy_union Finset.disjoint_sdiff]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (redundancy_nonneg ..)) (len_nonneg _)

lemma redundancy_mono (h:∀ i ∈ s,x i≤y i): redundancy s x≤redundancy s y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [redundancy,len_bot]
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [redundancy_insert hi,redundancy_insert hi]
    exact add_le_add (ih h.2)
      (len_mono (inf_le_inf h.1 (Finset.sup_mono_fun h.2)))

end

/-- A finite direct decomposition of an object in a rank lattice. -/
structure Blocks (L:Type*) [RankLat L] (ι:Type*) [Fintype ι] where
  block: ι → L
  cover: ⨆ i,block i = ⊤
  mass: ∑ i,len (block i)=total L

namespace Blocks
theorem ext {L:Type*} {ι:Type*} [RankLat L] [Fintype ι] {b c:Blocks L ι}
    (h:b.block=c.block): b=c := by
  cases b
  cases c
  simp_all
variable {L:Type*} [RankLat L] {ι:Type*} [Fintype ι]
variable (b:Blocks L ι)

/-- Glue ambient cuts by restricting and adding. -/
def glue (A:ι → L): L:= ⨆ i,b.block i ⊓ A i

/-- Splitting of a cut over the blocks. -/
def Split (A:L): Prop:= b.glue (fun _ => A)=A

lemma len_iSup {A:ι → L} (h:∀ i,A i≤b.block i):
    len (⨆ i,A i)=∑ i,len (A i) := by
  have hb: redundancy Finset.univ b.block=0 := by
    simp [redundancy,Finset.sup_eq_iSup,b.mass,b.cover,total]
  have ha: redundancy Finset.univ A=0:=
    le_antisymm ((redundancy_mono (fun i _ => h i)).trans_eq hb) (redundancy_nonneg ..)
  symm
  simpa [redundancy,sub_eq_zero,Finset.sup_eq_iSup] using ha

lemma len_glue (A:ι → L): len (b.glue A)=∑ i,len (b.block i ⊓ A i):=
  b.len_iSup (fun _ => inf_le_left)

lemma iSup_inf {A B:ι → L} (ha:∀ i,A i≤b.block i) (hb:∀ i,B i≤b.block i):
    (⨆ i,A i) ⊓ (⨆ i,B i) = ⨆ i,A i ⊓ B i := by
  symm
  apply eq_of_len_eq (iSup_le (fun i => inf_le_inf (le_iSup _ i) (le_iSup _ i)))
  have hs: (⨆ i,A i) ⊔ (⨆ i,B i) = ⨆ i,A i ⊔ B i := by rw [iSup_sup_eq]
  have h:= len_val (⨆ i,A i) (⨆ i,B i)
  rw [hs,b.len_iSup (fun i => sup_le (ha i) (hb i)),b.len_iSup ha,b.len_iSup hb] at h
  rw [b.len_iSup (fun i => inf_le_of_left_le (ha i))]
  apply add_right_cancel (b:= ∑ i,len (A i ⊔ B i))
  rw [h,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  simp_rw [len_val]

@[simp] lemma block_inf_glue (A:ι → L) (i:ι):
    b.block i ⊓ b.glue A=b.block i ⊓ A i := by
  classical
  let B (j:ι):= if j=i then b.block j else ⊥
  have hj (j:ι): B j≤b.block j := by dsimp [B]; split <;> simp
  have hi: B i=b.block i:= ite_eq_left rfl
  have hs: (⨆ j,B j)=b.block i := by
    refine le_antisymm (iSup_le fun j => ?_) (le_trans hi.symm.le (le_iSup _ i))
    by_cases j=i <;> simp [B, *]
  unfold glue
  conv_lhs => lhs; rw [← hs]
  rw [b.iSup_inf hj (by exact fun _ => inf_le_left)]
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i ?_)
  · by_cases j=i <;> simp [B, *]
  · simp [hi]

lemma glue_le_iff {A:ι → L} {X:L}:
    b.glue A≤X ↔ ∀ i,b.block i ⊓ A i≤b.block i ⊓ X := by simp [glue]

lemma glue_le {A:ι → L} {X:L} (h:∀ i,b.block i ⊓ A i≤X): b.glue A≤X:= iSup_le h

lemma glue_le_glue {A B:ι → L} (h:∀ i,b.block i ⊓ A i≤b.block i ⊓ B i):
    b.glue A≤b.glue B:=
  b.glue_le_iff.mpr fun i => by simpa using h i

lemma mono_glue: Monotone b.glue:= fun _ _ h => b.glue_le_glue fun i => inf_le_inf_left _ (h i)

lemma split_glue (A:ι → L): b.Split (b.glue A) := by
  change (⨆ i,b.block i ⊓ b.glue A)=_
  simp only [block_inf_glue]; rfl

lemma split_of_le {A:L} {i:ι} (h:A≤b.block i): b.Split A := by
  refine le_antisymm (b.glue_le fun _ => inf_le_right) ?_
  unfold glue
  exact le_iSup_of_le i (le_inf h le_rfl)

@[simp] lemma split_bot: b.Split ⊥ := by simp [Split,glue]
@[simp] lemma split_top: b.Split ⊤ := by simp [Split,glue,b.cover]
@[simp] lemma split_block (i:ι): b.Split (b.block i):= b.split_of_le le_rfl

lemma glue_inf (A B:ι → L):
    b.glue A ⊓ b.glue B=b.glue (fun i => A i ⊓ B i) := by
  unfold glue
  rw [b.iSup_inf (fun _ => inf_le_left) (fun _ => inf_le_left)]
  refine iSup_congr fun i => ?_
  dsimp; ac_rfl

namespace Split
variable {b} {X Y:L}

lemma le_iff (hx:b.Split X): X≤Y ↔ ∀ i,b.block i ⊓ X≤b.block i ⊓ Y := by
  conv_lhs => rw [← hx]
  exact b.glue_le_iff

lemma ext (hx:b.Split X) (hy:b.Split Y) (h:∀ i,b.block i ⊓ X=b.block i ⊓ Y): X=Y:=
  le_antisymm (hx.le_iff.mpr fun i => (h i).le) (hy.le_iff.mpr fun i => (h i).ge)

lemma len_eq (hx:b.Split X): len X=∑ i,len (b.block i ⊓ X):=
  (congrArg len hx).symm.trans (b.len_glue _)

lemma inf (hx:b.Split X) (hy:b.Split Y): b.Split (X ⊓ Y) := by
  rw [← hx,← hy,glue_inf]; apply split_glue

lemma sup (hx:b.Split X) (hy:b.Split Y): b.Split (X ⊔ Y):=
  le_antisymm (b.glue_le fun _ => inf_le_right)
    (sup_le (hx.le_iff.mpr fun i => by rw [block_inf_glue]; gcongr; exact le_sup_left)
      (hy.le_iff.mpr fun i => by rw [block_inf_glue]; gcongr; exact le_sup_right))

lemma iSup {α:Sort*} {f:α → L} (h:∀ j,b.Split (f j)): b.Split (⨆ j,f j):=
  le_antisymm (b.glue_le fun _ => inf_le_right) (iSup_le fun j =>
    (h j).le_iff.mpr fun i => by rw [block_inf_glue]; exact inf_le_inf_left _ (le_iSup _ _))

lemma block_inf_iSup {α:Sort*} {f:α → L} (h:∀ j,b.Split (f j)) (i:ι):
    b.block i ⊓ (⨆ j,f j) = ⨆ j,b.block i ⊓ f j := by
  have hle: (⨆ j,f j)≤b.glue fun i => ⨆ j,b.block i ⊓ f j:=
    iSup_le fun j => (h j).le_iff.mpr fun i => by
      rw [block_inf_glue]; exact le_inf inf_le_left (le_iSup_of_le j le_rfl)
  apply le_antisymm
  · refine (inf_le_inf_left _ hle).trans ?_
    rw [block_inf_glue]; exact inf_le_right
  · exact iSup_le fun j => inf_le_inf_left _ (le_iSup _ j)

lemma block_inf_sup (hx:b.Split X) (hy:b.Split Y) (i:ι):
    b.block i ⊓ (X ⊔ Y)=b.block i ⊓ X ⊔ b.block i ⊓ Y := by
  have h: ∀ j: Bool,b.Split (cond j X Y) := by rintro (_|_) <;> assumption
  simpa [iSup_bool_eq] using block_inf_iSup h i

lemma gap_eq (hx:b.Split X) (hy:b.Split Y):
    gap X Y=∑ i,gap (b.block i ⊓ X) (b.block i ⊓ Y) := by
  rw [AR.gap_eq,hx.len_eq,(hx.inf hy).len_eq,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AR.gap_eq]; ac_rfl
end Split
end Blocks

namespace Blocks
section
universe u
variable {L:Type u} [RankLat L] {ι:Type*} [Fintype ι] (b:Blocks L ι)

section
variable [FTh L]

/-- Cutwise splitting. -/
def Fits (x:F L): Prop:= ∀ t,b.Split (cut x t)

/-- Assemble a blockwise choice. The fit condition on inputs is not required. -/
def mix (x:ι → F L): F L:=
  assemble (F L) (fun t => b.glue fun i => cut (x i) t)

/-- Scalar scores per block. -/
def flag (s:ι → ℝ): F L:= b.mix fun i => anchor (s i)

/-- Translation by a block score. -/
def add (x:F L) (s:ι → ℝ): F L:= b.mix fun i => shift x (s i)

end

lemma gap_glue (A C:ι → L):
    gap (b.glue A) (b.glue C)≤∑ i,gap (A i) (C i) := by
  rw [(b.split_glue A).gap_eq (b.split_glue C)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [block_inf_glue,block_inf_glue]
  exact gap_inf_left_le _ _ _

lemma dist_glue (A C:ι → L):
    dist (b.glue A) (b.glue C)≤∑ i,dist (A i) (C i) := by
  simp_rw [dist_eq_d1,d1_eq,Finset.sum_add_distrib]
  exact add_le_add (b.gap_glue ..) (b.gap_glue ..)

lemma continuous_glue: Continuous b.glue := by
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => b.dist_glue y x) ?_
  have hc: Continuous fun y: ι → L => ∑ i,dist (y i) (x i) := by fun_prop
  simpa using hc.tendsto x

private lemma abs_tail (f:ℝ → L) (t:ℝ):
    |tailLen f t| = dist (f t) (if t≤0 then ⊤ else ⊥) := by
  unfold tailLen; split
  · rw [dist_top,abs_of_nonpos (sub_nonpos.mpr (len_le_total _))]
    ring
  · rw [sub_zero,dist_bot,abs_of_nonneg (len_nonneg _)]

variable [FTh L]

lemma cut_mix (x:ι → F L) (t:ℝ):
    cut (b.mix x) t=b.glue fun i => cut (x i) t := by
  refine congrFun (cut_assemble' ⟨fun _ _ h => b.mono_glue fun i => antitone_cut' _ h,
    fun t => b.continuous_glue.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.mpr fun i => (isFil_cut (x i)).left t),?_⟩) t
  refine (integrable_finsetSum Finset.univ fun i _ => (isFil_cut (x i)).tail.abs).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable (show Continuous (fun t:ℝ => 1 + |t|) from continuous_const.add continuous_id.abs) |>.mul ?_
    have anti: Antitone fun t => len (b.glue fun i => cut (x i) t):=
      fun _ _ h => len_mono (b.mono_glue fun i => antitone_cut' _ h)
    exact anti.measurable.aestronglyMeasurable.sub
      ((measurable_const.ite measurableSet_Iic measurable_const).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro v
    have h: b.glue (fun _ => if v≤0 then ⊤ else ⊥)=if v≤0 then ⊤ else ⊥ := by
      by_cases v≤0
      · simpa [*] using show b.glue _=_ from b.split_top
      · simpa [*] using show b.glue _=_ from b.split_bot
    simp_rw [Real.norm_eq_abs,abs_mul,abs_tail,← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    conv_lhs => rw [← h]
    apply dist_glue

lemma fits_mix (x:ι → F L): b.Fits (b.mix x) := by
  intro t; rw [cut_mix]; apply split_glue

lemma fits_flag (s:ι → ℝ): b.Fits (b.flag s):= b.fits_mix _

lemma fits_add (x:F L) (s:ι → ℝ): b.Fits (b.add x s):= b.fits_mix _

lemma Fits.mix_const {b:Blocks L ι} {x} (hx:b.Fits x): b.mix (fun _ => x)=x:=
  cut_ext' fun t => (cut_mix ..).trans (hx t)

end
end Blocks

section
open Classical
variable {C:Stage}

structure Tiles (X:C.Obj) (ι:Type*) [Fintype ι] where
  e: ι → (Hom X X)
  ortho: Ortho e
  sum_one: ∑ i,e i=1

namespace Tiles

variable {X:C.Obj} {ι:Type*} [Fintype ι] (T:Tiles X ι)
  {a b:Hom X X}

def cell (a:Hom X X) (i j:ι):= T.e i*a*T.e j

lemma sum_cell (a:Hom X X): ∑ i,∑ j,T.cell a i j=a := by
  simp [cell,← Finset.mul_sum,← Finset.sum_mul,T.sum_one]

lemma ext (h:∀ i j,T.cell a i j=T.cell b i j): a=b := by
  rw [← T.sum_cell a,← T.sum_cell b]
  simp only [h]

lemma cell_mul (a b:Hom X X) (i k:ι):
    T.cell (a*b) i k=∑ j,T.cell a i j*T.cell b j k := by
  unfold cell
  have e: ∑ j,T.e j*T.e j=1 := by simpa only [T.ortho.sq] using T.sum_one
  calc
    _=(T.e i*a)*(∑ j,T.e j*T.e j)*(b*T.e k) := by simp [e,mul_assoc]
    _=_ := by simp [Finset.mul_sum,Finset.sum_mul,mul_assoc]

lemma path {i k} (h:T.cell (a*b) i k ≠ 0):
    ∃ j,T.cell a i j ≠ 0 ∧ T.cell b j k ≠ 0 := by
  rw [T.cell_mul] at h
  obtain ⟨j,_,hj⟩:= Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨j,left_ne_zero_of_mul hj,right_ne_zero_of_mul hj⟩

def keep (R:ι → ι → Prop) (a:Hom X X):=
  ∑ i,∑ j,if R i j then T.cell a i j else 0

lemma keep_sub (R) (a b:Hom X X):
    T.keep R (a-b)=T.keep R a - T.keep R b := by
  simp only [keep,cell,mul_sub,sub_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split <;> simp

lemma keep_add (R) (a b:Hom X X):
    T.keep R (a+b)=T.keep R a+T.keep R b:=
  (sub_eq_iff_eq_add.mp (by rw [← T.keep_sub,add_sub_cancel_right]))

lemma commute_keep {x} (he:∀ i,Commute x (T.e i)) (ha:Commute x a) (R):
    Commute x (T.keep R a) := by
  refine Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  split
  · exact ((he i).mul_right ha).mul_right (he j)
  · exact Commute.zero_right _

lemma stable_keep {U} (he:∀ i,(T.e i).Stable U) (ha:a.Stable U) (R):
    (T.keep R a).Stable U := by
  refine .sum fun i _ => .sum fun j _ => ?_
  split
  · exact ((he i).mul ha).mul (he j)
  · exact .zero

lemma cell_keep (R) (a:Hom X X) (i j) [Decidable (R i j)]:
    T.cell (T.keep R a) i j=if R i j then T.cell a i j else 0 := by
  simp only [cell,keep,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · split_ifs
      · rw [← mul_assoc,← mul_assoc,T.ortho.sq,mul_assoc,T.ortho.sq]
      · simp
    · intro j' _ h
      split
      · simp only [mul_assoc,T.ortho.mul h,mul_zero]
      · simp
  · intro i' _ h
    refine Finset.sum_eq_zero fun _ _ => ?_
    split
    · simp only [← mul_assoc,T.ortho.mul (Ne.symm h),zero_mul]
    · simp

variable {R:ι → ι → Prop}

lemma keep_eq_zero (h:∀ i j,T.cell a i j ≠ 0 → ¬R i j): T.keep R a=0:=
  T.ext fun i j => by rw [cell_keep]; simp [cell]; exact fun hr => not_ne_iff.mp fun he => h i j he hr

lemma keep_self (h:∀ i j,T.cell a i j ≠ 0 → R i j): T.keep R a=a:=
  T.ext fun i j => by rw [cell_keep]; split; rfl; exact (not_ne_iff.mp (mt (h i j) ‹_›)).symm

lemma keep_mul (h:∀ i j k,T.cell a i j ≠ 0 → T.cell b j k ≠ 0 →
    (R i k ↔ R i j ∧ R j k)):
    T.keep R (a*b)=T.keep R a*T.keep R b := by
  refine T.ext fun i k => ?_
  rw [cell_keep,cell_mul,cell_mul]
  simp_rw [cell_keep]
  split
  · rename_i hr
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases ha: T.cell a i j=0
    · simp [ha]
    by_cases hb: T.cell b j k=0
    · simp [hb]
    obtain ⟨hij,hjk⟩:= (h i j k ha hb).mp hr
    rw [ite_eq_left hij,ite_eq_left hjk]
  · rename_i hr
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    by_cases ha: T.cell a i j=0
    · simp [ha]
    by_cases hb: T.cell b j k=0
    · simp [hb]
    rcases not_and_or.mp ((h i j k ha hb).not.mp hr) with h|h <;> simp [h]

variable {s:Finset ι}

def screen (s:Finset ι):= ∑ j ∈ s,T.e j

lemma cell_screen_mul (s) (a:Hom X X) (i j:ι) [Decidable (i ∈ s)]:
    T.cell (T.screen s*a) i j=if i ∈ s then T.cell a i j else 0 := by
  rw [cell,← mul_assoc,screen,Finset.mul_sum]
  split
  · rw [Finset.sum_eq_single_of_mem i ‹_› (fun _ _ h => T.ortho.mul (Ne.symm h)),T.ortho.sq]
    rfl
  · rw [Finset.sum_eq_zero,zero_mul,zero_mul]
    intro k hk; exact T.ortho.mul (by rintro rfl; contradiction)

lemma cell_mul_screen (s) (a:Hom X X) (i j:ι) [Decidable (j ∈ s)]:
    T.cell (a*T.screen s) i j=if j ∈ s then T.cell a i j else 0 := by
  rw [cell,← mul_assoc,mul_assoc,screen,Finset.sum_mul]
  split
  · rw [Finset.sum_eq_single_of_mem j ‹_› (fun _ _ h => T.ortho.mul h),T.ortho.sq]
    rfl
  · rw [Finset.sum_eq_zero,mul_zero]
    intro k hk; exact T.ortho.mul (by rintro rfl; contradiction)

lemma keep_mul_screen (R) (a:Hom X X) (s):
    T.keep R (a*T.screen s)=T.keep R a*T.screen s:=
  T.ext fun i j => by
    rw [cell_keep,cell_mul_screen,cell_mul_screen,cell_keep]
    split_ifs <;> rfl

lemma cell_ne_of_screen {i j} (h:T.cell (a*T.screen s) i j ≠ 0):
    j ∈ s ∧ T.cell a i j ≠ 0 := by
  rw [cell_mul_screen] at h
  split at h
  · exact ⟨‹_›,h⟩
  · contradiction

lemma keep_self_screen (h:∀ i j,j ∈ s → T.cell a i j ≠ 0 → R i j):
    T.keep R a*T.screen s=a*T.screen s := by
  rw [← keep_mul_screen]
  exact T.keep_self fun i j hij => (T.cell_ne_of_screen hij).elim (h i j)

lemma keep_restr_mul {κ:Sort*} {f:ι → κ} (a) (h:∀ j k,k ∈ s → T.cell b j k ≠ 0 → f j=f k):
    let R i j:= f i=f j
    T.keep R (a*b)*T.screen s=T.keep R a*b*T.screen s := by
  dsimp only
  rw [← T.keep_mul_screen,mul_assoc,T.keep_mul,T.keep_mul_screen,
    T.keep_self_screen h,mul_assoc]
  intro i j k _ hb
  rw [(T.cell_ne_of_screen hb).elim (h j k),and_iff_left rfl]

lemma cell_diag (hc:∀ i,Commute a (T.e i)) {i j} (h:T.cell a i j ≠ 0): i=j := by
  contrapose! h
  rw [cell,← (hc _).eq,mul_assoc,T.ortho.mul h,mul_zero]

lemma map_screen {s':Finset ι}
    (h:∀ i j,j ∈ s → T.cell a i j ≠ 0 → i ∈ s'):
    a.map (T.screen s).range≤(T.screen s').range := by
  have e: T.screen s'*(a*T.screen s)=a*T.screen s := by
    refine T.ext fun i j => ?_
    rw [cell_screen_mul]
    split
    · rfl
    · exact (not_ne_iff.mp (fun he => ‹¬ _› ((T.cell_ne_of_screen he).elim (h i j)))).symm
  rw [← Hom.map_top,← Hom.mul_map,← e,Hom.mul_map]
  exact Hom.map_le_range ..

lemma screen_mono {s':Finset ι} (h:s ⊆ s'):
    (T.screen s).range≤(T.screen s').range := by
  simpa only [Hom.one_map] using T.map_screen (a:= 1) (fun _ _ hj hij =>
    (T.cell_diag (fun _ => .one_left _) hij).symm ▸ h hj)

lemma len_screen (s): len (T.screen s).range=∑ i ∈ s,len (T.e i).range:=
  T.ortho.len_sum_map (fun _ _ => Hom.Stable.top)
end Tiles

end

namespace Projectors
variable {C:Stage} [C.Full] {X:C.Obj} {ι:Type*} [Fintype ι]
variable {p:ι → Hom X X} (hp:Ortho p) (h1:∑ i,p i=1)

/-- Projector blocks. -/
def blocks (hp:Ortho p) (h1:∑ i,p i=1): Blocks X.Cut ι where
  block i:= (p i).range
  cover:= Ortho.iSup_map h1 fun _ => Hom.Stable.top
  mass:= (hp.len_eq_sum h1 fun _ => Hom.Stable.top).symm

lemma blocks_block (i): (blocks hp h1).block i=(p i).range:= rfl

lemma blocks_inf {i U} (h:(p i).Stable U):
    (blocks hp h1).block i ⊓ U=(p i).map U:=
  (inf_comm ..).trans (Hom.map_eq_inf (hp.sq i) h).symm

lemma apply_of_mem_block {x i} (hx:x ∈ (blocks hp h1).block i)
    (j) [Decidable (j=i)]: p j x=if j=i then x else 0 := by
  obtain ⟨y,rfl⟩:= Hom.mem_range.mp hx
  rw [← Hom.mul_apply]
  split
  · subst j
    rw [hp.sq]
  · rw [hp.mul ‹_›,Hom.zero_apply]

lemma stable_of_le_block {U i} (h:U≤(blocks hp h1).block i) (j):
    (p j).Stable U := by
  classical
  refine Hom.map_le.mpr fun _ hx => ?_
  rw [apply_of_mem_block hp h1 (h hx)]
  split
  · exact hx
  · exact U.zero_mem

lemma blocks_split (U):
    (blocks hp h1).Split U ↔ ∀ i,(p i).Stable U := by
  constructor
  · intro h i
    rw [← h]
    exact Hom.Stable.iSup fun _ => stable_of_le_block hp h1 inf_le_left i
  · intro h
    rw [Blocks.Split,Blocks.glue]
    exact (iSup_congr fun i => blocks_inf hp h1 (h i)).trans (Ortho.iSup_map h1 h)

end Projectors

section
variable {L:Type*} [ValLat L]
lemma gap_add_source (x y z:L): gap (x ⊔ y) z≤gap x z+gap y z := by
  simpa only [sup_idem] using gap_sup_le x y z z

lemma gap_sup_sum [OrderBot L] {ι:Type*} (s:Finset ι) (f:ι → L) (V:L):
    gap (s.sup f) V≤∑ i ∈ s,gap (f i) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gap_of_le bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert,Finset.sum_insert hi]
    exact (gap_add_source ..).trans (add_le_add le_rfl ih)

end
section
variable {L:Type*} [RankLat L]
lemma gap_le_dist (U V:L): gap U V≤dist U V := by
  rw [dist_eq_d1,d1_eq]
  exact le_add_of_nonneg_right (gap_nonneg ..)
end


section
variable {C:Stage} {X:C.Obj}

namespace HomGap
open Stage.Obj.Hom

variable {Y:C.Obj}

lemma gap_add_map (a b:Hom X Y) (U V):
    gap ((a+b).map U) V≤gap (a.map U) V+gap (b.map U) V:=
  (gap_mono_left (add_map_le le_sup_left le_sup_right) _).trans (gap_add_source ..)

lemma gap_sum_map {ι:Type*} (s:Finset ι) (f:ι → Hom X Y) (U V):
    gap ((∑ i ∈ s,f i).map U) V≤∑ i ∈ s,gap ((f i).map U) V:=
  le_trans (gap_mono_left (sum_map_le fun _ hi =>
    Finset.le_sup (f:= fun i => (f i).map U) hi) V) (gap_sup_sum ..)

lemma gap_map_dist [C.Full] (a:Hom X Y) (U V U' V'):
    gap (a.map U) V≤gap (a.map U') V'+dist U U'+dist V V' := by
  linarith only [gap_triangle (a.map U) (a.map U') V,a.gap_map_le_map U U',
    gap_triangle (a.map U') V' V,gap_le_dist U U',gap_le_dist V' V,dist_comm V' V]

lemma len_mul_range_le_left (a b:Hom X X):
    len (a*b).range≤len a.range:=
  len_mono (by rw [← Hom.map_top,mul_map]; exact map_le_range ..)

lemma len_mul_range_le_right (a b:Hom X X):
    len (a*b).range≤len b.range := by
  rw [← Hom.map_top,mul_map,Hom.map_top]; exact a.len_map_le _

lemma Stable.range {a b:Hom X X} (h:Commute a b): a.Stable b.range := by
  rw [← Hom.map_top]; exact Hom.Stable.top.map h.eq
end HomGap

namespace Tiles

variable [C.Full] {ι:Type} [Fintype ι] (T:Tiles X ι)

def blocks:= Projectors.blocks T.ortho T.sum_one

lemma block (i): T.blocks.block i=(T.e i).range:= rfl

lemma split (U): T.blocks.Split U ↔ ∀ i,(T.e i).Stable U:=
  Projectors.blocks_split T.ortho T.sum_one U

lemma map_glue (U:ι → X.Cut) (i:ι):
    (T.e i).map (T.blocks.glue U)=T.blocks.block i ⊓ U i := by
  rw [Hom.map_eq_inf (T.ortho.sq i)
    ((T.split _).mp (T.blocks.split_glue U) i),← block,inf_comm,Blocks.block_inf_glue]

lemma glue_map {U:ι → X.Cut} (h:∀ i,(T.e i).Stable (U i)):
    T.blocks.glue U = ⨆ i,(T.e i).map (U i):=
  iSup_congr fun i => by rw [Hom.map_eq_inf (T.ortho.sq i) (h i),block,inf_comm]

lemma gap_glue (a:Hom X X) (U V:ι → X.Cut):
    gap (a.map (T.blocks.glue U)) (T.blocks.glue V) ≤
      ∑ i,∑ j,gap ((T.cell a i j).map (U j)) (V i) := by
  conv_lhs => rw [← T.sum_cell a]
  refine (HomGap.gap_sum_map ..).trans (Finset.sum_le_sum fun i _ =>
    (HomGap.gap_sum_map ..).trans (Finset.sum_le_sum fun j _ => ?_))
  have h₁: (T.cell a i j).map (T.blocks.glue U)≤(T.cell a i j).map (U j) := by
    have e: T.cell a i j*T.e j=T.cell a i j := by rw [cell,mul_assoc,T.ortho.sq]
    nth_rw 1 [← e]
    rw [Hom.mul_map,map_glue]
    exact Hom.map_mono _ inf_le_right
  have h₂: (T.cell a i j).map (U j)≤T.blocks.block i := by
    rw [cell,mul_assoc,Hom.mul_map]
    exact Hom.map_le_range ..
  refine (gap_mono_left h₁ _).trans ?_
  rw [gap_eq,gap_eq]
  nth_rw 2 [← inf_eq_left.mpr h₂]
  rw [inf_assoc,Blocks.block_inf_glue,← inf_assoc,inf_eq_left.mpr h₂]

lemma map_glue_le {a:Hom X X} {U V:ι → X.Cut}
    (h:∀ i j,(T.cell a i j).map (U j)≤V i):
    a.map (T.blocks.glue U)≤T.blocks.glue V := by
  have g:= T.gap_glue a U V
  apply le_of_gap
  simpa [gap_of_le (h _ _)] using g

variable {κ:Type} [Fintype κ] (T':Tiles X κ)
  (h:∀ i j,Commute (T.e i) (T'.e j))

omit [C.Full] in
def joint (h:∀ i j,Commute (T.e i) (T'.e j)): Tiles X (ι×κ) where
  e x:= T.e x.1*T'.e x.2
  ortho := by
    constructor
    · intro x
      rw [mul_assoc,(h _ _).symm.left_comm,T'.ortho.sq,← mul_assoc,T.ortho.sq]
    · intro x y hxy
      rw [mul_assoc,(h _ _).symm.left_comm,← mul_assoc]
      by_cases hx: x.1=y.1
      · rw [T'.ortho.mul (fun hy => hxy (Prod.ext hx hy)),mul_zero]
      · rw [T.ortho.mul hx,zero_mul]
  sum_one := by simp [Fintype.sum_prod_type,← Finset.mul_sum,T'.sum_one,T.sum_one]
lemma joint_glue {U:ι → X.Cut}
    (h₁:∀ i,(T.e i).Stable (U i)) (h₂:∀ i j,(T'.e j).Stable (U i)):
    (T.joint T' h).blocks.glue (fun x => U x.1)=T.blocks.glue U := by
  rw [(T.joint T' h).glue_map (fun x => (h₁ _).mul (h₂ _ _)),T.glue_map h₁,
    iSup_prod]
  refine iSup_congr fun i => ?_
  change ⨆ j,(T.e i*T'.e j).map (U i)=_
  simp_rw [Hom.mul_map]
  rw [← Hom.map_iSup,Ortho.iSup_map T'.sum_one (h₂ i)]
end Tiles

end

namespace Arch
open FsRebuildFixed.OpExt (rat_qpow)
open OAI.NumberTheory.ShaFiniteness.Arch

lemma pow_zero_ar (D:Script) (q:Nat.Primes): scriptPow D q 0=1:=
  OpAlg.qpow_zero D.n q

lemma pow_add_ar (D:Script) (q:Nat.Primes) (x y:ℝ):
    scriptPow D q (x+y)=scriptPow D q x*scriptPow D q y:=
  OpAlg.qpow_add D.n q x y

lemma rat_pow_ar (D:Script) (q:Nat.Primes) (x:ℝ): (scriptPow D q x).Rat D.n:=
  rat_qpow q x

lemma bijective_of_comp {C:Stage} {V:C.Obj} {f g:Hom V V}
    (hl:g*f=1) (hr:f*g=1): Bijective f:=
  ⟨(show LeftInverse g f from fun x => DFunLike.congr_fun hl x).injective,
   (show RightInverse g f from fun x => DFunLike.congr_fun hr x).surjective⟩

lemma act_pow_bijective {D:Script} {S:SquareFull D} (t:TapeFull S) [t.Register]
    (q:Nat.Primes) (x:ℝ): Bijective (t.act (scriptPow D q x)) := by
  refine bijective_of_comp (g:= t.act (scriptPow D q (-x))) ?_ ?_
  · rw [← t.act_mul (rat_pow_ar ..) (rat_pow_ar ..),← pow_add_ar,neg_add_cancel,
      pow_zero_ar,t.act_one]
  · rw [← t.act_mul (rat_pow_ar ..) (rat_pow_ar ..),← pow_add_ar,add_neg_cancel,
      pow_zero_ar,t.act_one]

variable {D:Script} {S:SquareFull D}

structure Canvas (t:TapeFull S) (n:ℕ) (w:ℝ) where
  q: Nat.Primes
  wide: 0<w
  many: 0<n
  palette: t.Color q (w/n) (4*n)

lemma Canvas.nonempty (t:TapeFull S) [t.Colors] {w n} (hw:0<w) (hn:0<n):
    Nonempty (Canvas t n w):=
  ⟨⟨⟨2,Nat.prime_two⟩,hw,hn,
    (TapeFull.Colors.exists_color (t:= t) _ (by positivity) (by positivity)).some⟩⟩

namespace Canvas

variable {n:ℕ} {w:ℝ} {t:TapeFull S} (c:Canvas t n w)
    {i j:Stripe n} {f g:D.R}

/-- Width of p ticks. -/
def span (_c:Canvas t n w) (p:ℕ):= p*(w/n)

@[simp] lemma span_zero: c.span 0=0 := by simp [span]

lemma span_nonneg (p): 0≤c.span p := by
  have:= c.wide; unfold span; positivity

lemma span_add (p r): c.span (p+r)=c.span p+c.span r := by simp [span,add_mul]

@[simp] lemma span_full: c.span n=w:=
  mul_div_cancel₀ _ (by exact_mod_cast c.many.ne')

lemma span_le {p} (hp:p≤n): c.span p≤w := by
  apply le_trans _ c.span_full.le
  have:= c.wide; unfold span; gcongr

def tiles: Tiles t.Reg (Stripe n) where
  e:= c.palette.proj
  ortho:= ⟨fun i => by simp [c.palette.ortho],fun h => by simp [c.palette.ortho,h]⟩
  sum_one:= c.palette.sum

def compress:= c.tiles.keep (fun i j => i.stripe=j.stripe)

lemma speed {p} (hf:f.Good D.n) (hc:f.cost D.n≤c.span p)
    (h:c.tiles.cell (t.act f) i j ≠ 0):
    ∃ a≤p,j.walk a=i := by
  by_contra! hn
  exact h (c.palette.speed hf hc j i fun a ha e => hn a ha (Fin.ext e.symm))

variable [t.Register]

lemma shift (i:Stripe n) (p):
    t.act (scriptPow D c.q (c.span p))*c.tiles.e i =
      c.tiles.e (i.walk p)*t.act (scriptPow D c.q (c.span p)) := by
  induction p with
  | zero => rw [Stripe.walk_zero,span_zero,pow_zero_ar,t.act_one,one_mul,mul_one]
  | succ p ih =>
    have e:
        t.act (scriptPow D c.q (c.span 1))*c.tiles.e (i.walk p) =
          c.tiles.e (i.walk (p+1))*t.act (scriptPow D c.q (c.span 1)) := by
      rw [Stripe.walk_add,show c.span 1=w/n by simp [span]]
      exact c.palette.shift _ _ rfl
    rw [c.span_add,add_comm (c.span p),pow_add_ar,t.act_mul (rat_pow_ar D ..) (rat_pow_ar D ..),
      mul_assoc,ih,← mul_assoc,e,mul_assoc]

lemma shift_ne (hf:f.Rat D.n) (p) (h:c.tiles.cell (t.act f) i j ≠ 0):
    c.tiles.cell (t.act (scriptPow D c.q (c.span p)*f)) (i.walk p) j ≠ 0 := by
  rw [Tiles.cell,t.act_mul (rat_pow_ar D ..) hf,← mul_assoc,← c.shift,
    mul_assoc _ _ (t.act f),mul_assoc]
  intro he
  apply h
  have hi:= (act_pow_bijective t c.q (c.span p)).1
  apply Hom.ext
  intro x
  apply hi
  rw [Tiles.cell,← Hom.mul_apply,he,Hom.zero_apply,map_zero]

lemma recedes {p k} (hk:k≤p) (hf:f.Rat D.n)
    (hg:(scriptPow D c.q (c.span p)*f).Good D.n)
    (hc:(scriptPow D c.q (c.span p)*f).cost D.n≤c.span k)
    (h:c.tiles.cell (t.act f) i j ≠ 0):
    ∃ d,p-k≤d ∧ d≤p ∧ i.walk d=j := by
  obtain ⟨a,ha,e⟩:= c.speed hg hc (c.shift_ne hf p h)
  refine ⟨p-a,by omega,by omega,Stripe.walk_cancel (d:= a) ?_⟩
  rw [← Stripe.walk_add,Nat.sub_add_cancel (ha.trans hk),e]

end Canvas
end Arch
end ShaAvActivationPrimer

namespace ShaAvImpossibleV1.TapeFull
section
section
variable {D:Script} {S:SquareFull D} (t:TapeFull S) [t.Register]
variable {f g:D.R}

lemma act_zero: t.act 0=0 := by
  have h:= t.act_add (f:= 0) (g:= 0) OpAlg.rat_zero OpAlg.rat_zero
  rw [zero_add] at h
  exact add_left_cancel (show t.act 0+t.act 0=t.act 0+0 by rw [← h,add_zero])

lemma act_neg (hf:f.Rat D.n): t.act (-f) = -t.act f := by
  rw [eq_neg_iff_add_eq_zero,← t.act_add (OpAlg.Rat.neg hf) hf,neg_add_cancel,t.act_zero]

lemma act_sub (hf:f.Rat D.n) (hg:g.Rat D.n): t.act (f-g)=t.act f - t.act g := by
  rw [sub_eq_add_neg,t.act_add hf (OpAlg.Rat.neg hg),t.act_neg hg,sub_eq_add_neg]

lemma act_commute (hf:f.Rat D.n) (hg:g.Rat D.n) (h:Commute f g):
    Commute (t.act f) (t.act g) := by
  rw [Commute,SemiconjBy,← t.act_mul hf hg,← t.act_mul hg hf,h.eq]

lemma len_act_range (hf:f.Rat D.n) (hp:f.Pure): len (t.act f).range=f.rank:=
  Register.len_act_range hf hp

lemma act_pure_bijective (hf:f.Rat D.n) (hp:f.Pure) (hu:IsUnit f):
    Bijective (t.act f) := by
  have r:= OpAlg.pure_rank_mul_le_right (OpAlg.pure_inverse hp) hp
  rw [Ring.inverse_mul_cancel _ hu,← t.len_act_range OpAlg.rat_one OpAlg.pure_one,
    ← t.len_act_range hf hp,t.act_one,← Hom.map_top,Hom.one_map] at r
  have e:= eq_of_len_eq (le_top (a:= (t.act f).range)) (le_antisymm (len_mono le_top) r)
  refine ⟨Hom.ker_eq_bot.mp ?_,Hom.range_eq_top.mp e⟩
  have k:= (t.act f).rank ⊤
  rw [Hom.map_top,e,top_inf_eq,add_eq_left] at k
  exact (eq_of_len_eq bot_le (by rw [len_bot,k])).symm

lemma act_twoWay (hf:TwoWay D.n f): Bijective (t.act f) := by
  refine Arch.bijective_of_comp (g:= t.act (Ring.inverse f)) ?_ ?_
  · rw [← t.act_mul hf.2.2 hf.2.1,Ring.inverse_mul_cancel _ hf.1,t.act_one]
  · rw [← t.act_mul hf.2.1 hf.2.2,Ring.mul_inverse_cancel _ hf.1,t.act_one]

lemma act_eligible {safe:Subgroup Gate} (hf:Eligible D.n safe f): Bijective (t.act f) := by
  obtain ⟨L,M,R,hL,hR,hM,hP,hU,rfl⟩:= hf.factor
  rw [t.act_mul (OpAlg.Rat.mul hL.2.1 hM) hR.2.1,t.act_mul hL.2.1 hM]
  exact ((t.act_twoWay hL).comp (t.act_pure_bijective hM hP hU)).comp (t.act_twoWay hR)

end

section

variable {D:Script} {S:SquareFull D} {t:TapeFull S}
    {f f':D.R} {I I':Set ℕ} {X Y:t.Cut}

namespace Auto

lemma rat (h:t.Auto I f): f.Rat D.n:= OpAlg.Good.rat h.good

lemma mono (h:t.Auto I f) (k:I ⊆ I'): t.Auto I' f:=
  ⟨h.good,OpAlg.supported_mono h.supp (fun _ hg => Based.mono hg k),h.bij⟩

lemma pure (hf:f.Good D.n) (hp:f.Pure) (hb:Bijective (t.act f)):
    t.Auto I f:=
  ⟨hf,OpAlg.supported_mono hp (Set.singleton_subset_iff.mpr (Based.id _)),hb⟩

variable [t.Register]

lemma of_pure (hf:f.Good D.n) (hp:f.Pure) (hu:IsUnit f):
    t.Auto I f:=
  pure hf hp (t.act_pure_bijective (OpAlg.Good.rat hf) hp hu)

lemma one: t.Auto I 1:= of_pure OpAlg.good_one OpAlg.pure_one isUnit_one

lemma gate {g:Gate} (hg:Based g I): t.Auto I (Op.gate g):=
  ⟨OpAlg.good_gate _,OpAlg.supported_mono (OpAlg.supported_gate _)
    (Set.singleton_subset_iff.mpr hg),t.act_gate_bijective _⟩

lemma mul (h:t.Auto I f) (k:t.Auto I f'): t.Auto I (f*f') := by
  refine ⟨OpAlg.Good.mul h.good k.good,OpAlg.supported_mono (OpAlg.supported_mul h.supp k.supp) ?_,?_⟩
  · rintro _ ⟨a,hg,b,hg',rfl⟩
    change Based (a.perm ∘ b.perm) I
    exact Based.comp hg hg'
  · rw [t.act_mul h.rat k.rat]
    exact h.bij.comp k.bij
end Auto

variable [FlagTheory.{1}] {m:Meter (F t.Cut)} {x:F t.Cut}

lemma Recipe.mono (h:t.Recipe m I X) (k:I ⊆ I'): t.Recipe m I' X := by
  induction h with
  | bot => exact .bot
  | top => exact .top
  | ray hz r => exact .ray ⟨hz.gate.mono k,hz.support.trans k⟩ r
  | proj hf hp hi => exact .proj hf hp hi
  | map hf _ ih => exact .map (hf.mono k) ih
  | sup _ _ h₁ h₂ => exact .sup h₁ h₂
  | inf _ _ h₁ h₂ => exact .inf h₁ h₂

lemma Recipe.ch (h:m.Ch I x) (r:ℝ): t.Recipe m I (cut x r) := by
  obtain ⟨z,hz,rfl⟩:= h
  exact .ray hz r

variable [t.Register] (hm:t.Calibrated m)
include hm

namespace Calibrated

lemma act (g:Gate) (x:F t.Cut): m.act g x=warp (t.act (Op.gate g)) x := by
  apply cut_ext'
  intro r
  rw [cut_warp_of_bijective _ _ (t.act_gate_bijective _),Meter.act,gateAct_cut',hm.action]
  rfl

lemma cut_act (g:Gate) (x:F t.Cut) (r:ℝ):
    cut (m.act g x) r=(t.act (Op.gate g)).map (cut x r) := by
  rw [hm.act,cut_warp_of_bijective _ _ (t.act_gate_bijective _)]

lemma stable_gate_of_act {g:Gate} (h:m.act g x=x) (r):
    t.Stable (Op.gate g) (cut x r) := by
  rw [Stable,← hm.cut_act,h]
end Calibrated
end
end

section

lemma len_top {D:Script} {S:SquareFull D} (t:TapeFull S) [t.Register]:
    len (⊤: t.Cut)=1:= t.total_cut

end
end ShaAvImpossibleV1.TapeFull

namespace ShaAvActivationPrimer.Arch.Canvas
open OAI.NumberTheory.ShaFiniteness.Arch

variable {D:Script} {S:SquareFull D} {n:ℕ} {w:ℝ} {t:TapeFull S}
    (c:Canvas t n w)
    {p q m:ℕ} {f:D.R}

def retreat (p:ℕ):= scriptPow D c.q (-(c.span p))

lemma retreat_rat (p): (c.retreat p).Rat D.n:= rat_pow_ar D ..

lemma retreat_pure (p): (c.retreat p).Pure:= OpAlg.pure_scalar _

lemma retreat_add (p q): c.retreat (p+q)=c.retreat p*c.retreat q := by
  rw [retreat,span_add,neg_add,pow_add_ar]
  rfl

/-- Powers of the one-step truncated retreat. -/
def back (p:ℕ):= (c.compress (t.act (c.retreat 1))) ^ p

def front (m p:ℕ):= (c.tiles.screen (Stripe.low n (n-m+p))).range

def taper (m p:ℕ) (X:t.Cut):=
  c.front m p ⊓ (c.back p).comap X

lemma len_screen (s): len (c.tiles.screen s).range=s.card/(4*n: ℝ) := by
  have e (i): len (c.tiles.e i).range=1/((4*n: ℕ): ℝ):= c.palette.rank i
  simp [Tiles.len_screen,e,div_eq_mul_inv]

lemma len_front (hm:m≤n) (hp:p ≤ m):
    len (c.front m p)=1 - (m-p: ℝ)/n := by
  rw [front,c.len_screen,Stripe.card_low (by omega)]
  have:= c.many
  push_cast [hm]
  field_simp
  ring

variable [t.Register] {X Y:t.Cut}

lemma retreat_cell {i j:Stripe n}
    (h:c.tiles.cell (t.act (c.retreat p)) i j ≠ 0): i.walk p=j := by
  have e:= c.shift_ne (c.retreat_rat p) p h
  rw [retreat,← pow_add_ar,add_neg_cancel,pow_zero_ar,t.act_one] at e
  exact c.tiles.cell_diag (fun _ => .one_left _) e

lemma back_zero: c.back 0=1:= pow_zero _

lemma back_add (p q): c.back (p+q)=c.back p*c.back q:= pow_add _ _ _

lemma back_eq (hp:p≤n):
    c.back p=c.compress (t.act (c.retreat p)) := by
  induction p with
  | zero =>
    rw [back_zero,retreat,span_zero,neg_zero,pow_zero_ar,t.act_one]
    exact (c.tiles.keep_self (fun i j h => congrArg Stripe.stripe
      (c.tiles.cell_diag (fun _ => .one_left _) h))).symm
  | succ p ih =>
    rw [back_add,ih (by omega),show c.back 1=c.compress (t.act (c.retreat 1)) from pow_one _,
      retreat_add,t.act_mul (c.retreat_rat _) (c.retreat_rat _)]
    symm
    refine c.tiles.keep_mul fun i j k hij hjk => ?_
    exact Stripe.together (show p≤n by omega) c.many (c.retreat_cell hij) (c.retreat_cell hjk)

lemma commute_back (hp:p≤n) (hf:f.Good D.n) (hc:f.cost D.n≤0):
    Commute (t.act f) (c.back p) := by
  rw [back_eq _ hp]
  exact c.tiles.commute_keep (fun i => c.palette.commute i hf hc)
    (t.act_commute (OpAlg.Good.rat hf) (c.retreat_rat p) (OpAlg.qpow_commute ..).symm) _

lemma ker_back (hp:p≤n): len (c.back p).ker≤(p:ℝ)/n := by
  let s:= (Stripe.low n p)ᶜ
  have hs: len (c.tiles.screen s).range=1 - (p:ℝ)/n := by
    rw [c.len_screen,Finset.card_compl,Stripe.card_low hp,Fintype.card_fin]
    push_cast [show 4*p≤4*n by omega]
    have:= c.many
    field_simp
  have e: c.back p*c.tiles.screen s=t.act (c.retreat p)*c.tiles.screen s := by
    rw [c.back_eq hp]
    refine c.tiles.keep_self_screen fun i j hj h => ?_
    have ht:= c.shift_ne (c.retreat_rat p) p h
    rw [retreat,← pow_add_ar,add_neg_cancel,pow_zero_ar,t.act_one] at ht
    exact Stripe.backward (c.tiles.cell_diag (fun _ => .one_left _) ht)
      (by simpa [s,Stripe.mem_low] using hj)
  have h:= len_mono ((c.back p).map_mono (le_top (a:= (c.tiles.screen s).range)))
  rw [← Hom.map_top (c.tiles.screen s),← Hom.mul_map,e,Hom.mul_map,
    Hom.map_top (c.tiles.screen s),
    retreat,Hom.len_map_of_injective (act_pow_bijective t c.q (-(c.span p))).1,hs] at h
  have ht:= (c.back p).rank ⊤
  rw [t.len_top,top_inf_eq] at ht
  linarith only [h,ht]

lemma dist_taper (hm:m≤n) (hp:p ≤ m) (hx:(c.back p).Stable X):
    dist (c.taper m p X) X≤(m:ℝ)/n := by
  have hk:= ((c.back p).gc ..).mp hx
  rw [dist_eq_d1,d1,taper]
  nth_rw 1 [show (m:ℝ)/n=(p:ℝ)/n+(m-p: ℝ)/n by ring]
  apply add_le_add
  · refine (gap_mono_left inf_le_right _).trans (le_trans ?_ (c.ker_back (hp.trans hm)))
    have h:= (c.back p).rank ((c.back p).comap X)
    rw [inf_eq_right.mpr (show (c.back p).ker≤(c.back p).comap X from (c.back p).comap_mono bot_le),Hom.map_comap] at h
    rw [gap_of_ge hk,← h,add_sub_right_comm]
    exact add_le_of_nonpos_left (sub_nonpos.mpr (len_mono inf_le_right))
  · simpa [gap_of_ge le_top,t.len_top,c.len_front hm hp,gap_of_le hk] using
      gap_inf_le ⊤ X (c.front m p) ((c.back p).comap X)

omit [t.Register] in
lemma stable_front (hf:f.Good D.n) (hc:f.cost D.n≤0) (m p):
    (t.act f).Stable (c.front m p):=
  c.tiles.map_screen fun i j hj h => by
    rw [c.tiles.cell_diag (fun i => c.palette.commute i hf hc) h]; exact hj

lemma stable_taper (hf:f.Good D.n) (hc:f.cost D.n≤0) (hp:p≤n)
    (hx:(t.act f).Stable X): (t.act f).Stable (c.taper m p X):=
  (c.stable_front hf hc m p).inf (hx.comap (c.commute_back hp hf hc).eq)


lemma map_taper (hf:f.Good D.n) (hc:f.cost D.n≤0) (hi:Function.Bijective (t.act f))
    (hp:p≤n) (X:t.Cut):
    (t.act f).map (c.taper m p X)=c.taper m p ((t.act f).map X) := by
  have he:= eq_of_len_eq (c.stable_front hf hc m p)
    (Hom.len_map_of_injective hi.1 (c.front m p))
  have hc' (x): t.act f (c.back p x)=c.back p (t.act f x):=
    DFunLike.congr_fun (c.commute_back hp hf hc).eq x
  apply Cut.ext
  intro x
  obtain ⟨y,rfl⟩:= hi.2 x
  have hy (U:t.Cut) (z): t.act f z ∈ (t.act f).map U ↔ z ∈ U := by
    rw [Hom.mem_map]
    exact ⟨fun ⟨v,hv,e⟩ => hi.1 e ▸ hv,fun hz => ⟨_,hz,rfl⟩⟩
  have hy': t.act f y ∈ c.front m p ↔ y ∈ c.front m p := by
    simpa only [he] using hy (c.front m p) y
  rw [hy,taper,taper,Cut.mem_inf,Cut.mem_inf,hy',Hom.mem_comap,Hom.mem_comap,← hc',hy]

lemma taper_mono (hxy:X≤Y) (hp:p≤q)
    (hy:(c.back (q-p)).Stable Y):
    c.taper m p X≤c.taper m q Y := by
  apply inf_le_inf
  · exact c.tiles.screen_mono (fun _ hi =>
      Stripe.mem_low.mpr ((Stripe.mem_low.mp hi).trans_le (by omega)))
  · rw [← Nat.sub_add_cancel hp,c.back_add,Hom.mul_comap]
    exact Hom.comap_mono _ (hxy.trans ((Hom.gc ..).mp hy))

lemma gap_taper (hm:m≤n) (hp:p≤q) (hq:q ≤ m)
    (hf:f.Good D.n) (hu:f.Pure) (hc:f.cost D.n≤c.span (q-p)) (X Y:t.Cut):
    gap ((t.act f).map (c.taper m p X)) (c.taper m q Y) ≤
      gap ((c.compress (t.act (c.retreat (q-p)*f))).map X) Y := by
  let L (k:ℕ):= Stripe.low n (n-m+k)
  have hcell (i j) (hj:j ∈ L p) (h:c.tiles.cell (t.act f) i j ≠ 0):
      i.stripe=j.stripe ∧ i ∈ L q := by
    obtain ⟨a,ha,e⟩:= c.speed hf hc h
    have hj':= Stripe.mem_low.mp hj
    obtain ⟨he,hk⟩:= Stripe.forward e (by omega)
    exact ⟨he.symm,Stripe.mem_low.mpr (by omega)⟩
  have hle: (t.act f).map (c.taper m p X)≤c.front m q:=
    ((t.act f).map_mono inf_le_left).trans
      (c.tiles.map_screen fun i j hj h => (hcell i j hj h).2)
  nth_rw 2 [taper]
  rw [gap_eq,← inf_assoc,inf_eq_left.mpr hle,← gap_eq,← Hom.gap_map,
    ← Hom.mul_map]
  refine gap_mono_left ?_ _
  let B:= c.compress (t.act (c.retreat (q-p)*f))
  have hb: B*c.back p=c.compress (t.act (c.retreat q)*t.act f) := by
    have hc': Commute (c.retreat p) f:= OpAlg.qpow_commute ..
    have hp':= show p≤n by omega
    have hq':= show q-p≤n by omega
    have hrat:= OpAlg.Rat.mul (c.retreat_rat (q-p)) (OpAlg.Good.rat hf)
    have hz: scriptPow D c.q (c.span (q-p))*(c.retreat (q-p)*f)=f := by
      rw [← mul_assoc,retreat,← pow_add_ar,add_neg_cancel,pow_zero_ar,one_mul]
    have hmul: (c.retreat (q-p)*f)*c.retreat p=c.retreat q*f := by
      rw [mul_assoc,hc'.symm.eq,← mul_assoc,← retreat_add,Nat.sub_add_cancel hp]
    rw [← t.act_mul (c.retreat_rat q) (OpAlg.Good.rat hf),← hmul,
      t.act_mul hrat (c.retreat_rat _),c.back_eq hp']
    symm
    refine c.tiles.keep_mul fun i j k hij hjk => ?_
    obtain ⟨d,_,hd,e⟩:= c.recedes (k:=q-p) (p:=q-p) le_rfl hrat
      (by rwa [hz]) (by rwa [hz]) hij
    exact Stripe.together (hd.trans hq') hp' e (c.retreat_cell hjk)
  have he: B*c.back p*c.tiles.screen (L p) =
      c.back q*t.act f*c.tiles.screen (L p) := by
    rw [hb,c.back_eq (hq.trans hm)]
    exact c.tiles.keep_restr_mul _ fun i j hj h => (hcell i j hj h).1
  refine Hom.map_le.mpr fun x hx => ?_
  obtain ⟨y,hy⟩:= Hom.mem_range.mp hx.1
  rw [← hy,← Hom.mul_apply,← he,Hom.mul_apply,hy,Hom.mul_apply]
  exact Hom.map_mem B hx.2
end ShaAvActivationPrimer.Arch.Canvas

/- Scalar specialization of Arch.Paint, Fill and Ticket.
   The prism only needs diagonal matrices. The bounds below use the
   representative calculus of ShaAvJetsComplete M09d and M10b. -/
namespace ShaAvActivationPrimer.Arch.Paint
open ShaAvArenaV2.NSA
open ShaAvArenaV2.NSA.GermKit hiding G
open ShaAvArenaV2.Growth
open ShaAvArenaV2.ShelfModel
open ShaAvArenaV2.Pas
open NumberField Classical

private lemma round_exists (K:Type) [Field K] [NumberField K] [IsTotallyComplex K]:
    ∃ b,∀ z: InfinitePlace K → ℂ,
      ∃ a: K,IsIntegral ℤ a ∧ ∀ v,‖z v - v.embedding a‖≤Real.exp b := by
  classical
  let B:= mixedEmbedding.latticeBasis K
  refine ⟨∑ i,‖B i‖,fun z => ?_⟩
  let x: mixedEmbedding.mixedSpace K:= (0,fun v => z v.val)
  obtain ⟨a,ha⟩:= (mixedEmbedding.mem_span_latticeBasis K).mp (ZSpan.floor B x).property
  refine ⟨a,a.property,fun v => ?_⟩
  change mixedEmbedding K a=(ZSpan.floor B x).val at ha
  have h:= ZSpan.norm_fract_le B x
  rw [ZSpan.fract_apply,← ha] at h
  refine LE.le.trans ?_ (h.trans (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one)))
  refine le_trans ?_ (norm_snd_le _)
  exact norm_le_pi_norm (x - mixedEmbedding K a).2 ⟨v,IsTotallyComplex.isComplex v⟩

private lemma hasSt_of_div_much {x y:Hy ℝ} (h:Much 2 x y): HasSt (x/y) 0 := by
  change Much 2 (x/y - std 0) 1
  rw [std_zero,sub_zero]
  intro ⟨m,hm⟩
  apply h
  refine ⟨m,?_⟩
  have hy_abs: 0 ≤ |y|:= abs_nonneg y
  rcases eq_or_lt_of_le hy_abs with hy0 | hyp
  · rw [← hy0]
    exact mul_nonneg (pow_nonneg (by linarith [le_max_left (2:Hy ℝ) |(2:Hy ℝ)|]) m) (abs_nonneg x)
  · rw [abs_div,abs_one] at hm
    have hmul:= mul_le_mul_of_nonneg_right hm hyp.le
    calc |y| = 1 * |y|:= (one_mul _).symm
      _ ≤ max 2 |(2:Hy ℝ)| ^ m*(|x| / |y|) * |y|:= hmul
      _=max 2 |(2:Hy ℝ)| ^ m * |x| := by
        rw [mul_assoc,div_mul_cancel₀ _ hyp.ne']

private lemma much_std_of_much_one {y:Hy ℝ} (h:Much 2 (1:Hy ℝ) y) (c:ℝ):
    Much 2 (std c) y := by
  intro ⟨m,hm⟩
  apply h
  let k: ℕ:= ⌈|c|⌉₊ + 1
  have hcle: |std c| ≤ (2:Hy ℝ) ^ k := by
    have: |c| ≤ (2:ℝ) ^ k := by
      have h1: |c| ≤ (k:ℝ):= (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have h2: (k:ℝ)≤(2:ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n:= k)).le
      exact h1.trans h2
    rw [← std_abs,← std_two,← std_pow]
    exact std_strictMono.monotone this
  refine ⟨m+k,?_⟩
  have h2: max 2 |(2:Hy ℝ)| = (2:Hy ℝ) := by
    have hpos: (0:Hy ℝ)≤2 := by exact_mod_cast (show (0:ℝ)≤2 by norm_num)
    rw [abs_of_nonneg hpos,max_eq_right (le_refl _)]
  rw [h2] at hm ⊢
  rw [abs_one,mul_one,pow_add]
  exact hm.trans (mul_le_mul_of_nonneg_left hcle (pow_nonneg (by
    exact_mod_cast (show (0:ℝ)≤2 by norm_num)) _))


variable {D:Script}

private lemma scalar_good {j:ShelfModel.Stage} {x:Sample → D.K} {y:Sample → ℝ}
    {c:ℝ} (hc:0≤c) (h:HasSt (germ j y/hnatToReal D.n) c)
    (hi:∀ᶠ k in base j,IsIntegral ℤ (x k))
    (hb:∀ᶠ k in base j,∀ v: InfinitePlace D.K,‖v.embedding (x k)‖≤Real.exp (y k)):
    (Op.scalar (germ j x): D.R).Good D.n ∧
    (Op.scalar (germ j x): D.R).cost D.n≤c := by
  obtain ⟨j0,α0,_,dS0,_,hS0,_,hdS0,_⟩:= op_repr1 (0:D.R)
  let jj:= j0.joint j
  let r0:= Reidx.grow (ShelfModel.Stage.le_joint_left j0 j)
  let r:= Reidx.grow (ShelfModel.Stage.le_joint_right j0 j)
  have hSt: D.S.token=GermKit.g jj (fun k => α0 (r0 k)):=
    hS0.trans (g_reidx r0 α0).symm
  have hdS: payload (inferInstance:HIdx D.S).idxDec=pay jj (fun k => dS0 (r0 k)):=
    hdS0.trans (pay_reidx r0 dS0).symm
  have hX: germEquiv D.K (germ j x)=GermKit.g jj (fun k => x (r k)) := by
    rw [← germ_reidx r x]; simp [germ]; rfl
  refine OpAlg.Bdd.good ?_ (OpAlg.finiteSupport_of_pure (OpAlg.pure_scalar _)) ?_ h hc
  · refine (OpAlg.bdd_iff_pay hSt (OpExt.scalar_pay hSt hdS hX)
      (germ_reidx r y).symm).mpr ?_
    refine ((eventually_reidx_iff r _).mpr hb).mono fun k hk i i' g₀ v => ?_
    letI:= dS0 (r0 k)
    rw [Matrix.diagonal_apply]
    split_ifs
    · rw [MonoidAlgebra.coeff_single,Finsupp.single_apply]
      split_ifs
      · simpa [InfinitePlace.norm_embedding_eq] using hk (InfinitePlace.mk v)
      · simp [Real.exp_nonneg]
    · simp [Real.exp_nonneg]
  · refine (OpExt.integral_iff_pay hSt (OpExt.scalar_pay hSt hdS hX)).mpr ?_
    refine ((eventually_reidx_iff r _).mpr hi).mono fun k hk i i' g₀ => ?_
    letI:= dS0 (r0 k)
    rw [Matrix.diagonal_apply]
    split_ifs
    · rw [MonoidAlgebra.coeff_single,Finsupp.single_apply]
      split_ifs <;> [exact hk; exact isIntegral_zero]
    · simp [isIntegral_zero]

private lemma scalar_bound {j:ShelfModel.Stage} {x:Sample → D.K} {y:Sample → ℝ}
    {c:ℝ} (hc:0≤c) (h:HasSt (germ j y/hnatToReal D.n) c)
    (hi:∀ᶠ k in base j,IsIntegral ℤ (x k))
    (B:ℝ)
    (hb:∀ᶠ k in base j,∀ v: InfinitePlace D.K,‖v.embedding (x k)‖≤Real.exp (y k)*B):
    (Op.scalar (germ j x): D.R).Good D.n ∧
    (Op.scalar (germ j x): D.R).cost D.n≤c := by
  refine scalar_good (D:=D) (y:=fun k => y k+B) hc ?_ hi ?_
  · rw [← germ_add,germ_const,add_div]
    have hb':= hasSt_of_div_much (much_std_of_much_one (Fits.large (S:=D.S) (n:=D.n)) B)
    simpa using HasSt.add h hb'
  · exact hb.mono fun k hk v => (hk v).trans (by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right zero_le_one)
        (Real.add_one_le_exp B)) (Real.exp_nonneg _))

private lemma sum_germ {K:Type} [Field K] {ι:Type} (s:Finset ι)
    (j:ShelfModel.Stage) (x:ι → Sample → K):
    ∑ i ∈ s,germ j (x i)=germ j (fun k => ∑ i ∈ s,x i k) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (germ_const j 0).symm
  | insert i s hi ih => simp only [Finset.sum_insert hi,ih,germ_add]


private lemma power_data (D:Script) (q:Nat.Primes) {w:ℝ} (hw:0<w):
    ∃ (j:ShelfModel.Stage) (Q:Sample → D.K) (y:Sample → ℝ),
      Op.qScalar D.n q w=germ j Q ∧
      HasSt (germ j y/hnatToReal D.n) w ∧
      (∀ᶠ k in base j,IsIntegral ℤ (Q k)) ∧
      (∀ᶠ k in base j,1≤Real.exp (y k)) ∧
      ∀ k (v:InfinitePlace D.K),‖v.embedding (Q k)‖=Real.exp (y k) := by
  have hn:= Fits.large (S:=D.S) (n:=D.n)
  obtain ⟨j,x,y,hx,hy,ha⟩:= OpAlg.qScalar_arch_germ (K:=D.K) D.n q w
  obtain ⟨l,z,hz,hi⟩:= OpAlg.qScalar_hIntegral (K:=D.K) hn q hw.le
  let r:= Reidx.grow (ShelfModel.Stage.le_joint_left j l)
  let r':= Reidx.grow (ShelfModel.Stage.le_joint_right j l)
  have eq: germ r.stage (fun k => x (r k))=germ r.stage (fun k => z (r' k)):=
    (germ_reidx r x).trans ((hx.symm.trans hz).trans (germ_reidx r' z).symm)
  have st:= OpAlg.qLog_hasSt hn q w
  have hpos: 0<OpAlg.qLog D.n q w:=
    (div_pos_iff_of_pos_right (cast_pos hn)).mp (Conjectures.Bsd.FsRebuildFixed.OpExt.hasSt_strict_lt
      Conjectures.Bsd.FsRebuildFixed.OpExt.hasSt_zero st hw)
  rw [hy] at st hpos
  refine ⟨j,x,y,hx,st,?_,?_,fun k v => ha k v.embedding⟩
  · rw [← eventually_reidx_iff r]
    exact ((germ_eq_iff.mp eq).and ((eventually_reidx_iff r' _).mpr hi)).mono
      fun k hk => hk.1.symm ▸ hk.2
  · have e: germ j (fun _ => (0:ℝ))≤germ j y:=
      (germ_const j 0).trans_le hpos.le
    exact (germ_le_iff.mp e).mono fun _ h => Real.one_le_exp h


/-- A common denominator for all the place projectors. -/
structure Partition (D:Script) (q:Nat.Primes) (w:ℝ) where
  a: InfinitePlace D.K → Hy D.K
  backing: ∃ (j:ShelfModel.Stage) (Q:Sample → D.K) (y:Sample → ℝ)
      (x:InfinitePlace D.K → Sample → D.K) (b:ℝ),
    Op.qScalar D.n q w=germ j Q ∧ HasSt (germ j y/hnatToReal D.n) w ∧
    (∀ v,a v=germ j (x v)) ∧
    (∀ᶠ k in base j,IsIntegral ℤ (Q k) ∧ 1≤Real.exp (y k)) ∧
    (∀ k (v:InfinitePlace D.K),‖v.embedding (Q k)‖=Real.exp (y k)) ∧
    (∀ i k,IsIntegral ℤ (x i k)) ∧
    ∀ i k (v:InfinitePlace D.K),‖(if i=v then v.embedding (Q k) else 0) -
      v.embedding (x i k)‖≤Real.exp b
  good (i): (Op.scalar (a i): D.R).Good D.n
  cost (i): (Op.scalar (a i): D.R).cost D.n≤w
  cross {i l}: i ≠ l → ((Op.scalar (a i): D.R)*Op.scalar (a l)).Good D.n ∧
    ((Op.scalar (a i): D.R)*Op.scalar (a l)).cost D.n≤w
  total: ((∑ i,(Op.scalar (a i): D.R)) - scriptPow D q w).Good D.n ∧
    ((∑ i,(Op.scalar (a i): D.R)) - scriptPow D q w).cost D.n≤0

lemma fill (D:Script) [IsTotallyComplex D.K] (q:Nat.Primes) {w:ℝ} (hw:0<w):
    Nonempty (Partition D q w) := by
  obtain ⟨j,Q,y,hq,st,hi,hl,ha⟩:= power_data D q hw
  obtain ⟨b,hb⟩:= round_exists D.K
  let B:= Real.exp b
  have hB: 0≤B:= Real.exp_nonneg b
  choose a hai hε using fun (i:InfinitePlace D.K) k =>
    hb (fun v => if i=v then v.embedding (Q k) else 0)
  have off (i k) (v:InfinitePlace D.K) (e:i ≠ v): ‖v.embedding (a i k)‖≤B := by
    simpa only [if_neg e,zero_sub,norm_neg] using hε i k v
  have bound (i k) (hk:1≤Real.exp (y k)) (v:InfinitePlace D.K):
      ‖v.embedding (a i k)‖≤Real.exp (y k)*(1+B) := by
    rw [mul_add,mul_one]
    have hb': B≤Real.exp (y k)*B:= le_mul_of_one_le_left hB hk
    by_cases e: i=v
    · have h:= hε i k v
      rw [if_pos e] at h
      have hnorm: ‖v.embedding (a i k)‖≤‖v.embedding (Q k)‖ +
          ‖v.embedding (Q k) - v.embedding (a i k)‖ := by
        simpa only [sub_sub_cancel] using
          norm_sub_le (v.embedding (Q k)) (v.embedding (Q k) - v.embedding (a i k))
      rw [ha k v] at hnorm
      exact hnorm.trans (add_le_add le_rfl (h.trans hb'))
    · exact (off _ _ _ e).trans (hb'.trans (le_add_of_nonneg_left (Real.exp_nonneg _)))
  have main (i):= scalar_bound (D:=D) (x:=a i) hw.le st
    (.of_forall (hai i)) (1+B) (hl.mono fun k hk => bound i k hk)
  refine ⟨⟨fun i => germ j (a i),⟨j,Q,y,a,b,hq,st,fun _ => rfl,hi.and hl,ha,hai,hε⟩,
    fun i => (main i).1,fun i => (main i).2,?_,?_⟩⟩
  · intro i l hil
    rw [← OpAlg.scalar_mul,germ_mul]
    refine scalar_bound (D:=D) hw.le st
      (.of_forall fun k => (hai i k).mul (hai l k)) ((1+B)*B) ?_
    refine hl.mono fun k hk v => ?_
    rw [map_mul,norm_mul,← mul_assoc]
    by_cases e: l=v
    · rw [mul_comm]
      exact mul_le_mul (bound l k hk v) (off i k v (hil ∘ (·.trans e.symm)))
        (norm_nonneg _) (by positivity)
    · exact mul_le_mul (bound i k hk v) (off l k v e) (norm_nonneg _) (by positivity)
  · have e: ∑ i,(Op.scalar (germ j (a i)): D.R)=Op.scalar (germ j (fun k => ∑ i,a i k)) := by
      rw [← sum_germ]
      exact (map_sum (OpAlg.scalarHom (S:=D.S) (G:=Gate)) (fun i => germ j (a i)) Finset.univ).symm
    have eq: scriptPow D q w=Op.scalar (germ j Q) := by rw [← hq]; rfl
    rw [e,eq,← OpAlg.scalar_sub,germ_sub]
    refine scalar_bound (D:=D) (y:=fun _ => 0) le_rfl ?_ ?_
      ((Fintype.card (InfinitePlace D.K): ℝ)*B) ?_
    · rw [germ_const,std_zero,zero_div]
      exact HasSt.zero
    · refine hi.mono fun k hk => IsIntegral.sub ?_ hk
      change (∑ i,a i k) ∈ integralClosure ℤ D.K
      exact Subalgebra.sum_mem _ fun i _ => hai i k
    · refine .of_forall fun k v => ?_
      rw [Real.exp_zero,one_mul,map_sub,map_sum,norm_sub_rev]
      have ez: v.embedding (Q k)=∑ i: InfinitePlace D.K,
          if i=v then v.embedding (Q k) else 0 := by simp
      rw [ez]
      rw [← Finset.sum_sub_distrib]
      exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun i _ => hε i k v).trans
        (by simp [B]))
end ShaAvActivationPrimer.Arch.Paint

namespace ShaAvActivationPrimer.Arch.Canvas
open OAI.NumberTheory.ShaFiniteness.Arch
open NumberField

variable {D:Script} {S:SquareFull D} {t:TapeFull S}
    {n:ℕ} {w:ℝ} (c:Canvas t n w) [t.Register] {f g:D.R}

private lemma compress_add (hf:f.Rat D.n) (hg:g.Rat D.n):
    c.compress (t.act (f+g))=c.compress (t.act f)+c.compress (t.act g) := by
  rw [t.act_add hf hg]
  exact c.tiles.keep_add ..

private lemma compress_sum {ι:Type*} {s:Finset ι} {b:ι → D.R}
    (h:∀ i,(b i).Rat D.n):
    (∑ i ∈ s,b i).Rat D.n ∧
    c.compress (t.act (∑ i ∈ s,b i))=∑ i ∈ s,c.compress (t.act (b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,t.act_zero]
    refine ⟨OpAlg.rat_zero,?_⟩
    exact c.tiles.keep_eq_zero (fun i j h => absurd (by simp [Tiles.cell]) h)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,c.compress_add (h i) ih.1,ih.2]
    exact ⟨OpAlg.Rat.add (h i) ih.1,rfl⟩

private lemma compress_zero {p k:ℕ} (hk:k≤p) (hl:n≤p-k) (hp:p≤n+n)
    (hr:f.Rat D.n) (hf:(scriptPow D c.q (c.span p)*f).Good D.n)
    (hc:(scriptPow D c.q (c.span p)*f).cost D.n≤c.span k):
    c.compress (t.act f)=0 := by
  refine c.tiles.keep_eq_zero fun i j h hs => ?_
  obtain ⟨d,hlo,hhi,e⟩:= c.recedes hk hr hf hc h
  have:= Stripe.nowrap e (by omega) hs
  omega

private lemma recedes_full {i j:Stripe n} (hr:f.Rat D.n)
    (hf:(scriptPow D c.q w*f).Good D.n)
    (hc:(scriptPow D c.q w*f).cost D.n≤w)
    (h:c.tiles.cell (t.act f) i j ≠ 0): ∃ d≤n,i.walk d=j := by
  obtain ⟨d,_,hd,e⟩:= c.recedes (le_refl n) hr (by rw [span_full]; exact hf)
    (by rw [span_full]; exact hc) h
  exact ⟨_,hd,e⟩

private lemma compress_mul
    (hf:f.Rat D.n) (hg:g.Rat D.n)
    (hf':(scriptPow D c.q w*f).Good D.n)
    (hc:(scriptPow D c.q w*f).cost D.n≤w)
    (hg':(scriptPow D c.q w*g).Good D.n)
    (hd:(scriptPow D c.q w*g).cost D.n≤w):
    c.compress (t.act (f*g))=c.compress (t.act f)*c.compress (t.act g) := by
  rw [t.act_mul hf hg]
  refine c.tiles.keep_mul fun i j k h h' => ?_
  obtain ⟨_,ha,e⟩:= c.recedes_full hf hf' hc h
  obtain ⟨_,hb,e'⟩:= c.recedes_full hg hg' hd h'
  exact Stripe.together ha hb e e'

variable [IsTotallyComplex D.K]

def paletteAt: Paint.Partition D c.q w:= (Paint.fill D c.q c.wide).some

def tint (v:InfinitePlace D.K): D.R:=
  scriptPow D c.q (-w)*Op.scalar (c.paletteAt.a v)

lemma tint_eq (v): scriptPow D c.q w*c.tint v=Op.scalar (c.paletteAt.a v) := by
  rw [tint,← mul_assoc,← pow_add_ar,add_neg_cancel,pow_zero_ar,one_mul]

lemma tint_rat (v): (c.tint v).Rat D.n:=
  OpAlg.Rat.mul (rat_pow_ar D c.q _) (OpAlg.Good.rat (c.paletteAt.good v))

lemma tint_scalar (v): OpScalar (c.tint v):=
  ⟨_,(OpAlg.scalar_mul ..).symm⟩

lemma tint_commute (v) (a:D.R): Commute (c.tint v) a := by
  obtain ⟨x,hx⟩:= c.tint_scalar v
  rw [hx]
  exact OpAlg.scalar_commute ..

def spot (v:InfinitePlace D.K):= c.compress (t.act (c.tint v))

lemma spot_mul {v z} (e:v ≠ z): c.spot v*c.spot z=0 := by
  rw [spot,spot,← c.compress_mul (c.tint_rat v) (c.tint_rat z)
    (by rw [c.tint_eq]; exact c.paletteAt.good _) (by rw [c.tint_eq]; exact c.paletteAt.cost _)
    (by rw [c.tint_eq]; exact c.paletteAt.good _) (by rw [c.tint_eq]; exact c.paletteAt.cost _)]
  have h: scriptPow D c.q (c.span (n+n))*(c.tint v*c.tint z) =
      Op.scalar (c.paletteAt.a v)*Op.scalar (c.paletteAt.a z) := by
    have hc: Commute (scriptPow D c.q w) (c.tint v):= OpAlg.qpow_commute ..
    rw [span_add,span_full,pow_add_ar,mul_assoc,
      hc.left_comm,← mul_assoc,tint_eq,tint_eq]
  exact c.compress_zero (p:=n+n) (k:=n) (by omega) (by omega) le_rfl
    (OpAlg.Rat.mul (c.tint_rat v) (c.tint_rat z))
    (by rw [h]; exact (c.paletteAt.cross e).1)
    (by rw [h,span_full]; exact (c.paletteAt.cross e).2)

lemma sum_spot: ∑ v,c.spot v=1 := by
  obtain ⟨hr,he⟩:= c.compress_sum (s:=Finset.univ) c.tint_rat
  have e: scriptPow D c.q (c.span n)*((∑ v,c.tint v) - 1) =
      (∑ v,Op.scalar (c.paletteAt.a v)) - scriptPow D c.q w := by
    rw [span_full,mul_sub,mul_one]
    apply congrArg (· - scriptPow D c.q w)
    exact (show scriptPow D c.q w*(∑ v,c.tint v) =
      ∑ v,scriptPow D c.q w*c.tint v from Finset.mul_sum ..).trans
        (Finset.sum_congr rfl fun i _ => c.tint_eq i)
  have h:= c.compress_zero (p:=n) (k:=0) (by omega) (by omega) (by omega)
    (OpAlg.Rat.sub hr OpAlg.rat_one) (by rw [e]; exact c.paletteAt.total.1)
    (by rw [e,span_zero]; exact c.paletteAt.total.2)
  rw [t.act_sub hr OpAlg.rat_one,t.act_one,compress,Tiles.keep_sub,sub_eq_zero] at h
  refine he.symm.trans (h.trans ?_)
  exact c.tiles.keep_self (fun i j hij => congrArg Stripe.stripe
    (c.tiles.cell_diag (fun _ => .one_left _) hij))

def prism: Tiles t.Reg (InfinitePlace D.K) where
  e:= c.spot
  ortho := by
    classical
    refine ⟨fun i => ?_,fun e => c.spot_mul e⟩
    have e:= congrArg (fun a => c.spot i*a) c.sum_spot
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun _ _ h => c.spot_mul h.symm),mul_one] at e
    exact e
  sum_one:= c.sum_spot

lemma act_commute_prism (hf:f.Good D.n) (_hp:f.Pure) (hc:f.cost D.n≤0) (v):
    Commute (t.act f) (c.prism.e v):=
  c.tiles.commute_keep (fun i => c.palette.commute i hf hc)
    (t.act_commute (OpAlg.Good.rat hf) (c.tint_rat v) (c.tint_commute v f).symm) _

lemma gate_commute_prism (g v):
    Commute (t.act (Op.gate g)) (c.prism.e v):=
  c.tiles.commute_keep (fun i => c.palette.commute i (OpAlg.good_gate g)
      (OpAlg.cost_gate ..).le)
    (t.act_commute (OpAlg.rat_gate g) (c.tint_rat v) (c.tint_commute v _).symm) _

lemma stable_prism [valid:Fact t.Valid] {X:t.Cut}
    (hx:t.Cheap X) (_hs:t.Sp X) (v): (c.prism.e v).Stable X:=
  c.tiles.stable_keep (fun i => c.palette.cheap i hx)
    (valid.out.stable_scalar (c.tint_rat v) (c.tint_scalar v) (subset_closure hx.1)) _
end ShaAvActivationPrimer.Arch.Canvas

namespace ShaAvImpossibleV1.Meter

structure Splits {L:Type*} [RankLat L] [FlagTheory] {ι:Type} [Fintype ι]
    (m:Meter (F L)) (b:Blocks L ι): Prop where
  fixed (g:Gate) (i:ι): m.action g (b.block i)=b.block i
  fits_eval (z:Chamber): b.Fits (m.eval z)
end ShaAvImpossibleV1.Meter

namespace ShaAvActivationPrimer.Arch

variable [FlagTheory.{1}] {D:Script} {S:SquareFull D} {t:TapeFull S}
    [t.Register] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
    {n:ℕ} {w:ℝ} (c:Canvas t n w) {ι:Type} [Fintype ι]

include hm

lemma splitsV (T:Tiles t.Reg ι)
    (hg:∀ g i,Commute (t.act (Op.gate g)) (T.e i))
    (hs:∀ {U},t.Cheap U → t.Sp U → ∀ i,(T.e i).Stable U):
    m.Splits T.blocks where
  fixed g i := by
    rw [hm.action,t.motion_apply,T.block]
    exact eq_of_len_eq (HomGap.Stable.range (hg g i))
      (Hom.len_map_of_injective (t.act_gate_bijective _).1 _)
  fits_eval z r := by
    rw [Meter.eval,hm.cut_act,T.split]
    exact fun i => (hs (hm.cheap z.vec r) (hm.inv z.vec r) i).map (hg z.gate i).symm.eq

namespace Canvas
variable [NumberField.IsTotallyComplex D.K] [Fact t.Valid]

lemma prism_splits: m.Splits c.prism.blocks:=
  splitsV hm _ c.gate_commute_prism (fun h => c.stable_prism h)

lemma prism_splitsV: m.Splits c.prism.blocks:= c.prism_splits hm
end Canvas
end ShaAvActivationPrimer.Arch

namespace ShaAvImpossibleV1.TapeFull
variable {D:Script} {S:SquareFull D} {t:TapeFull S}
    [FlagTheory.{1}] [t.Register] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
    {X:t.Cut} {I:Set ℕ} {x:F t.Cut}

include hm

namespace Calibrated

lemma inv_eval_ar (z:Chamber) (r:ℝ): t.Sp (cut (m.eval z) r) := by
  rw [Meter.eval,hm.cut_act]
  intro f hf hp
  have h: (t.act f).Stable (cut (m.dial z.vec) r):= hm.inv z.vec r hf hp
  exact h.map (t.act_commute (OpAlg.Good.rat hf) (OpAlg.rat_gate _)
    (OpAlg.pure_commute_gate hp _)).eq

lemma inv_ch (hx:m.Ch I x) (r): t.Sp (cut x r) := by
  obtain ⟨z,_,rfl⟩:= hx
  exact hm.inv_eval_ar ..

variable [v:Fact t.Valid]
include v

lemma cheap_eval_ar (z:Chamber) (r:ℝ): t.Cheap (cut (m.eval z) r) := by
  rw [Meter.eval,Meter.act,gateAct_cut',hm.action,t.motion_valid v.out]
  have h:= hm.cheap z.vec r
  refine ⟨Tp.small_motion' t v.out h.1 _,?_⟩
  have he:= Tp.deg_motion' t v.out z.gate [] h.1
  change t.deg [] _=_ at he
  rw [Tp.deg_nil',Tp.deg_nil',h.2,neg_inj] at he
  exact he

lemma cheap_ch (hx:m.Ch I x) (r): t.Cheap (cut x r) := by
  obtain ⟨z,_,rfl⟩:= hx
  exact hm.cheap_eval_ar ..
end Calibrated

lemma Recipe.small_ar [v:Fact t.Valid] (h:t.Recipe m I X): t.Small X := by
  induction h with
  | bot => exact v.out.cheap_bot.1
  | top => exact v.out.cheap_top.1
  | ray => exact (hm.cheap_eval_ar ..).1
  | proj hf _ _ => rw [← Hom.map_top]; exact v.out.small_map hf v.out.cheap_top.1
  | map hf _ ih => exact v.out.small_map hf.good ih
  | sup _ _ h₁ h₂ => exact Tp.small_sup' t v.out h₁ h₂
  | inf _ _ h₁ h₂ => exact Tp.small_inf' t v.out h₁ h₂
end ShaAvImpossibleV1.TapeFull

namespace ShaAvActivationPrimer.Arch.Canvas
open OAI.NumberTheory.ShaFiniteness.Arch NumberField

variable {D:Script} {S:SquareFull D} {t:TapeFull S}
    {n:ℕ} {w:ℝ} (c:Canvas t n w) [t.Register]

lemma stable_back [v:Fact t.Valid] {X:t.Cut} (hx:t.Cheap X) (p:ℕ):
    (c.back p).Stable X := by
  induction p with
  | zero => rw [back_zero]; exact Hom.Stable.one
  | succ p ih =>
    rw [back_add,c.back_eq (show 1≤n from c.many)]
    apply Hom.Stable.mul ih
    exact c.tiles.stable_keep (fun i => c.palette.cheap i hx)
      (v.out.stable_scalar (c.retreat_rat 1) ⟨_,rfl⟩ (subset_closure hx.1)) _

lemma back_commute_prism [IsTotallyComplex D.K] (p:ℕ) (v):
    Commute (c.back p) (c.prism.e v) := by
  have ht: ∀ {i j},c.tiles.cell (t.act (c.tint v)) i j ≠ 0 → ∃ d≤n,i.walk d=j:=
    fun h => c.recedes_full (c.tint_rat v) (by rw [tint_eq]; exact c.paletteAt.good _)
      (by rw [tint_eq]; exact c.paletteAt.cost _) h
  suffices Commute (c.compress (t.act (c.retreat 1))) (c.spot v) from this.pow_left p
  have h:= t.act_commute (c.tint_rat v) (c.retreat_rat 1) (c.tint_commute v _)
  suffices Commute (c.spot v) (c.compress (t.act (c.retreat 1))) from this.symm
  rw [Commute,SemiconjBy,spot,compress,
    ← c.tiles.keep_mul (a:=t.act (c.tint v)) (b:=t.act (c.retreat 1)) (R:=fun i j => i.stripe=j.stripe) (by
      intro i j k hi hj
      obtain ⟨_,hd,e⟩:= ht hi
      exact Stripe.together hd c.many e (c.retreat_cell hj)),
    h.eq]
  refine c.tiles.keep_mul fun i j k hi hj => ?_
  obtain ⟨_,hd,e⟩:= ht hj
  exact Stripe.together c.many hd (c.retreat_cell hi) e
end ShaAvActivationPrimer.Arch.Canvas


namespace ShaAvActivationPrimer.Arch
section
section
open NumberField OAI.NumberTheory.ShaFiniteness.Arch

variable {D:Script} {S:SquareFull D} {t:TapeFull S} {n:ℕ} {w:ℝ}
    {f g b:D.R}

structure Ticket (D:Script) (w:ℝ) (f:D.R): Prop where
  good: f.Good D.n
  cost: f.cost D.n≤w

lemma Ticket.rat (h:Ticket D w f): f.Rat D.n:= OpAlg.Good.rat h.good

lemma Ticket.sub (h:Ticket D w f) (k:Ticket D w g): Ticket D w (f-g):=
  ⟨OpAlg.Good.sub h.good k.good,
    (OpAlg.Good.cost_sub_le h.good k.good).trans (max_le h.cost k.cost)⟩

lemma Ticket.mul_left (h:Ticket D w f) (k:Ticket D 0 g): Ticket D w (g*f):=
  ⟨OpAlg.Good.mul k.good h.good,(OpAlg.Good.cost_mul_le k.good h.good).trans
    ((add_le_add k.cost h.cost).trans (zero_add _).le)⟩

lemma Ticket.mul_right (h:Ticket D w f) (k:Ticket D 0 g): Ticket D w (f*g):=
  ⟨OpAlg.Good.mul h.good k.good,(OpAlg.Good.cost_mul_le h.good k.good).trans
    ((add_le_add h.cost k.cost).trans (add_zero _).le)⟩

namespace Canvas
variable (c:Canvas t n w) [t.Register]

def dry (f:D.R):= scriptPow D c.q (-w)*f
def bracket (f:D.R):= c.compress (t.act (c.dry f))

lemma dry_eq (f:D.R): scriptPow D c.q w*c.dry f=f := by
  rw [dry,← mul_assoc,← pow_add_ar,add_neg_cancel,pow_zero_ar,one_mul]

lemma dry_rat (h:f.Rat D.n): (c.dry f).Rat D.n:=
  OpAlg.Rat.mul (rat_pow_ar D c.q _) h

lemma bracket_sub (hf:f.Rat D.n) (hg:g.Rat D.n):
    c.bracket (f-g)=c.bracket f - c.bracket g := by
  have e: c.dry (f-g)=c.dry f - c.dry g:= mul_sub ..
  rw [bracket,e,t.act_sub (c.dry_rat hf) (c.dry_rat hg),compress,Tiles.keep_sub]
  rfl

lemma stable_bracket [v:Fact t.Valid] {X:t.Cut} (hx:t.Cheap X) (hs:t.Sp X)
    (hf:f.Good D.n) (hp:f.Pure): (c.bracket f).Stable X := by
  refine c.tiles.stable_keep (fun i => c.palette.cheap i hx) ?_ _
  rw [dry,t.act_mul (rat_pow_ar D ..) (OpAlg.Good.rat hf)]
  exact Hom.Stable.mul (v.out.stable_scalar (rat_pow_ar D c.q (-w)) ⟨_,rfl⟩ (subset_closure hx.1)) (hs hf hp)

lemma bracket_mul (hf:Ticket D w f) (hg:Ticket D w g) (hb:Ticket D w b)
    (he:Ticket D w (scriptPow D c.q w*b - f*g)):
    c.bracket b=c.bracket f*c.bracket g := by
  rw [bracket,bracket,bracket,← c.compress_mul (c.dry_rat hf.rat) (c.dry_rat hg.rat)
    (by rw [c.dry_eq]; exact hf.good) (by rw [c.dry_eq]; exact hf.cost)
    (by rw [c.dry_eq]; exact hg.good) (by rw [c.dry_eq]; exact hg.cost)]
  have e: scriptPow D c.q (c.span (n+n))*(c.dry b - c.dry f*c.dry g) =
      scriptPow D c.q w*b - f*g := by
    have hc: Commute (scriptPow D c.q w) (c.dry f):= OpAlg.qpow_commute ..
    rw [span_add,span_full,pow_add_ar,mul_sub,mul_assoc,c.dry_eq,
      mul_assoc,hc.left_comm,← mul_assoc,c.dry_eq,c.dry_eq]
  have hr:= OpAlg.Rat.mul (c.dry_rat hf.rat) (c.dry_rat hg.rat)
  have h:= c.compress_zero (p:=n+n) (k:=n) (by omega) (by omega) le_rfl
    (OpAlg.Rat.sub (c.dry_rat hb.rat) hr) (by rw [e]; exact he.good)
    (by rw [e,span_full]; exact he.cost)
  rw [t.act_sub (c.dry_rat hb.rat) hr,compress,Tiles.keep_sub,sub_eq_zero] at h
  exact h

lemma compress_fixed (hg:Ticket D 0 g): c.compress (t.act g)=t.act g:=
  c.tiles.keep_self fun _ _ h =>
    congrArg Stripe.stripe (c.tiles.cell_diag (fun i => c.palette.commute i hg.good hg.cost) h)

lemma bracket_left (hg:Ticket D 0 g) (hf:f.Rat D.n):
    c.bracket (g*f)=t.act g*c.bracket f := by
  have e: c.dry (g*f)=g*c.dry f := by
    have hh: Commute (scriptPow D c.q (-w)) g:= OpAlg.qpow_commute ..
    exact hh.left_comm f
  rw [bracket,e,t.act_mul hg.rat (c.dry_rat hf)]
  have he:= c.tiles.keep_mul (a:=t.act g) (b:=t.act (c.dry f))
    (R:=fun i j => i.stripe=j.stripe) (fun i j k h _ => by
      rw [c.tiles.cell_diag (fun l => c.palette.commute l hg.good hg.cost) h]; simp)
  exact he.trans (congrArg (· * _) (c.compress_fixed hg))

lemma bracket_right (hf:f.Rat D.n) (hg:Ticket D 0 g):
    c.bracket (f*g)=c.bracket f*t.act g := by
  have e: c.dry (f*g)=c.dry f*g:= (mul_assoc ..).symm
  rw [bracket,e,t.act_mul (c.dry_rat hf) hg.rat]
  have he:= c.tiles.keep_mul (a:=t.act (c.dry f)) (b:=t.act g)
    (R:=fun i j => i.stripe=j.stripe) (fun i j k _ h => by
      rw [c.tiles.cell_diag (fun l => c.palette.commute l hg.good hg.cost) h]; simp)
  exact he.trans (congrArg (_ * ·) (c.compress_fixed hg))

lemma rank_thin {p:D.R} {ε:ℝ} (hp:Ticket D 0 p) (hu:p.Pure)
    (hr:p.rank≤ε) (hz:p*g=g) (hf:Ticket D w f) (hg:Ticket D w g)
    (hb:Ticket D w b) (he:Ticket D w (scriptPow D c.q w*b - f*g)):
    len (c.bracket b).range≤ε := by
  have e: c.bracket g=t.act p*c.bracket g := by
    exact (congrArg c.bracket hz.symm).trans (c.bracket_left hp hg.rat)
  rw [c.bracket_mul hf hg hb he,e]
  exact (HomGap.len_mul_range_le_right ..).trans ((HomGap.len_mul_range_le_left ..).trans
    ((t.len_act_range hp.rat hu).trans_le hr))
end Canvas
end

section
open NumberField

variable {D:Script} {S:SquareFull D} {t:TapeFull S} {n:ℕ} {w:ℝ}
    {ι:Type} [Fintype ι]

structure Slices (D:Script) (ι:Type) [Fintype ι] where
  op: ι → D.R
  ticket (i): Ticket D 0 (op i)
  pure (i): (op i).Pure
  sq (i): op i*op i=op i
  cross {i j}: i ≠ j → op i*op j=0
  total: ∑ i,op i=1

variable [t.Register] (b:Slices D ι)

lemma act_sum_ar {s:Finset ι} {a:ι → D.R} (h:∀ i,(a i).Rat D.n):
    (∑ i ∈ s,a i).Rat D.n ∧ t.act (∑ i ∈ s,a i)=∑ i ∈ s,t.act (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,t.act_zero]; exact ⟨OpAlg.rat_zero,rfl⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,t.act_add (h i) ih.1,ih.2]
    exact ⟨OpAlg.Rat.add (h i) ih.1,rfl⟩

def Slices.tiles (t:TapeFull S) [t.Register]: Tiles t.Reg ι where
  e i:= t.act (b.op i)
  ortho := by
    constructor
    · intro i
      rw [← t.act_mul (b.ticket i).rat (b.ticket i).rat,b.sq]
    · intro i j e
      rw [← t.act_mul (b.ticket i).rat (b.ticket j).rat,b.cross e,t.act_zero]
  sum_one := by
    rw [← (act_sum_ar (t:=t) (s:=Finset.univ) (fun i => (b.ticket i).rat)).2,b.total,t.act_one]

namespace Canvas
variable (c:Canvas t n w) [IsTotallyComplex D.K]

lemma prism_commute_block (v i): Commute (c.prism.e v) ((b.tiles t).e i):=
  (c.act_commute_prism (b.ticket i).good (b.pure i) (b.ticket i).cost v).symm

def mesh (b:Slices D ι): Tiles t.Reg (InfinitePlace D.K×ι):=
  c.prism.joint (b.tiles t) (c.prism_commute_block b)

lemma mesh_e (v i): (c.mesh b).e (v,i)=c.prism.e v*t.act (b.op i):= rfl

lemma gate_commute_mesh (g z): Commute (t.act (Op.gate g)) ((c.mesh b).e z):=
  (c.gate_commute_prism g z.1).mul_right (t.act_commute (OpAlg.rat_gate g) (b.ticket z.2).rat
    (OpAlg.pure_commute_gate (b.pure z.2) g).symm)

lemma stable_mesh [Fact t.Valid] {X:t.Cut} (hx:t.Cheap X) (hs:t.Sp X) (z):
    ((c.mesh b).e z).Stable X:=
  (c.stable_prism hx hs z.1).mul (hs (b.ticket z.2).good (b.pure z.2))

lemma mesh_splitsV [FlagTheory.{1}] [Fact t.Valid] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
    (b:Slices D ι): m.Splits (c.mesh b).blocks:=
  splitsV hm _ (c.gate_commute_mesh b) (fun h => c.stable_mesh b h)

lemma prism_bracket {f:D.R} (hf:Ticket D w f) (v):
    Commute (c.prism.e v) (c.bracket f) := by
  have hr:= c.dry_rat hf.rat
  have ha: (scriptPow D c.q w*c.tint v).Good D.n := by
    rw [c.tint_eq]; exact c.paletteAt.good _
  have hb: (scriptPow D c.q w*c.tint v).cost D.n≤w := by
    rw [c.tint_eq]; exact c.paletteAt.cost _
  have hd: (scriptPow D c.q w*c.dry f).Good D.n := by rw [c.dry_eq]; exact hf.good
  have he: (scriptPow D c.q w*c.dry f).cost D.n≤w := by rw [c.dry_eq]; exact hf.cost
  change c.spot v*c.bracket f=c.bracket f*c.spot v
  rw [spot,bracket,← c.compress_mul (c.tint_rat v) hr ha hb hd he,
    ← c.compress_mul hr (c.tint_rat v) hd he ha hb,(c.tint_commute v _).eq]

lemma bracket_spot_zero {f:D.R} (hf:Ticket D w f) {v}
    (hk:Ticket D w (Op.scalar (c.paletteAt.a v)*f)):
    c.prism.e v*c.bracket f=0 := by
  change c.spot v*c.bracket f=0
  rw [spot,bracket,← c.compress_mul (c.tint_rat v) (c.dry_rat hf.rat)
    (by rw [c.tint_eq]; exact c.paletteAt.good _) (by rw [c.tint_eq]; exact c.paletteAt.cost _)
    (by rw [c.dry_eq]; exact hf.good) (by rw [c.dry_eq]; exact hf.cost)]
  have eq: scriptPow D c.q (c.span (n+n))*(c.tint v*c.dry f) =
      Op.scalar (c.paletteAt.a v)*f := by
    have hc: Commute (scriptPow D c.q w) (c.tint v):= OpAlg.qpow_commute ..
    rw [span_add,span_full,pow_add_ar,mul_assoc,hc.left_comm,← mul_assoc,c.tint_eq,c.dry_eq]
  exact c.compress_zero (p:=n+n) (k:=n) (by omega) (by omega) le_rfl
    (OpAlg.Rat.mul (c.tint_rat v) (c.dry_rat hf.rat))
    (by rw [eq]; exact hk.good) (by rw [eq,span_full]; exact hk.cost)

def Sharp (b:Slices D ι) (R:InfinitePlace D.K → ι → ι → Prop) (f:D.R) (ε:ℝ): Prop:=
  ∃ E,Ticket D w E ∧ E.Pure ∧ len (c.bracket (f-E)).range≤ε ∧
    ∀ v i j,¬ R v i j → Ticket D w (Op.scalar (c.paletteAt.a v)*(b.op i*E*b.op j))

lemma gap_sharp [Fact t.Valid] {R:InfinitePlace D.K → ι → ι → Prop} {f:D.R} {ε:ℝ}
    (hf:f.Rat D.n) (hk:c.Sharp b R f ε)
    {X Y:InfinitePlace D.K×ι → t.Cut} (hx:∀ z,t.Cheap (X z)) (hs:∀ z,t.Sp (X z))
    (hm:∀ v i j,R v i j → X (v,j)≤Y (v,i)):
    gap ((c.bracket f).map ((c.mesh b).blocks.glue X)) ((c.mesh b).blocks.glue Y)≤ε := by
  obtain ⟨E,he,hu,hr,hoff⟩:= hk
  rw [show c.bracket f=c.bracket E+c.bracket (f-E) by rw [c.bracket_sub hf he.rat,add_sub_cancel]]
  refine (HomGap.gap_add_map ..).trans ?_
  rw [gap_of_le ((c.mesh b).map_glue_le ?_),zero_add]
  · rw [AR.gap_eq]
    exact (sub_le_self _ (len_nonneg _)).trans ((len_mono (Hom.map_le_range ..)).trans hr)
  rintro ⟨v,i⟩ ⟨v',j⟩
  by_cases e: v=v'
  · subst v'
    by_cases hh: R v i j
    · refine le_trans ?_ (hm v i j hh)
      exact ((c.stable_mesh b (hx _) (hs _) _).mul (c.stable_bracket (hx _) (hs _) he.good hu)).mul
        (c.stable_mesh b (hx _) (hs _) _)
    have hz:= c.bracket_spot_zero ((he.mul_left (b.ticket i)).mul_right (b.ticket j)) (hoff v i j hh)
    rw [c.bracket_right (OpAlg.Rat.mul (b.ticket i).rat he.rat) (b.ticket j),
      c.bracket_left (b.ticket i) he.rat] at hz
    rw [Tiles.cell,mesh_e,mesh_e,← (c.act_commute_prism (b.ticket j).good
      (b.pure j) (b.ticket j).cost v).eq,← mul_assoc]
    simp only [← mul_assoc] at hz ⊢
    rw [hz,zero_mul,Hom.zero_map]
    exact bot_le
  · have hc:= c.act_commute_prism (b.ticket i).good (b.pure i) (b.ticket i).cost v'
    simp only [Tiles.cell,mesh_e,mul_assoc]
    rw [← (c.prism_bracket he v').left_comm,
      hc.left_comm,← mul_assoc,c.prism.ortho.mul e,zero_mul,Hom.zero_map]
    exact bot_le
end Canvas
end
end

section
open NumberField

variable {D:Script} {S:SquareFull D} {t:TapeFull S} {n:ℕ} {w:ℝ}
    {ι:Type} [Fintype ι] (b:Slices D ι) (g:ι → Gate)

namespace Slices

def bend:= ∑ i,(Op.gate (g i): D.R)*b.op i

lemma bend_block (i): b.bend g*b.op i=Op.gate (g i)*b.op i := by
  classical
  unfold bend
  refine (show (∑ l,(Op.gate (g l): D.R)*b.op l)*b.op i =
    ∑ l,(Op.gate (g l): D.R)*b.op l*b.op i from Finset.sum_mul ..).trans ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    mul_assoc,b.sq]
  intro j _ h
  rw [mul_assoc,b.cross h,mul_zero]

lemma bend_eq {a:D.R} (h:∀ i,a*b.op i=Op.gate (g i)*b.op i): a=b.bend g := by
  unfold bend
  simp_rw [← h]
  exact (show a*∑ i,b.op i=∑ i,a*b.op i from Finset.mul_sum ..).symm.trans
    (by rw [b.total,mul_one]) |>.symm

lemma bend_ticket: Ticket D 0 (b.bend g) := by
  unfold bend
  suffices ∀ s: Finset ι,Ticket D 0 (∑ i ∈ s,(Op.gate (g i): D.R)*b.op i) from this _
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨OpAlg.good_zero,(OpAlg.cost_zero ..).le⟩
  | insert i s h ih =>
    rw [Finset.sum_insert h]
    have hg: Ticket D 0 (Op.gate (g i)):= ⟨OpAlg.good_gate _,(OpAlg.cost_gate ..).le⟩
    have hh:= hg.mul_right (b.ticket i)
    exact ⟨OpAlg.Good.add hh.good ih.good,
      (OpAlg.Good.cost_add_le hh.good ih.good).trans (max_le hh.cost ih.cost)⟩

lemma commute_bend (i): Commute (b.bend g) (b.op i) := by
  classical
  rw [Commute,SemiconjBy,b.bend_block,bend]
  refine Eq.trans ?_ (show b.op i*(∑ l,(Op.gate (g l): D.R)*b.op l) =
    ∑ l,b.op i*(Op.gate (g l)*b.op l) from Finset.mul_sum ..).symm
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    (OpAlg.pure_commute_gate (b.pure i) _).left_comm,b.sq]
  intro j _ h
  rw [(OpAlg.pure_commute_gate (b.pure i) _).left_comm,b.cross h.symm,mul_zero]

lemma bend_inverse: b.bend g*b.bend g⁻¹=1 := by
  have eq (i): b.bend g*b.bend g⁻¹*b.op i=b.op i := by
    rw [mul_assoc,b.bend_block,← (OpAlg.pure_commute_gate (b.pure i) _).eq,
      ← mul_assoc,b.bend_block,mul_assoc,(OpAlg.pure_commute_gate (b.pure i) _).eq,
      ← mul_assoc,← OpAlg.gate_mul,Pi.inv_apply,mul_inv_cancel,OpAlg.gate_one,one_mul]
  have e:= congrArg (fun z => ∑ i,z i) (funext eq)
  have h: (b.bend g*b.bend g⁻¹)*∑ i,b.op i=∑ i,b.op i:=
    Eq.trans (Finset.mul_sum ..) e
  rw [b.total,mul_one] at h
  exact h

variable (t:TapeFull S) [t.Register]

lemma bend_inv: t.act (b.bend g)*t.act (b.bend g⁻¹)=1 := by
  rw [← t.act_mul (b.bend_ticket g).rat (b.bend_ticket g⁻¹).rat,b.bend_inverse,t.act_one]

lemma bend_bijective: Function.Bijective (t.act (b.bend g)) := by
  refine bijective_of_comp ?_ (b.bend_inv g t)
  simpa using b.bend_inv g⁻¹ t

def twist (f:D.R):= b.bend g⁻¹*f*b.bend g

lemma gap_twist {f:D.R} (hf:f.Rat D.n) (X Y:t.Cut):
    gap ((t.act (b.twist g f)).map X) Y ≤
      gap ((t.act f).map ((t.act (b.bend g)).map X)) ((t.act (b.bend g)).map Y) := by
  have inv: t.act (b.bend g⁻¹)*t.act (b.bend g)=1 := by simpa using b.bend_inv g⁻¹ t
  rw [twist,t.act_mul (OpAlg.Rat.mul (b.bend_ticket g⁻¹).rat hf) (b.bend_ticket g).rat,
    t.act_mul (b.bend_ticket g⁻¹).rat hf,Hom.mul_map,Hom.mul_map]
  have h:= (t.act (b.bend g⁻¹)).gap_map_le_map
    ((t.act f).map ((t.act (b.bend g)).map X)) ((t.act (b.bend g)).map Y)
  have e: (t.act (b.bend g⁻¹)).map ((t.act (b.bend g)).map Y)=Y := by
    rw [← Hom.mul_map,inv,Hom.one_map]
  rw [e] at h
  exact h
end Slices
namespace Canvas

variable [t.Register] (c:Canvas t n w) [IsTotallyComplex D.K]

lemma bend_meshV (z):
    t.act (b.bend g)*(c.mesh b).e z=(c.mesh b).e z*t.act (Op.gate (g z.2)) := by
  rw [← (c.gate_commute_mesh b ..).eq]
  have e: (c.mesh b).e z=t.act (b.op z.2)*c.prism.e z.1:=
    (c.prism_commute_block b z.1 z.2).eq
  rw [e,← mul_assoc,← mul_assoc,← t.act_mul (b.bend_ticket g).rat (b.ticket _).rat,
    b.bend_block,t.act_mul (OpAlg.rat_gate _) (b.ticket _).rat]

lemma bend_glueV [Fact t.Valid] {X} (hx:∀ v,t.Cheap (X v)) (hs:∀ v,t.Sp (X v)):
    (t.act (b.bend g)).map (c.prism.blocks.glue X) =
      (c.mesh b).blocks.glue (fun z => t.motion (g z.2) (X z.1)) := by
  have h: (c.mesh b).blocks.glue (fun z => X z.1)=c.prism.blocks.glue X:=
    c.prism.joint_glue _ _ (fun v => c.stable_prism (hx v) (hs v) _)
      (fun v i => hs v (b.ticket i).good (b.pure i))
  have he (z:InfinitePlace D.K×ι):= c.stable_mesh b (hx z.1) (hs z.1) z
  rw [← h,(c.mesh b).glue_map he,Hom.map_iSup,(c.mesh b).glue_map ?_]
  · refine iSup_congr fun z => ?_
    rw [← Hom.mul_map,c.bend_meshV,Hom.mul_map,t.motion_apply]
  · intro z
    rw [t.motion_apply]
    exact (he z).map (c.gate_commute_mesh b ..).symm.eq

def MatchV (b:Slices D ι) (g:ι → Gate) (r:InfinitePlace D.K → ι → ι → Prop)
    (X Y:t.Cut) (δ:ℝ): Prop:=
  ∃ U V,(∀ z,t.Cheap (U z)) ∧ (∀ z,t.Sp (U z)) ∧
    (∀ v i j,r v i j → U (v,j)≤V (v,i)) ∧
    dist ((t.act (b.bend g)).map X) ((c.mesh b).blocks.glue U)≤δ ∧
    dist ((t.act (b.bend g)).map Y) ((c.mesh b).blocks.glue V)≤δ

variable {c b g} {r:InfinitePlace D.K → ι → ι → Prop} {δ ε:ℝ}
    {X Y:t.Cut} {f:D.R} {m p q:ℕ} [Fact t.Valid]

lemma MatchV.gap_taper (h:c.MatchV b g r X Y δ)
    (hm:m≤n) (hp:p≤q) (hq:q ≤ m)
    (hf:f.Good D.n) (hu:f.Pure) (hc:f.cost D.n≤c.span (q-p))
    (hs:c.Sharp b r (scriptPow D c.q (w-c.span (q-p))*f) ε):
    gap ((t.act (b.twist g f)).map (c.taper m p X)) (c.taper m q Y)≤ε+δ+δ := by
  have eqn (k:ℕ) (hk:k≤n) (Z):=
    c.map_taper (m:= m) (b.bend_ticket g).good (b.bend_ticket g).cost (b.bend_bijective g t) hk Z
  refine (b.gap_twist g t (OpAlg.Good.rat hf) ..).trans ?_
  rw [eqn _ ((hp.trans hq).trans hm),eqn _ (hq.trans hm)]
  obtain ⟨U,V,hU,hU',hUV,hX,hY⟩:= h
  refine (c.gap_taper hm hp hq hf hu hc ..).trans
    ((HomGap.gap_map_dist ..).trans (add_le_add (add_le_add ?_ hX) hY))
  have e: c.bracket (scriptPow D c.q (w-c.span (q-p))*f) =
      c.compress (t.act (c.retreat (q-p)*f)) := by
    rw [bracket,dry,← mul_assoc,← pow_add_ar,show -w+(w-c.span (q-p)) = -c.span (q-p) by ring]
    rfl
  rw [← e]
  exact c.gap_sharp b (OpAlg.Rat.mul (rat_pow_ar D ..) (OpAlg.Good.rat hf)) hs hU hU' hUV

lemma MatchV.gap_raw (h:c.MatchV b g r X Y δ)
    (hm:m≤n) (hy:(c.back m).Stable Y)
    (hf:f.Good D.n) (hu:f.Pure) (hc:f.cost D.n≤c.span m)
    (hs:c.Sharp b r (scriptPow D c.q (w-c.span m)*f) ε):
    gap ((t.act (b.twist g f)).map X) Y≤ε+δ+δ+m/n+m/n := by
  refine (HomGap.gap_map_dist ..).trans (add_le_add (add_le_add
    (h.gap_taper hm (Nat.zero_le m) le_rfl hf hu hc hs) ?_) ?_)
  · rw [dist_comm]
    exact c.dist_taper hm (Nat.zero_le m) (by rw [back_zero]; exact .one)
  · rw [dist_comm]
    exact c.dist_taper hm le_rfl hy
end Canvas
end
end ShaAvActivationPrimer.Arch

namespace ShaAvActivationPrimer.Arch.Paint
section
section
open ShaAvArenaV2.NSA
open ShaAvArenaV2.NSA.GermKit hiding G
open ShaAvArenaV2.Growth
open ShaAvArenaV2.ShelfModel
open ShaAvArenaV2.Pas
open NumberField Classical Real

namespace Chart
variable {A:NSA.Obj.{0}} [HIdx A] {j:ShelfModel.Stage} {α:Sample → Type}
    [fv:∀ k,Fintype (α k)] [dv:∀ k,DecidableEq (α k)] (C:Chart A j α)
    {D:Script} (p:HP D.S A) {ι:Type} [Fintype ι] (point:∀ k,α k → ι)

def mask (s:∀ k,Finset (α k)): Family α D.K:= fun k => project (s k)

def fibre (i:ι) (k:Sample):= Finset.univ.filter (fun x => point k x=i)

lemma fibre_iff (i k x): x ∈ fibre point i k ↔ point k x=i := by simp [fibre]

lemma mask_ticket (s:∀ k,Finset (α k)):
    Ticket D 0 (C.lift (D:=D) p (mask (D:=D) s)) := by
  have hz: HasSt (germ j (fun _ => (0:ℝ))/hnatToReal D.n) 0 := by
    rw [germ_const,std_zero,zero_div]
    exact HasSt.zero
  exact ⟨(C.lift_entry p le_rfl (Eventually.of_forall fun _ => le_rfl) hz
      (x:=mask (D:=D) s) (.of_forall fun k => by rw [exp_zero]; exact project_entry _)).1,
    (C.lift_entry p le_rfl (Eventually.of_forall fun _ => le_rfl) hz
      (x:=mask (D:=D) s) (.of_forall fun k => by rw [exp_zero]; exact project_entry _)).2⟩

def slices (C:Chart A j α) (p:HP D.S A) (point:∀ k,α k → ι): Slices D ι where
  op i:= C.lift (D:=D) p (mask (D:=D) (fibre point i))
  ticket i:= C.mask_ticket p _
  pure i:= C.lift_pure p _
  sq i := by
    rw [← map_mul]
    apply congrArg
    funext k
    ext a b
    simp only [Pi.mul_apply,mask,project,Matrix.diagonal_mul,Matrix.diagonal_apply,fibre_iff]
    split_ifs <;> simp_all
  cross := by
    intro i l ne
    rw [← map_mul,← map_zero (C.lift (D:=D) p)]
    apply congrArg
    funext k
    ext a b
    simp only [Pi.mul_apply,Pi.zero_apply,Matrix.zero_apply,mask,project,Matrix.diagonal_mul,
      Matrix.diagonal_apply,fibre_iff]
    split_ifs <;> simp_all
  total := by
    rw [← map_sum,← map_one (C.lift (D:=D) p)]
    apply congrArg
    funext k
    ext a b
    simp only [Finset.sum_apply,Pi.one_apply,Matrix.sum_apply,Matrix.one_apply,mask,
      project,Matrix.diagonal_apply,fibre_iff]
    by_cases e: a=b <;> simp [e]

include C p in
lemma small_log (B:ℝ):
    HasSt (germ j (fun k => Real.log (Fintype.card (α k):ℝ)+B)/hnatToReal D.n) 0 := by
  have hd:= hasSt_of_div_much (card_small D p)
  rw [C.log_card] at hd
  have hb:= hasSt_of_div_much (much_std_of_much_one (Fits.large (S:=D.S) (n:=D.n)) B)
  rw [← germ_add,germ_const,add_div]
  simpa using HasSt.add hd hb

lemma entry_ticket {a:ℝ} {y h:Sample → ℝ} {f:Family α D.K}
    (ha:0≤a) (hs:HasSt (germ j y/hnatToReal D.n) a)
    (ht:HasSt (germ j h/hnatToReal D.n) 0)
    (h0:∀ᶠ k in base j,0≤y k ∧ 0≤h k)
    (hb:∀ᶠ k in base j,Entry (exp (y k)*exp (h k)^9) (f k)):
    Ticket D a (C.lift (D:=D) p f) := by
  let z:= fun k => y k+h k*(9:ℕ)
  have hz: HasSt (germ j z/hnatToReal D.n) a := by
    dsimp only [z]
    rw [← germ_add,← germ_mul,germ_const,add_div,mul_div_right_comm]
    simpa using HasSt.add hs (HasSt.mul ht (HasSt.of_std ((9:ℕ):ℝ)))
  have he:= C.lift_entry p ha (z:=z) (x:=f)
    (h0.mono fun k hk => add_nonneg hk.1 (mul_nonneg hk.2 (Nat.cast_nonneg _))) hz
    (hb.mono fun k hk => by
      dsimp only [z]
      rw [exp_add,mul_comm (h k),Real.exp_nat_mul]
      exact hk)
  exact ⟨he.1,he.2⟩
end Chart
end

section
open ShaAvArenaV2.NSA ShaAvArenaV2.Growth
open ShaAvArenaV2.ShelfModel ShaAvArenaV2.Pas
open NumberField Classical Real

lemma Entry.mono {I K:Type} [Field K] [NumberField K] {X:Matrix I I K} {a b:ℝ}
    (h:Entry a X) (e:a≤b): Entry b X:=
  fun i j => ⟨(h i j).1,fun v => ((h i j).2 v).trans e⟩

private lemma spot_entry {I K:Type} [Fintype I] [Field K] [NumberField K]
    {P H:ℝ} (hp:1≤P) (hh:2≤H) {q a:K} {v:InfinitePlace K}
    (hq:∀ z: InfinitePlace K,‖z.embedding q‖=P)
    (ha:IsIntegral ℤ a)
    (he:∀ z: InfinitePlace K,‖(if v=z then z.embedding q else 0) - z.embedding a‖≤H)
    {X:Matrix I I K} (hm:Entry (P*H^8) X) (s t:Finset I)
    (hx:∀ i ∈ s,∀ j ∈ t,‖v.embedding (X i j)‖≤H^2):
    Entry (P*H^9) (diag a*(project s*X*project t)) := by
  have h0: 0≤P := by linarith
  have h1: 1≤H := by linarith
  intro i j
  rw [diag,Matrix.diagonal_mul,mul_project,project_mul]
  split_ifs with hj hi
  · refine ⟨ha.mul (hm i j).1,fun z => ?_⟩
    rw [map_mul,norm_mul]
    have hz:= he z
    by_cases e: v=z
    · subst z
      rw [if_pos rfl] at hz
      have h: ‖v.embedding a‖≤P+H := by
        refine le_trans ?_ (add_le_add (hq v).le hz)
        simpa using norm_sub_le (v.embedding q) (v.embedding q - v.embedding a)
      have h': P+H≤P*H^2 := by
        nlinarith [mul_le_mul_of_nonneg_left (show H+1≤H^2 by nlinarith) h0]
      calc
        _≤P*H^2*H^2:= mul_le_mul (h.trans h') (hx i hi j hj) (norm_nonneg _) (by positivity)
        _=P*H^4 := by ring
        _≤_:= mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide)) h0
    · rw [if_neg e,zero_sub,norm_neg] at hz
      exact (mul_le_mul hz ((hm i j).2 z) (norm_nonneg _) (by linarith)).trans_eq (by ring)
  all_goals simp [isIntegral_zero,show 0≤P*H^9 by positivity]

namespace Chart
variable {A:NSA.Obj.{0}} [HIdx A] {j:ShelfModel.Stage} {α:Sample → Type}
    [fv:∀ k,Fintype (α k)] [dv:∀ k,DecidableEq (α k)] (C:Chart A j α)
    {D:Script} (p:HP D.S A) {ι:Type} [Fintype ι] (point:∀ k,α k → ι)
    {S:SquareFull D} {t:TapeFull S} [t.Register] {n:ℕ} {w:ℝ} (c:Canvas t n w)
    [IsTotallyComplex D.K]

structure Denominator (c:Canvas t n w) (j:ShelfModel.Stage) where
  Q: Sample → D.K
  y: Sample → ℝ
  x: InfinitePlace D.K → Sample → D.K
  b: ℝ
  eq: Op.qScalar D.n c.q w=germ j Q
  st: HasSt (germ j y/hnatToReal D.n) w
  at_place (v): c.paletteAt.a v=germ j (x v)
  pos: ∀ᶠ k in base j,IsIntegral ℤ (Q k) ∧ 1≤exp (y k)
  norm (k) (v:InfinitePlace D.K): ‖v.embedding (Q k)‖=exp (y k)
  int (i k): IsIntegral ℤ (x i k)
  approx (i k) (v:InfinitePlace D.K): ‖(if i=v then v.embedding (Q k) else 0) -
      v.embedding (x i k)‖≤exp b

lemma lift_diag (a:Sample → D.K):
    C.lift (D:=D) p (fun k => diag (a k))=Op.scalar (germ j a) := by
  refine Eq.trans ?_ (C.lift_scalar (D:=D) p a)
  apply congrArg
  funext k
  ext i l
  by_cases e: i=l <;> simp [diag,Matrix.diagonal_apply,e]

set_option maxHeartbeats 850000 in
lemma sharp (d:Denominator c j) {X:Family α D.K} {ε:ℝ}
    (R:InfinitePlace D.K → ι → ι → Prop)
    (h:∀ᶠ k in base j,Nonempty (α k) ∧ Entry (exp (d.y k)) (X k) ∧
      ∀ v,∃ M: Matrix (α k) (α k) ℂ,(M.rank:ℝ)≤ε*Fintype.card (α k) ∧
        ∀ i l,‖(if R v (point k i) (point k l) then 0 else v.embedding (X k i l)) -
          v.embedding (d.Q k)*M i l‖≤1):
    c.Sharp (C.slices p point) R (C.lift p X) ε := by
  obtain ⟨b,hb⟩:= round_exists D.K
  let B:= max 2 (max d.b b)
  let H (k):= Real.log (Fintype.card (α k): ℝ)+B
  have big (k) (hk:Nonempty (α k)): 2≤exp (H k) ∧
      (Fintype.card (α k):ℝ)≤exp (H k) ∧ B≤H k := by
    have h1: 0≤Real.log (Fintype.card (α k):ℝ):=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α:=α k))
    have h2: 2≤B:= le_max_left ..
    have h3: B≤H k:= le_add_of_nonneg_left h1
    refine ⟨by linarith [Real.add_one_le_exp (H k)],?_,h3⟩
    exact (Real.log_le_iff_le_exp (by positivity)).mp (le_add_of_nonneg_right (by linarith))
  let T (k):= Splinter (X k) (fun v i l => R v (point k i) (point k l))
    (d.Q k) (exp (d.y k)) (exp (H k)) ε
  have ht: ∀ᶠ k in base j,Nonempty (T k) := by
    filter_upwards [h,d.pos] with k hk hq
    obtain ⟨hh,hd,he⟩:= big k hk.1
    refine splinter hh hq.2 hd hq.1 (d.norm k) ?_ hk.2.1 _ hk.2.2
    intro z
    obtain ⟨a,ha,ha'⟩:= hb z
    exact ⟨a,ha,fun v => (ha' v).trans (exp_le_exp.mpr
      ((le_max_right d.b b).trans ((le_max_right 2 _).trans he)))⟩
  let E: Family α D.K:= fun k => if hk: Nonempty (T k) then hk.some.E else 0
  let Y: Family α D.K:= fun k => if hk: Nonempty (T k) then hk.some.Y else 0
  let Z: Family α D.K:= fun k => if hk: Nonempty (T k) then hk.some.Z else 0
  let s: ∀ k,Finset (α k):= fun k => if hk: Nonempty (T k) then hk.some.s else ∅
  have hlow: ∀ᶠ k in base j,0≤d.y k ∧ 0≤H k := by
    filter_upwards [h,d.pos] with k hk hq
    exact ⟨one_le_exp_iff.mp hq.2,(show (0:ℝ)≤2 by norm_num).trans
      ((le_max_left ..).trans (big k hk.1).2.2)⟩
  have bound (F:Family α D.K) (he:∀ᶠ k in base j,Entry (exp (d.y k)*exp (H k)^8) (F k)):
      Ticket D w (C.lift p F) := by
    refine C.entry_ticket p c.wide.le d.st (C.small_log (D:=D) p B) hlow ?_
    exact (he.and hlow).mono fun k hk => hk.1.mono (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_exp hk.2.2) (by decide)) (exp_nonneg _))
  have te:= bound E (ht.mono fun k hk => by simpa only [E,dif_pos hk] using hk.some.main)
  have ty:= bound Y (ht.mono fun k hk => by simpa only [Y,dif_pos hk] using hk.some.left)
  have tz:= bound Z (ht.mono fun k hk => by simpa only [Z,dif_pos hk] using hk.some.right)
  have tx:= bound X ((h.and hlow).mono fun k hk => hk.1.2.1.mono
    (le_mul_of_one_le_right (exp_nonneg _) (one_le_pow₀ (one_le_exp hk.2.2))))
  refine ⟨C.lift p E,te,C.lift_pure p _,?_,?_⟩
  · refine c.rank_thin (C.mask_ticket p s) (C.lift_pure p _) ?_ ?_ ty tz (tx.sub te) ?_
    · apply C.lift_rank
      filter_upwards [ht,h] with k hk h'
      exact ⟨h'.1,by rw [mask,project_rank]; simpa only [s,dif_pos hk] using hk.some.rank⟩
    · rw [← map_mul]
      exact C.lift_ext p (ht.mono fun k hk => by
        simpa only [Pi.mul_apply,mask,s,Z,dif_pos hk] using hk.some.support)
    · have e: scriptPow D c.q w=C.lift (D:=D) p (fun k => diag (d.Q k)) := by
        change Op.scalar (Op.qScalar D.n c.q w)=_
        rw [d.eq]
        exact (C.lift_diag p d.Q).symm
      rw [e,← map_sub,← map_mul,← map_mul,← map_sub]
      apply bound
      exact ht.mono fun k hk => by
        simpa only [Pi.mul_apply,Pi.sub_apply,E,Y,Z,dif_pos hk] using hk.some.rest
  · intro v i l hnot
    change Ticket D w (Op.scalar (c.paletteAt.a v)*(C.lift p (mask (D:=D) (fibre point i)) *
      C.lift p E*C.lift p (mask (D:=D) (fibre point l))))
    rw [d.at_place,← C.lift_diag (D:=D) p,← map_mul,← map_mul,← map_mul]
    refine C.entry_ticket p c.wide.le d.st (C.small_log (D:=D) p B) hlow ?_
    filter_upwards [ht,h,d.pos] with k hk hk' hq
    simp only [Pi.mul_apply,E,dif_pos hk,mask]
    refine spot_entry (v:=v) (X:=hk.some.E) hq.2 (big k hk'.1).1 (d.norm k) (d.int v k) (fun z =>
      (d.approx v k z).trans (exp_le_exp.mpr
        ((le_max_left d.b b).trans ((le_max_right 2 _).trans (big k hk'.1).2.2))))
      hk.some.main _ _ ?_
    intro x hx y hy
    exact hk.some.off v x y (by rw [(fibre_iff ..).mp hx,(fibre_iff ..).mp hy]; exact hnot)
end Chart
end
end

section
open ShaAvArenaV2.NSA ShaAvArenaV2.Growth
open ShaAvArenaV2.ShelfModel ShaAvArenaV2.Pas
open NumberField Classical Real

variable {D:Script} {S:SquareFull D} {t:TapeFull S} [t.Register] {n:ℕ} {w:ℝ}
    (c:Canvas t n w) [IsTotallyComplex D.K]
    {u:ParamV} {d:ℕ} [NeZero d] {m:Hy ℕ}

local instance coordH: HIdx (HCoordV u d m):= coordIdx u d m

structure ScaleData (D:Script) (q:Nat.Primes) (a:ℝ) (j:ShelfModel.Stage) where
  V: Sample → D.K
  z: Sample → ℝ
  eq: Op.qScalar D.n q a=germ j V
  st: HasSt (germ j z/hnatToReal D.n) a
  int: ∀ᶠ k in base j,IsIntegral ℤ (V k)
  norm (k) (v:InfinitePlace D.K): ‖v.embedding (V k)‖=exp (z k)

lemma common_chart (u:ParamV) (d:ℕ) [NeZero d] (a b:ℝ) (hb:0<b):
    ∃ (j:ShelfModel.Stage) (nv:Sample → ℕ),
      D.n=germ j nv ∧
      Chart (HCoordV u d (dyLen D.n a)) j (fun k => CoordV u d (upDy ((nv k:ℝ)*a))) ∧
      Nonempty (Chart.Denominator c j) ∧ Nonempty (ScaleData D c.q b j) := by
  obtain ⟨j₁,Q,y,x,B,hq,hs,hx,hpos,hn,hi,he⟩:= c.paletteAt.backing
  obtain ⟨j₂,V,z,hv,hz,hv',_,hn'⟩:= power_data D c.q hb
  obtain ⟨j₃,f,hf⟩:= hy_single_germ D.n
  let r₁:= (Reidx.grow (ShelfModel.Stage.le_joint_left j₁ j₂)).comp
    (Reidx.grow (ShelfModel.Stage.le_joint_left (j₁.joint j₂) j₃))
  let r₂:= (Reidx.grow (ShelfModel.Stage.le_joint_right j₁ j₂)).comp
    (Reidx.grow (ShelfModel.Stage.le_joint_left (j₁.joint j₂) j₃))
  let r₃:= Reidx.grow (ShelfModel.Stage.le_joint_right (j₁.joint j₂) j₃)
  let nv:= fun k => f (r₃ k)
  have hm: dyLen D.n a=germ r₃.stage (fun k => upDy ((nv k:ℝ)*a)) := by
    rw [dyLen,← hf,← germ_reidx r₃ f,hyMap_germ]
  have hA:= coord_tok u d hm
  obtain ⟨r,fA,dA,hF,hD⟩:= indexData hA
  let l:= r₁.comp r
  let l':= r₂.comp r
  refine ⟨r.stage,fun k => nv (r k),hf.symm.trans (germ_reidx (r₃.comp r) f).symm,?_,?_,?_⟩
  · let α:= fun k => CoordV u d (upDy ((nv (r k):ℝ)*a))
    have card: @Chart (HCoordV u d (dyLen D.n a)) _ r.stage α fA dA:=
      ⟨hA.trans (GermKit.g_reidx r _).symm,hF,hD⟩
    have all (f':∀ k,Fintype (α k)) (d':∀ k,DecidableEq (α k)):
        @Chart (HCoordV u d (dyLen D.n a)) _ r.stage α f' d' := by
      rw [Subsingleton.elim f' fA,Subsingleton.elim d' dA]
      exact card
    exact all _ _
  · refine ⟨⟨fun k => Q (l k),fun k => y (l k),fun v k => x v (l k),B,
      hq.trans (germ_reidx l Q).symm,?_,fun v => (hx v).trans (germ_reidx l (x v)).symm,
      (eventually_reidx_iff l _).mpr hpos,fun k => hn (l k),fun i k => hi i (l k),
      fun i k => he i (l k)⟩⟩
    exact (germ_reidx l y).symm ▸ hs
  · refine ⟨⟨fun k => V (l' k),fun k => z (l' k),hv.trans (germ_reidx l' V).symm,?_,
      (eventually_reidx_iff l' _).mpr hv',fun k => hn' (l' k)⟩⟩
    exact (germ_reidx l' z).symm ▸ hz

namespace Chart
local instance nf {u:ParamV} (D:ActDataV u): NumberField D.K:= D.nf
local instance gal {u:ParamV} (D:ActDataV u): IsGalois ℚ D.K:= D.gal
local instance idx {u:ParamV} (D:ActDataV u): NSA.HIdx D.S:= D.idx
variable {j:ShelfModel.Stage} {jv:Sample → ℕ} (hj:m=germ j jv)
    (C:Chart (HCoordV u d m) j (fun k => CoordV u d (jv k)))

include hj in
lemma twist_block (D:ActDataV u) (g:pGrid u d → Gate) (i:pGrid u d):
    twistV (K:=D.K) u d m g *
      C.ringMap D.K (mask (D:=D.script) (fibre (fun _ x => x.1) i)) =
      Op.gate (g i)*C.ringMap D.K (mask (D:=D.script) (fibre (fun _ x => x.1) i)) := by
  let G: Family (fun k => CoordV u d (jv k)) D.K:= fun k =>
    project (fibre (fun k (x:CoordV u d (jv k)) => x.1) i k)
  refine OpAlg.op_eq_of_pay (OpExt.mul_pay C.tok C.fin C.dec (twist_pay D.K g hj C) (C.raw_pay G))
    (OpExt.mul_pay C.tok C.fin C.dec (OpExt.gate_pay C.tok C.dec (g i)) (C.raw_pay G)) ?_
  refine Eventually.of_forall fun k => ?_
  ext x y
  rw [Matrix.diagonal_mul,Matrix.diagonal_mul]
  by_cases e: x.1=i
  · rw [e]
  · by_cases e': x=y
    · subst y; simp [G,project,Matrix.diagonal_apply,fibre_iff,e]
    · simp [G,project,Matrix.diagonal_apply,e']

include hj in
lemma twist_bend {D:ActDataV u} (p:HP D.S (HCoordV u d m)) (g:pGrid u d → Gate):
    Op.inflate p (twistV (K:=D.K) u d m g) =
      (C.slices (D:=D.script) p (fun _ x => x.1)).bend g := by
  refine (C.slices (D:=D.script) p (fun _ x => x.1)).bend_eq g (a:=Op.inflate p (twistV (K:=D.K) u d m g)) ?_
  intro i
  change Op.inflate p (twistV (K:=D.K) u d m g) *
    Op.inflate p (C.ringMap D.K (mask (D:=D.script) (fibre (fun _ x => x.1) i))) =
    Op.gate (g i)*Op.inflate p (C.ringMap D.K (mask (D:=D.script) (fibre (fun _ x => x.1) i)))
  erw [← OpAlg.inflate_mul,twist_block hj C D g i,OpAlg.inflate_mul,OpAlg.inflate_gate]

include hj in
set_option maxHeartbeats 1100000 in
lemma tor_test {D:ActDataV u} (p:HP D.S (HCoordV u d m)) {B:ArenaV u D.K}
    (J:ArchKitV B) (x:pΓ u) (g:pGrid u d → Gate):
    Op.inflate p (J.torTest d m x g) =
      (C.slices (D:=D.script) p (fun _ z => z.1)).twist g
        (C.lift (D:=D.script) p (fun k => J.tor d (jv k) x)) := by
  change Op.inflate p (twistV (K:=D.K) u d m g⁻¹*J.torOp d m x*twistV u d m g)=_
  refine (OpAlg.inflate_mul p _ _).trans (congrArg₂ (· * ·) ?_ (twist_bend (D:=D) hj C p g))
  refine (OpAlg.inflate_mul p _ _).trans (congrArg₂ (· * ·) (twist_bend (D:=D) hj C p g⁻¹) ?_)
  exact congrArg (Op.inflate p) (tor_raw J x hj C)
end Chart
end
end ShaAvActivationPrimer.Arch.Paint
end Conjectures.Bsd
