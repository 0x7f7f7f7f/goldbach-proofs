import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P047
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P052
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P054
import Mathlib
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS.Ortho
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj
variable {C:Stage} [C.Full] {X:C.Obj} {ι:Type*} [Fintype ι]
variable {p:ι→(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)} (hp:Ortho p) (h1 : ∑ i,p i=1)
def blocks (hp:Ortho p) (h1 : ∑ i,p i=1):Blocks X.Cut ι where
  block i:=(p i).range
  cover:=iSup_map h1 fun _=>Hom.Stable.top
  mass:=(hp.len_eq_sum h1 fun _=>Hom.Stable.top).symm
lemma blocks_block (i):(hp.blocks h1).block i=(p i).range:=rfl
lemma blocks_inf {i U} (h:(p i).Stable U) :
    (hp.blocks h1).block i⊓U=(p i).map U :=
  (inf_comm ..).trans (Hom.map_eq_inf (hp.sq i) h).symm
lemma apply_of_mem_block {x i} (hx:x∈(hp.blocks h1).block i)
    (j) [Decidable (j=i)]:p j x=if j=i then x else 0:=by
  obtain ⟨y,rfl⟩:=Hom.mem_range.mp hx
  rw [← Hom.mul_apply]
  split
  · subst j
    rw [hp.sq]
  · rw [hp.mul ‹_›, Hom.zero_apply]
lemma stable_of_le_block {U i} (h:U≤(hp.blocks h1).block i) (j) :
    (p j).Stable U:=by
  classical
  refine Hom.map_le.mpr fun _ hx => ?_
  rw [hp.apply_of_mem_block h1 (h hx)]
  split
  · exact hx
  · exact U.zero_mem
lemma blocks_split (U) :
    (hp.blocks h1).Split U ↔ ∀ i,(p i).Stable U:=by
  constructor
  · intro h i
    rw [← h]
    exact Hom.Stable.iSup fun _=>hp.stable_of_le_block h1 inf_le_left i
  · intro h
    rw [Blocks.Split,Blocks.glue]
    exact (iSup_congr fun i=>hp.blocks_inf h1 (h i)).trans (iSup_map h1 h)
lemma blocks_mask (s:Finset ι) :
    (hp.blocks h1).mask s=(∑ i∈s,p i).range:=by
  classical
  apply Eq.symm
  apply eq_of_len_eq
  · exact Hom.sum_map_le fun _ hi=>(hp.blocks h1).block_le_mask hi
  · rw [← Hom.map_top,hp.len_sum_map (fun _ _=>Hom.Stable.top),Blocks.len_mask]
    simp [blocks_block]
end OAI.NumberTheory.RFS.Ortho
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Classical
variable {C:Stage}
structure Tiles (X:C.Obj) (ι:Type*) [Fintype ι] where
  e:ι→((OAI.NumberTheory.RFS.Stage.Obj.Hom X X))
  ortho:Ortho e
  sum_one : ∑ i,e i=1
namespace Tiles
variable {X:C.Obj} {ι:Type*} [Fintype ι] (T:Tiles X ι)
  {a b:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)}
def cell (a:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) (i j:ι):=T.e i*a*T.e j
lemma sum_cell (a:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) : ∑ i, ∑ j,T.cell a i j=a:=by
  simp [cell, ← Finset.mul_sum, ← Finset.sum_mul,T.sum_one]
lemma ext (h:∀ i j,T.cell a i j=T.cell b i j):a=b:=by
  rw [← T.sum_cell a, ← T.sum_cell b]
  simp only [h]
lemma cell_mul (a b:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) (i k:ι) :
    T.cell (a*b) i k = ∑ j,T.cell a i j*T.cell b j k:=by
  unfold cell
  have e : ∑ j,T.e j*T.e j=1:=by simpa only [T.ortho.sq] using T.sum_one
  calc
    _=(T.e i*a)*(∑ j,T.e j*T.e j)*(b*T.e k):=by simp [e,mul_assoc]
    _=_:=by simp [Finset.mul_sum,Finset.sum_mul,mul_assoc]
lemma path {i k} (h:T.cell (a*b) i k≠0) :
    ∃ j,T.cell a i j≠0∧T.cell b j k≠0:=by
  rw [T.cell_mul] at h
  obtain ⟨j,_,hj⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨j,left_ne_zero_of_mul hj,right_ne_zero_of_mul hj⟩
def keep (R:ι→ι→Prop) (a:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) :=
  ∑ i, ∑ j,if R i j then T.cell a i j else 0
lemma keep_sub (R) (a b:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) :
    T.keep R (a-b)=T.keep R a - T.keep R b:=by
  simp only [keep,cell,mul_sub,sub_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _ => ?_
  split <;> simp
lemma keep_add (R) (a b:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) :
    T.keep R (a+b)=T.keep R a+T.keep R b :=
  (sub_eq_iff_eq_add.mp (by rw [← T.keep_sub,add_sub_cancel_right]))
lemma commute_keep {x} (he:∀ i,Commute x (T.e i)) (ha:Commute x a) (R) :
    Commute x (T.keep R a):=by
  refine Commute.sum_right _ _ _ fun i _=>Commute.sum_right _ _ _ fun j _ => ?_
  split
  · exact ((he i).mul_right ha).mul_right (he j)
  · exact Commute.zero_right _
lemma stable_keep {U} (he:∀ i,(T.e i).Stable U) (ha:a.Stable U) (R) :
    (T.keep R a).Stable U:=by
  refine .sum fun i _ => .sum fun j _ => ?_
  split
  · exact ((he i).mul ha).mul (he j)
  · exact .zero
lemma cell_keep (R) (a:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) (i j) [Decidable (R i j)] :
    T.cell (T.keep R a) i j=if R i j then T.cell a i j else 0:=by
  simp only [cell,keep,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · split_ifs
      · rw [← mul_assoc, ← mul_assoc,T.ortho.sq,mul_assoc,T.ortho.sq]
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
variable {R:ι→ι→Prop}
lemma keep_eq_zero (h:∀ i j,T.cell a i j≠0 → ¬R i j):T.keep R a=0 :=
  T.ext fun i j=>by rw [cell_keep];simp [cell];exact fun hr=>not_ne_iff.mp fun he=>h i j he hr
lemma keep_self (h:∀ i j,T.cell a i j≠0→R i j):T.keep R a=a :=
  T.ext fun i j=>by rw [cell_keep];split;rfl;exact (not_ne_iff.mp (mt (h i j) ‹_›)).symm
lemma keep_mul (h:∀ i j k,T.cell a i j≠0→T.cell b j k≠0 →
    (R i k↔R i j∧R j k)) :
    T.keep R (a*b)=T.keep R a*T.keep R b:=by
  refine T.ext fun i k => ?_
  rw [cell_keep,cell_mul,cell_mul]
  simp_rw [cell_keep]
  split
  · rename_i hr
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases ha:T.cell a i j=0
    · simp [ha]
    by_cases hb:T.cell b j k=0
    · simp [hb]
    obtain ⟨hij,hjk⟩:=(h i j k ha hb).mp hr
    rw [ite_eq_left hij,ite_eq_left hjk]
  · rename_i hr
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    by_cases ha:T.cell a i j=0
    · simp [ha]
    by_cases hb:T.cell b j k=0
    · simp [hb]
    rcases not_and_or.mp ((h i j k ha hb).not.mp hr) with h|h <;> simp [h]
variable {s:Finset ι}
def screen (s:Finset ι) := ∑ j∈s,T.e j
lemma cell_screen_mul (s) (a:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) (i j:ι) [Decidable (i∈s)] :
    T.cell (T.screen s*a) i j=if i∈s then T.cell a i j else 0:=by
  rw [cell, ← mul_assoc,screen,Finset.mul_sum]
  split
  · rw [Finset.sum_eq_single_of_mem i ‹_› (fun _ _ h=>T.ortho.mul (Ne.symm h)),T.ortho.sq]
    rfl
  · rw [Finset.sum_eq_zero,zero_mul,zero_mul]
    intro k hk;exact T.ortho.mul (by rintro rfl;contradiction)
lemma cell_mul_screen (s) (a:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) (i j:ι) [Decidable (j∈s)] :
    T.cell (a*T.screen s) i j=if j∈s then T.cell a i j else 0:=by
  rw [cell, ← mul_assoc,mul_assoc,screen,Finset.sum_mul]
  split
  · rw [Finset.sum_eq_single_of_mem j ‹_› (fun _ _ h=>T.ortho.mul h),T.ortho.sq]
    rfl
  · rw [Finset.sum_eq_zero,mul_zero]
    intro k hk;exact T.ortho.mul (by rintro rfl;contradiction)
lemma keep_mul_screen (R) (a:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) (s) :
    T.keep R (a*T.screen s)=T.keep R a*T.screen s :=
  T.ext fun i j=>by
    rw [cell_keep,cell_mul_screen,cell_mul_screen,cell_keep]
    split_ifs <;> rfl
lemma cell_ne_of_screen {i j} (h:T.cell (a*T.screen s) i j≠0) :
    j∈s∧T.cell a i j≠0:=by
  rw [cell_mul_screen] at h
  split at h
  · exact ⟨‹_›, h⟩
  · contradiction
lemma keep_self_screen (h:∀ i j,j∈s→T.cell a i j≠0→R i j) :
    T.keep R a*T.screen s=a*T.screen s:=by
  rw [← keep_mul_screen]
  exact T.keep_self fun i j hij=>(T.cell_ne_of_screen hij).elim (h i j)
lemma keep_restr_mul {κ:Sort*} {f:ι→κ} (a) (h:∀ j k,k∈s→T.cell b j k≠0→f j=f k) :
    let R i j:=f i=f j
    T.keep R (a*b)*T.screen s=T.keep R a*b*T.screen s:=by
  dsimp only
  rw [← T.keep_mul_screen,mul_assoc,T.keep_mul,T.keep_mul_screen,
    T.keep_self_screen h,mul_assoc]
  intro i j k _ hb
  rw [(T.cell_ne_of_screen hb).elim (h j k),and_iff_left rfl]
lemma cell_diag (hc:∀ i,Commute a (T.e i)) {i j} (h:T.cell a i j≠0):i=j:=by
  contrapose! h
  rw [cell, ← (hc _).eq,mul_assoc,T.ortho.mul h,mul_zero]
lemma map_screen {s':Finset ι}
    (h:∀ i j,j∈s→T.cell a i j≠0→i∈s') :
    a.map (T.screen s).range≤(T.screen s').range:=by
  have e:T.screen s'*(a*T.screen s)=a*T.screen s:=by
    refine T.ext fun i j => ?_
    rw [cell_screen_mul]
    split
    · rfl
    · exact (not_ne_iff.mp (fun he => ‹¬ _› ((T.cell_ne_of_screen he).elim (h i j)))).symm
  rw [← Hom.map_top, ← Hom.mul_map, ← e,Hom.mul_map]
  exact Hom.map_le_range ..
lemma screen_mono {s':Finset ι} (h:s ⊆ s') :
    (T.screen s).range≤(T.screen s').range:=by
  simpa using T.map_screen (a:=1) (fun _ _ hj hij =>
    (T.cell_diag (fun _ => .one_left _) hij).symm ▸ h hj)
lemma len_screen (s):len (T.screen s).range = ∑ i∈s,len (T.e i).range :=
  T.ortho.len_sum_map (fun _ _=>Hom.Stable.top)
end Tiles
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C:Stage} {X Y:C.Obj}
def Stage.Obj.Cut.along {U V:X.Cut} (h:IsCompl U V):(OAI.NumberTheory.RFS.Stage.Obj.Iso U.sub V.quot) :=
  ⟨V.proj.comp U.incl,by
    constructor
    · intro x y e
      apply U.incl_injective
      have hv:U.incl x - U.incl y∈V:=(V.proj_eq_proj ..).mp e
      apply sub_eq_zero.mp
      rw [← Cut.mem_bot, ← h.inf_eq_bot]
      exact Cut.mem_inf.mpr ⟨U.sub_mem (U.incl_mem x) (U.incl_mem y),hv⟩
    · intro x
      obtain ⟨a,rfl⟩:=V.proj_surjective x
      have:a∈U⊔V:=by rw [h.sup_eq_top];simp
      obtain ⟨u,hu,v,hv,rfl⟩:=Cut.mem_sup.mp this
      refine ⟨⟨u,hu⟩,?_⟩
      rw [map_add,(V.proj_eq_zero v).mpr hv,add_zero]
      rfl⟩
namespace Blocks
variable [C.Full] {ι:Type*} [Fintype ι] (b:Blocks X.Cut ι)
lemma block_compl (i):IsCompl (b.block i) (b.mask {i}ᶜ):=by
  rw [← b.mask_singleton i]
  apply IsCompl.of_eq
  · rw [← b.mask_inter];simp
  · rw [← b.mask_union];simp
def proj (i:ι):(OAI.NumberTheory.RFS.Stage.Obj.Hom X X) :=
  (b.block i).incl.comp
    ((Cut.along (b.block_compl i)).symm.hom.comp (b.mask {i}ᶜ).proj)
lemma proj_mem (i x):b.proj i x∈b.block i:=(b.block i).incl_mem _
lemma proj_on {x i} (h:x∈b.block i):b.proj i x=x :=
  congrArg (b.block i).incl ((Cut.along (b.block_compl i)).symm_apply_apply ⟨x,h⟩)
lemma proj_off {x i j} (h:x∈b.block i) (hne:i≠j):b.proj j x=0:=by
  have hm:x∈b.mask {j}ᶜ:=b.block_le_mask (show i∈({j}:Set ι)ᶜ from hne) h
  rw [proj,Hom.comp_apply,Hom.comp_apply,(Cut.proj_eq_zero _ _).mpr hm,map_zero,map_zero]
lemma range_proj (i):(b.proj i).range=b.block i:=by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,rfl⟩:=Hom.mem_range.mp hx
    exact b.proj_mem i y
  · exact fun x hx=>Hom.mem_range.mpr ⟨x,b.proj_on hx⟩
lemma ortho_proj:Ortho b.proj where
  sq i:=Hom.ext fun _=>b.proj_on (b.proj_mem i _)
  mul h:=Hom.ext fun _=>b.proj_off (b.proj_mem _ _) h.symm
lemma proj_mul_proj [DecidableEq ι] (i j) :
    b.proj i*b.proj j=if i=j then b.proj i else 0:=by
  split
  · subst j;exact b.ortho_proj.sq _
  · exact b.ortho_proj.mul ‹_›
lemma hom_ext {f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} (h:∀ i, ∀ x∈b.block i,f x=g x):f=g:=by
  have k:⊤ ≤ (f - g).ker:=by
    rw [← b.cover]
    exact iSup_le fun i x hx=>Hom.mem_ker.mpr (sub_eq_zero.mpr (h i x hx))
  exact Hom.ext fun _=>sub_eq_zero.mp (Hom.mem_ker.mp (k (by simp)))
lemma sum_proj : ∑ i,b.proj i=1:=by
  refine b.hom_ext fun i x hx => ?_
  rw [Hom.sum_apply,Fintype.sum_eq_single i,b.proj_on hx,Hom.one_apply]
  exact fun j h=>b.proj_off hx h.symm
lemma blocks_proj:b.ortho_proj.blocks b.sum_proj=b :=
  by
    have extBlocks {u v:Blocks X.Cut ι} (h:u.block=v.block):u=v:=by
      cases u;cases v;cases h;rfl
    exact extBlocks (funext b.range_proj)
lemma split_proj (U):b.Split U ↔ ∀ i,(b.proj i).Stable U:=by
  rw [← b.ortho_proj.blocks_split b.sum_proj,blocks_proj]
lemma commute_proj (τ:ι→ι) (hτ:Function.Injective τ) {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)}
    (h:∀ i,f.map (b.block i)≤b.block (τ i)) (i) :
    f*b.proj i=b.proj (τ i)*f:=by
  refine b.hom_ext fun j x hx => ?_
  have hy:=h j (f.map_mem hx)
  rw [Hom.mul_apply,Hom.mul_apply]
  rcases eq_or_ne j i with rfl|hne
  · rw [b.proj_on hx,b.proj_on hy]
  · rw [b.proj_off hx hne,b.proj_off hy (hτ.ne hne),map_zero]
end Blocks
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C:Stage} {X:C.Obj}
namespace Stage.Obj.Hom
variable {Y:C.Obj}
lemma gap_add_map (a b:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U V) :
    gap ((a+b).map U) V≤gap (a.map U) V+gap (b.map U) V :=
  (gap_mono_left (add_map_le le_sup_left le_sup_right) _).trans (gap_add_source ..)
lemma gap_sum_map {ι:Type*} (s:Finset ι) (f:ι→(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U V) :
    gap ((∑ i∈s,f i).map U) V ≤ ∑ i∈s,gap ((f i).map U) V :=
  le_trans (gap_mono_left (sum_map_le fun _ hi =>
    Finset.le_sup (f:=fun i=>(f i).map U) hi) V) (gap_sup_sum ..)
lemma gap_map_dist [C.Full] (a:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U V U' V') :
    gap (a.map U) V≤gap (a.map U') V'+dist U U'+dist V V':=by
  linarith only [gap_triangle (a.map U) (a.map U') V,a.gap_map_le_map U U',
    gap_triangle (a.map U') V' V,gap_le_dist U U',gap_le_dist V' V,dist_comm V' V]
lemma len_mul_range_le_left (a b:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) :
    len (a*b).range≤len a.range :=
  len_mono (by rw [← map_top,mul_map];exact map_le_range ..)
lemma len_mul_range_le_right (a b:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) :
    len (a*b).range≤len b.range:=by
  rw [← map_top,mul_map,map_top];exact a.len_map_le _
lemma Stable.range {a b:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)} (h:Commute a b):a.Stable b.range:=by
  rw [← map_top];exact Stable.top.map h.eq
end Stage.Obj.Hom
namespace Tiles
variable [C.Full] {ι:Type} [Fintype ι] (T:Tiles X ι)
def blocks:=T.ortho.blocks T.sum_one
lemma block (i):T.blocks.block i=(T.e i).range:=rfl
lemma split (U):T.blocks.Split U ↔ ∀ i,(T.e i).Stable U :=
  T.ortho.blocks_split ..
lemma map_glue (U:ι→X.Cut) (i:ι) :
    (T.e i).map (T.blocks.glue U)=T.blocks.block i⊓U i:=by
  rw [Hom.map_eq_inf (T.ortho.sq i)
    ((T.split _).mp (T.blocks.split_glue U) i), ← block,inf_comm,Blocks.block_inf_glue]
lemma glue_map {U:ι→X.Cut} (h:∀ i,(T.e i).Stable (U i)) :
    T.blocks.glue U = ⨆ i,(T.e i).map (U i) :=
  iSup_congr fun i=>by rw [Hom.map_eq_inf (T.ortho.sq i) (h i),block,inf_comm]
lemma gap_glue (a:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) (U V:ι→X.Cut) :
    gap (a.map (T.blocks.glue U)) (T.blocks.glue V) ≤
      ∑ i, ∑ j,gap ((T.cell a i j).map (U j)) (V i):=by
  conv_lhs=>rw [← T.sum_cell a]
  refine (Hom.gap_sum_map ..).trans (Finset.sum_le_sum fun i _ =>
    (Hom.gap_sum_map ..).trans (Finset.sum_le_sum fun j _ => ?_))
  have h₁:(T.cell a i j).map (T.blocks.glue U)≤(T.cell a i j).map (U j):=by
    have e:T.cell a i j*T.e j=T.cell a i j:=by rw [cell,mul_assoc,T.ortho.sq]
    nth_rw 1 [← e]
    rw [Hom.mul_map,map_glue]
    exact Hom.map_mono _ inf_le_right
  have h₂:(T.cell a i j).map (U j)≤T.blocks.block i:=by
    rw [cell,mul_assoc,Hom.mul_map]
    exact Hom.map_le_range ..
  refine (gap_mono_left h₁ _).trans ?_
  rw [gap_eq,gap_eq]
  nth_rw 2 [← inf_eq_left.mpr h₂]
  rw [inf_assoc,Blocks.block_inf_glue,← inf_assoc,inf_eq_left.mpr h₂]
lemma map_glue_le {a:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)} {U V:ι→X.Cut}
    (h:∀ i j,(T.cell a i j).map (U j)≤V i) :
    a.map (T.blocks.glue U)≤T.blocks.glue V:=by
  have g:=T.gap_glue a U V
  apply le_of_gap
  simpa [gap_of_le (h _ _)] using g
variable {κ:Type} [Fintype κ] (T':Tiles X κ)
  (h:∀ i j,Commute (T.e i) (T'.e j))
omit [C.Full] in
def joint (h:∀ i j,Commute (T.e i) (T'.e j)):Tiles X (ι×κ) where
  e x:=T.e x.1*T'.e x.2
  ortho:=by
    constructor
    · intro x
      rw [mul_assoc,(h _ _).symm.left_comm,T'.ortho.sq, ← mul_assoc,T.ortho.sq]
    · intro x y hxy
      rw [mul_assoc,(h _ _).symm.left_comm, ← mul_assoc]
      by_cases hx:x.1=y.1
      · rw [T'.ortho.mul (fun hy=>hxy (Prod.ext hx hy)),mul_zero]
      · rw [T.ortho.mul hx,zero_mul]
  sum_one:=by simp [Fintype.sum_prod_type, ← Finset.mul_sum,T'.sum_one,T.sum_one]
lemma joint_glue {U:ι→X.Cut}
    (h₁:∀ i,(T.e i).Stable (U i)) (h₂:∀ i j,(T'.e j).Stable (U i)) :
    (T.joint T' h).blocks.glue (fun x=>U x.1)=T.blocks.glue U:=by
  rw [(T.joint T' h).glue_map (fun x=>(h₁ _).mul (h₂ _ _)),T.glue_map h₁,
    iSup_prod]
  refine iSup_congr fun i => ?_
  change ⨆ j,(T.e i*T'.e j).map (U i)=_
  simp_rw [Hom.mul_map]
  rw [← Hom.map_iSup,Ortho.iSup_map T'.sum_one (h₂ i)]
end Tiles
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Chi
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Tower
variable {H:Stage} {M:H.Motion} {T:Tower M}
variable {N L R S K:T.Lat} {A B:T.Sub}
structure Weighted (N:T.Lat) (A:T.Sub) (R:T.Lat):Prop where
  lower ⦃x⦄ : x∈A→x∈R→x∈N
  upper ⦃x⦄ : x∈N → ∃ a∈A,a∈N∧x - a∈R
lemma Weighted.down (h:Weighted N A R) (d):Weighted (N.down d) A (R.down d) where
  lower {x} hx hx':=by
    obtain ⟨y,hy,rfl⟩:=Lat.mem_down.mp hx'
    exact Lat.roll_mem_down.mpr (h.lower ((A.roll_mem ..).mp hx) hy)
  upper {x} hx:=by
    obtain ⟨y,hy,rfl⟩:=Lat.mem_down.mp hx
    obtain ⟨a,ha,hb,hc⟩:=h.upper hy
    exact ⟨_,(A.roll_mem ..).mpr ha,Lat.roll_mem_down.mpr hb,
      by rw [← map_sub];exact Lat.roll_mem_down.mpr hc⟩
lemma Weighted.shield (h:Weighted N A R) (d) (sep:S≤R.down d) :
    A.cut N (N.down d)⊓S.cut N (N.down d) = ⊥ := by
  refine bot_unique ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩:=Sub.mem_cut.mp hz.1
  obtain ⟨y,hy,e⟩:=Lat.mem_cut.mp hz.2
  obtain ⟨a,ha,hb,hc⟩:=(h.down d).upper ((N.cls_eq_cls ..).mp e.symm)
  rw [Cut.mem_bot,Lat.cls_eq_zero]
  have hx':x.val - a∈R.down d:=by
    simpa [sub_right_comm x.val y.val a] using (R.down d).add_mem hc (sep hy)
  have ha':=(h.down d).lower (A.sg.sub_mem hx ha) hx'
  simpa using (N.down d).add_mem ha' hb
lemma leak (h:Weighted N A R) (hle:N≤L) (K:T.Lat) (B:T.Sub) :
    gap (B.cut N K) (R.cut N K)≤len (A.cut L R⊓B.cut L R):=by
  let K':=K⊓R
  have h₁:K'≤K:=inf_le_left
  have h₂:K'≤R:=inf_le_right
  let f:=Lat.trim (le_refl N) h₁
  have hfB:f.map (B.cut N K')=B.cut N K:=B.rigid.cut_right h₁
  have hfR:f.map (R.cut N K')=R.cut N K:=R.rigid.cut_right h₁
  rw [← hfB, ← hfR]
  refine (f.gap_map_le_map ..).trans ?_
  let g:=Lat.trim hle h₂
  have hg:g.ker=R.cut N K':=Lat.ker_trim hle h₂
  rw [← hg, ← Hom.len_map]
  refine len_mono ?_
  intro z hz
  obtain ⟨w,hw,rfl⟩:=Hom.mem_map.mp hz
  obtain ⟨x,hx,rfl⟩:=Sub.mem_cut.mp hw
  obtain ⟨a,ha,hb,hc⟩:=h.upper x.prop
  rw [show g=_ from rfl,Lat.trim_cls]
  refine ⟨Sub.mem_cut.mpr ⟨⟨a,hle hb⟩,ha,?_⟩,Sub.mem_cut.mpr ⟨_,hx,rfl⟩⟩
  exact ((L.cls_eq_cls ..).mpr hc).symm
lemma leak_long (h:Weighted N A R) (hle:N≤L) (hS:S≤R) (K:T.Lat)
    (split:len (A.cut L R)+len (B.cut L R)=len (⊤ : (L.window R).Cut)) :
    gap (B.cut N K) (R.cut N K)≤gap ⊤ (A.cut L S⊔B.cut L S):=by
  let f:=Lat.trim (le_refl L) hS
  refine (leak h hle K B).trans ?_
  have e:len (A.cut L R⊓B.cut L R)=gap ⊤ (A.cut L R⊔B.cut L R):=by
    rw [gap,top_inf_eq]
    exact eq_sub_of_add_eq ((len_val ..).trans split)
  have ha:f.map (A.cut L S)=A.cut L R:=A.rigid.cut_right hS
  have hb:f.map (B.cut L S)=B.cut L R:=B.rigid.cut_right hS
  have ht:f.map ⊤ = ⊤ := f.map_top.trans (Hom.range_eq_top.mpr (Lat.trim_surj _ _ le_sup_left))
  rw [e]
  simpa only [ht,Hom.map_sup,ha,hb] using f.gap_map_le_map ⊤ (A.cut L S⊔B.cut L S)
end Chi
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tower
open Stage Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {H:Stage} {M:H.Motion} {T:Tower M}
structure Flow (T:Tower M) where
  act:ℝ→(OAI.NumberTheory.RFS.Tower.Hom T T)
  zero:act 0=1
  add (x y):act (x+y)=act x*act y
  pos:∃ L, ∀ x,0≤x→(act x).Sends L L
namespace Flow
variable (F:T.Flow)
def iso (x:ℝ):(OAI.NumberTheory.RFS.Tower.Iso T T) where
  hom:=F.act x
  inv:=F.act (-x)
  left y:=by rw [← Hom.mul_apply, ← F.add,neg_add_cancel,F.zero,Hom.one_apply]
  right y:=by rw [← Hom.mul_apply, ← F.add,add_neg_cancel,F.zero,Hom.one_apply]
def shift (x:ℝ):T.Lat→T.Lat:=(F.iso x).lat
lemma sends_shift (x L):(F.act x).Sends L (F.shift x L):=(F.iso x).sends L
lemma shift_le {x L K}:F.shift x L≤K↔(F.act x).Sends L K :=
  (F.iso x).lat_le
@[simp] theorem act_mem_shift (x L y):F.act x y∈F.shift x L↔y∈L :=
  (F.iso x).apply_mem_lat ..
lemma act_surjective (x):Function.Surjective (F.act x):=(F.iso x).bijective.2
lemma mem_shift (x L y):y∈F.shift x L↔F.act (-x) y∈L:=Iff.rfl
@[simp] theorem shift_zero (L):F.shift 0 L=L:=by apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro x;simp [mem_shift,F.zero]
lemma shift_add (x y L):F.shift (x+y) L=F.shift x (F.shift y L):=by
  apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro elem;rw [mem_shift,mem_shift,mem_shift,add_comm x,neg_add,F.add,Hom.mul_apply]
lemma shift_down (x) (L:T.Lat) (s) :
    F.shift x (L.down s)=(F.shift x L).down s :=
  (F.iso x).lat_down ..
def Stable (U:T.Sub):Prop:=∀ x,(F.act x).Carries U U
def response (U:T.Sub):=U.idx 0 (F.shift 1 0)
variable {U:T.Sub} (h:F.Stable U)
include h
lemma idx_shift_self (x L K) :
    U.idx (F.shift x L) (F.shift x K)=U.idx L K:=by
  have hs:(F.iso x).sub U=U:=(F.iso x).sub_eq (h x) (h (-x))
  simpa only [hs,shift] using (F.iso x).idx_sub U L K
lemma idx_lattice (x L K) :
    U.idx L (F.shift x L)=U.idx K (F.shift x K):=by
  rw [← U.idx_add L K, ← U.idx_add K (F.shift x K) (F.shift x L),
    F.idx_shift_self h,U.idx_comm K L]
  ring
lemma idx_shift (x L) :
    U.idx L (F.shift x L)=F.response U*x:=by
  let f:ℝ →+ ℝ:={
    toFun:=fun x=>U.idx 0 (F.shift x 0)
    map_zero':=by simp
    map_add':=fun x y=>by
      rw [← U.idx_add 0 (F.shift x 0),F.shift_add,F.idx_shift_self h]
  }
  have mono:Monotone f:=by
    obtain ⟨K,hK⟩:=F.pos
    intro x y hxy
    rw [← sub_nonneg, ← map_sub]
    change 0≤U.idx 0 _
    rw [F.idx_lattice h _ 0 K]
    exact U.idx_nonneg (F.shift_le.mpr (hK _ (sub_nonneg.mpr hxy)))
  rw [F.idx_lattice h _ L 0]
  exact linear_of_monotone f mono x
lemma idx_shift_one (L):U.idx L (F.shift 1 L)=F.response U :=
  (F.idx_shift h ..).trans (mul_one _)
lemma response_kernel {L K:T.Lat}
    (hL:(F.act 1).Sends L L) (hK:(F.act 1).Sends K K) (hle:K≤F.shift 1 L) :
    len (U.cut L K⊓((F.act 1).win hL hK).ker)=M.unit*F.response U:=by
  let N:=F.shift 1 L
  have hnl:N≤L:=F.shift_le.mpr hL
  let p:=(F.act 1).win hL hK
  let t:=Lat.trim hnl (le_refl K)
  have e:p.map (U.cut L K)=t.map (U.cut N K):=by
    apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
    simp only [p,t,Obj.Hom.mem_map,Sub.mem_cut]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      refine ⟨_,⟨⟨F.act 1 x,F.sends_shift 1 L x.property⟩,h 1 hx,rfl⟩, ?_⟩
      rw [Lat.trim_cls,Hom.win_cls]
    · rintro ⟨_,⟨⟨x,hx⟩,hx',rfl⟩,rfl⟩
      obtain ⟨y,rfl⟩:=F.act_surjective 1 x
      have hy:y∈U:=by
        have:F.act (-1) (F.act 1 y)∈U:=h _ hx'
        rwa [← Hom.mul_apply, ← F.add,neg_add_cancel,F.zero,Hom.one_apply] at this
      refine ⟨_,⟨⟨y,(F.act_mem_shift 1 L y).mp hx⟩,hy,rfl⟩, ?_⟩
      rw [Hom.win_cls,Lat.trim_cls]
  rw [← F.idx_shift_one h L]
  have ev:U.idx L N=U.idx L K - U.idx N K:=by rw [← U.idx_add L N K,add_sub_cancel_right]
  rw [ev,U.idx_of_le (hle.trans hnl),U.idx_of_le hle, ← sub_div,
    mul_div_cancel₀ _ M.pos.ne', ← p.rank (U.cut L K),e,
    Obj.Hom.len_map_of_injective (Lat.trim_inj _ _ inf_le_right),add_sub_cancel_left]
omit h in
private lemma kernel_sum [H.Strict]
    {X Y Z:H.Obj} (A:X.Cut) (B:Y.Cut) (C:Z.Cut)
    (a:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) (b:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Y)) (c:(OAI.NumberTheory.RFS.Stage.Obj.Hom Z Z))
    (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Z)) (hf:f.map A≤B) (hg:g.map A≤C)
    (hf':∀ x,f (a x)=b (f x)) (hg':∀ x,g (a x)=c (g x))
    (hi:∀ x,f x=0 → g x=0→x=0)
    (hl:len A=len B+len C) :
    len (A⊓a.ker)=len (B⊓b.ker)+len (C⊓c.ker):=by
  have hi':Function.Injective (f.prod g):=by
    rw [← Obj.Hom.ker_eq_bot, ← le_bot_iff]
    intro x hx
    have e:=Obj.Hom.mem_ker.mp hx
    exact Obj.Cut.mem_bot.mpr (hi x (congrArg Prod.fst e) (congrArg Prod.snd e))
  have hm:(f.prod g).map A=B.prod C :=
    eq_of_len_eq
      (Obj.Hom.map_le.mpr fun _ hx=>⟨Obj.Hom.map_le.mp hf hx,Obj.Hom.map_le.mp hg hx⟩)
      (by rw [Obj.Hom.len_map_of_injective hi',hl,Obj.Cut.len_prod])
  have he:(f.prod g).comap (b.ker.prod c.ker)=a.ker:=by
    apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro x
    simp only [Obj.Hom.mem_comap,Obj.Hom.prod_apply,Obj.Hom.mem_ker]
    rw [Obj.Cut.mem_prod]
    change f x∈_∧g x∈_↔_
    rw [Obj.Hom.mem_ker,Obj.Hom.mem_ker, ← hf', ← hg']
    exact ⟨fun hx=>hi _ hx.1 hx.2,fun hx=>by simp [hx]⟩
  rw [← he, ← Obj.Hom.len_map_of_injective hi',Obj.Hom.map_inf_comap,hm, ← Obj.Cut.len_prod]
  congr 1;apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro x;simp only [Obj.Cut.mem_prod,Obj.Cut.mem_inf]
  exact and_and_and_comm
variable {T₁ T₂:Tower M}
omit h in
private lemma map_cut {f:(OAI.NumberTheory.RFS.Tower.Hom T T₁)} {L K L' K'} {V}
    (hf:f.Carries U V) (hl:f.Sends L L') (hk:f.Sends K K') :
    (f.win hl hk).map (U.cut L K)≤V.cut L' K':=by
  rw [Obj.Hom.map_le]
  intro z hz
  obtain ⟨x,hx,rfl⟩:=Sub.mem_cut.mp hz
  rw [Hom.win_cls]
  exact Sub.mem_cut.mpr ⟨_,hf hx,rfl⟩
omit h in
private lemma win_comm {a:(OAI.NumberTheory.RFS.Tower.Hom T T)} {b:(OAI.NumberTheory.RFS.Tower.Hom T₁ T₁)} {f:(OAI.NumberTheory.RFS.Tower.Hom T T₁)} {L K L' K'}
    (hc:f.comp a=b.comp f) (hl:f.Sends L L') (hk:f.Sends K K')
    (hal:a.Sends L L) (hak:a.Sends K K) (hbl:b.Sends L' L') (hbk:b.Sends K' K')
    (z):f.win hl hk (a.win hal hak z)=b.win hbl hbk (f.win hl hk z):=by
  obtain ⟨x,rfl⟩:=L.cls_surj K z
  simp only [Hom.win_cls]
  exact congrArg _ (Subtype.ext (DFunLike.congr_fun hc x.val))
lemma response_pair [H.Strict]
    {F₁:T₁.Flow} {F₂:T₂.Flow} {V₁ V₂}
    (h₁:F₁.Stable V₁) (h₂:F₂.Stable V₂) {L L₁ L₂}
    (hL:(F.act 1).Sends L L)
    (hL₁:(F₁.act 1).Sends L₁ L₁) (hL₂:(F₂.act 1).Sends L₂ L₂)
    {f₁:(OAI.NumberTheory.RFS.Tower.Hom T T₁)} {f₂:(OAI.NumberTheory.RFS.Tower.Hom T T₂)}
    (hs₁:f₁.Sends L L₁) (hs₂:f₂.Sends L L₂)
    (hv₁:f₁.Carries U V₁) (hv₂:f₂.Carries U V₂)
    (hc₁:f₁.comp (F.act 1)=(F₁.act 1).comp f₁)
    (hc₂:f₂.comp (F.act 1)=(F₂.act 1).comp f₂)
    (hi:∀ d,0≤d → ∀ x∈L,
      f₁ x∈L₁.down d→f₂ x∈L₂.down d→x∈L.down d)
    (hr:U.rank=V₁.rank+V₂.rank) :
    F.response U=F₁.response V₁+F₂.response V₂:=by
  obtain ⟨d,hd,hle,hle₁,hle₂⟩ :=
    ((eventually_ge_atTop 0).and ((L.ev_down_le (F.shift 1 L)).and
      ((L₁.ev_down_le (F₁.shift 1 L₁)).and (L₂.ev_down_le (F₂.shift 1 L₂))))).exists
  apply mul_left_cancel₀ M.pos.ne'
  rw [mul_add, ← F.response_kernel h hL (hL.down d) hle,
    ← F₁.response_kernel h₁ hL₁ (hL₁.down d) hle₁,
    ← F₂.response_kernel h₂ hL₂ (hL₂.down d) hle₂]
  refine kernel_sum _ _ _ _ _ _ _ _
    (map_cut hv₁ hs₁ (hs₁.down d)) (map_cut hv₂ hs₂ (hs₂.down d))
    (win_comm hc₁ hs₁ (hs₁.down d) hL (hL.down d) hL₁ (hL₁.down d))
    (win_comm hc₂ hs₂ (hs₂.down d) hL (hL.down d) hL₂ (hL₂.down d)) ?_ ?_
  · intro z
    obtain ⟨x,rfl⟩:=L.cls_surj (L.down d) z
    simp only [Hom.win_cls,Lat.cls_eq_zero]
    exact hi d hd x x.property
  · rw [U.len_cut_down _ hd,V₁.len_cut_down _ hd,V₂.len_cut_down _ hd,hr,add_mul,mul_add]
end Flow
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Chi
open Tower
variable {H:Stage} {M:H.Motion} {T:Tower M}
variable (F:T.Flow)
def update (N:T.Lat) (U:T.Sub) (d:ℝ):=U.part N (F.shift d N)
def Steady (N:T.Lat):Prop:=∀ ⦃d:ℝ⦄, 0≤d→F.shift d N≤N
variable {N K R:T.Lat} {A U V:T.Sub} {d:ℝ}
lemma sends_update {g:(OAI.NumberTheory.RFS.Tower.Hom T T)} (c:∀ d,Commute g (F.act d))
    (h:g.Sends N K) (h':g.Carries U V) :
    g.Sends (update F N U d) (update F K V d):=by
  apply h'.part h
  intro x hx
  rw [F.mem_shift, ← Hom.mul_apply, ← (c _).eq,Hom.mul_apply]
  exact h hx
variable {F}
lemma update_le (h:Steady F N) (hd:0≤d):update F N U d≤N :=
  U.part_le (h hd)
lemma Steady.update (h:Steady F N) (hu:F.Stable U) (d:ℝ) :
    Steady F (update F N U d) :=
  fun e he=>F.shift_le.mpr (sends_update F
    (fun f=>by unfold Commute SemiconjBy;rw [← F.add, ← F.add,add_comm])
    (F.shift_le.mp (h he)) (hu e))
lemma weighted_self (N:T.Lat) (A:T.Sub):Weighted N A N where
  lower _ _:=id
  upper _ hx:=⟨0,A.sg.zero_mem,N.zero_mem,by rwa [sub_zero]⟩
lemma Weighted.stay (h:Weighted N A R) (hu:A≤U)
    (hs:Steady F N) (hd:0≤d):Weighted (update F N U d) A R where
  lower _ hx hx':=Sub.mem_part_of_mem (h.lower hx hx') (hu hx)
  upper _ hx:=by
    obtain ⟨a,ha,hb,hc⟩:=h.upper (update_le hs hd hx)
    exact ⟨a,ha,Sub.mem_part_of_mem hb (hu ha),hc⟩
lemma Weighted.shift (h:Weighted N A R) (ha:F.Stable A) (d:ℝ) :
    Weighted (F.shift d N) A (F.shift d R) where
  lower _ hx hx':=h.lower (ha _ hx) hx'
  upper {x} hx:=by
    obtain ⟨x,rfl⟩:=F.act_surjective d x
    obtain ⟨a,h₁,h₂,h₃⟩:=h.upper ((F.act_mem_shift ..).mp hx)
    exact ⟨_,ha d h₁,F.sends_shift d _ h₂,by rw [← map_sub];exact F.sends_shift d _ h₃⟩
lemma Weighted.pay (h:Weighted N A R) (ha:F.Stable A) (hu:U≤A) (d:ℝ) :
    Weighted (update F N U d) A (F.shift d R) where
  lower _ hx hx':=U.le_part _ _ ((h.shift ha d).lower hx hx')
  upper _ hstart:=by
    obtain ⟨x,⟨hn,hx⟩,y,hy,rfl⟩:=Sub.mem_part.mp hstart
    obtain ⟨a,h₁,h₂,h₃⟩:=(h.shift ha d).upper hy
    exact ⟨x+a,A.sg.add_mem (hu hx) h₁,
      Sub.mem_part.mpr ⟨x,⟨hn,hx⟩,a,h₂,rfl⟩,by simpa⟩
structure Matches (F:T.Flow) (g:(OAI.NumberTheory.RFS.Tower.Hom T T)) (N K:T.Lat):Prop where
  comm d:Commute g (F.act d)
  sends:g.Sends N K
  back:g.Sends K N
  steady:Steady F K
namespace Matches
variable {g:(OAI.NumberTheory.RFS.Tower.Hom T T)} (m:Matches F g N K)
include m
lemma both (h:g.Carries U V) (h':g.Carries V U) (s:F.Stable V) (d) :
    Matches F g (update F N U d) (update F K V d) where
  comm:=m.comm
  sends:=sends_update F m.comm m.sends h
  back:=sends_update F m.comm m.back h'
  steady:=m.steady.update s d
lemma skip (h:∀ x,g x∈U) (hd:0≤d) :
    Matches F g (update F N U d) K where
  comm:=m.comm
  sends:=by
    intro x hx
    apply update_le (U:=U) m.steady hd
    exact sends_update F m.comm m.sends (fun _ _=>h _) hx
  back:=fun _ hx=>Sub.mem_part_of_mem (m.back hx) (h _)
  steady:=m.steady
end Matches
end Chi
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Filter Function Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Stage.Obj Tower
namespace Tower.Hom
variable {H:Stage} [H.Strict] {M:H.Motion} {T S:Tower M}
lemma iso_of_onto {L:T.Lat} {K:S.Lat} {f:(OAI.NumberTheory.RFS.Tower.Hom T S)} (hs:f.Sends L K)
    (ho:∀ y∈K, ∃ x∈L,f x=y)
    (hr:T.rank=S.rank):∃ e:(OAI.NumberTheory.RFS.Tower.Iso T S),e.hom=f:=by
  obtain ⟨e,h,-⟩:=Onto.iso ⟨hs,ho⟩ hr
  exact ⟨e,h⟩
end Tower.Hom
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Tower
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace StagePortal.Swing.TLink
variable {X:TowerFam M} {x:Tower N}
variable {l:S.TLink X x}
variable {F:∀ i,(X i).Flow} {F':x.Flow}
lemma Join.shift {L:X.Lats} {L':x.Lat} (h:l.Join L L')
    (maps:∀ a,l.Maps l (fun i=>(F i).act a) (F'.act a)) (t:ℝ) :
    l.Join (fun i=>(F i).shift t (L i)) (F'.shift t L'):=by
  obtain ⟨a,ha⟩:=((maps t).bounded.sends h.bound h.bound).exists
  obtain ⟨b,hb⟩:=((maps (-t)).bounded.sends h.bound h.bound).exists
  have bd:l.Bound (fun i=>(F i).shift t (L i)):=by
    refine (h.bound.down (-b)).between (h.bound.down a) ?_
      (ha.mono fun i=>(F i).shift_le.mpr)
    filter_upwards [hb] with i hi
    have hh:=hi.down (-b)
    simp only [Lat.down_down,add_neg_cancel,Lat.down_zero] at hh
    exact fun _ hx=>hh hx
  refine join_iff.mpr ⟨bd,le_antisymm ?_ ?_⟩
  · intro y hy
    exact (maps (-t)).sends bd.join h (.of_forall fun _ _ hy=>hy) hy
  · exact F'.shift_le.mpr ((maps t).sends h bd.join (.of_forall fun i=>(F i).sends_shift ..))
lemma reads_response
    (maps:∀ a,l.Maps l (fun i=>(F i).act a) (F'.act a))
    {U:X.Subs} (h:∀ᶠ i in s.filter,(F i).Stable (U i))
    (h':F'.Stable (l.sub U)) :
    s.Reads (fun i=>(M i).unit*(F i).response (U i)) (N.unit*F'.response (l.sub U)):=by
  have e:=l.join_root.reads_sub_idx (l.join_root.shift maps 1) U
  rw [F'.idx_shift_one h'] at e
  exact e.congr' (h.mono fun i hi=>congrArg _ ((F i).idx_shift_one hi _))
end StagePortal.Swing.TLink
end OAI.NumberTheory.RFS
end
section
section
section
namespace OAI.NumberTheory.RFS.Blocks
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
universe u
variable {L:Type u} [RankLat L] {ι:Type} [Fintype ι] (b:Blocks L ι)
section
variable {D:Set L} (hD:IsBasisLattice D) (hb:∀ i,b.block i∈D)
include hD hb
lemma glue_mem {A:ι→L} (h:∀ i,A i∈D):b.glue A∈D :=
  hD.supClosed.iSup_mem hD.bot_mem fun i=>hD.infClosed (hb i) (h i)
lemma mask_mem (s:Set ι):b.mask s∈D :=
  hD.supClosed.iSup_mem hD.bot_mem fun i=>hD.supClosed.iSup_mem hD.bot_mem fun _=>hb i
lemma grade_mem [LinearOrder ι] {X} (h:X∈D):b.grade X∈D :=
  b.glue_mem hD hb fun _=>hD.supClosed (b.mask_mem hD hb _) h
end
variable [FlagTheory.{u}]
lemma simple_mix {x:ι→F L} (hx:∀ i,Simple (x i)):Simple (b.mix x):=by
  refine ((Set.Finite.pi' fun i=>(hx i).finite).image b.glue).subset ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨_,fun i=>⟨t,rfl⟩,(cut_mix ..).symm⟩
lemma simple_flag (s:ι→ℝ):Simple (b.flag s) :=
  b.simple_mix fun _=>simple_anchor _
lemma simple_add {x} (hx:Simple x) (s):Simple (b.add x s) :=
  b.simple_mix fun _=>hx.shift _
lemma simple_grF [LinearOrder ι] {x} (hx:Simple x):Simple (b.grF x) :=
  hx.push b.grade_grade.toPush
variable {D:Set L} (hD:IsBasisLattice D) (hb:∀ i,b.block i∈D)
include hD hb
lemma simpleOn_mix {x:ι→F L} (hx:∀ i,SimpleOn D (x i)):SimpleOn D (b.mix x):=by
  refine ⟨b.simple_mix fun i=>(hx i).simple,fun t => ?_⟩
  rw [cut_mix]
  exact b.glue_mem hD hb fun i=>(hx i).mem t
lemma simpleOn_flag (s:ι→ℝ):SimpleOn D (b.flag s) :=
  b.simpleOn_mix hD hb fun _=>hD.simpleOn_anchor _
lemma simpleOn_add {x} (hx:SimpleOn D x) (s):SimpleOn D (b.add x s) :=
  b.simpleOn_mix hD hb fun _=>hx.shift _
variable [LinearOrder ι]
lemma simpleOn_grF {x} (hx:SimpleOn D x):SimpleOn D (b.grF x) :=
  hx.push b.grade_grade.toPush fun _=>b.grade_mem hD hb
lemma simpleOn_step (s) {T:F L→F L} (hT:∀ x,SimpleOn D x→SimpleOn D (T x))
    {x} (hx:SimpleOn D x):SimpleOn D (b.step s T x):=by
  have hx':=b.simpleOn_add hD hb hx s
  exact b.simpleOn_add hD hb (b.simpleOn_grF hD hb (hx'.chord (hT _ hx') hD.toIsSublattice _)) _
end OAI.NumberTheory.RFS.Blocks
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Terminal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u
variable [FlagTheory.{u}]
variable {n k:ℕ} {L M:Type u} [RankLat L] [RankLat M] {m:Meter (F L)}
variable {moves:Moves n k} {d:ℝ} {S H:F L}
lemma act_trim (m:Meter (F L)) (g:Gate) (a x:F L) :
    m.act g (trim a x)=trim (m.act g a) (m.act g x):=by
  have h:=(m.action g).embed
  unfold trim Meter.act gateAct
  rw [h.push_sup,h.push_inf,h.toPush.push_shift,h.toPush.push_shift]
namespace Projection
variable (p:Projection m moves M d)
lemma dist_le (x y:F L):dist (p.showFlag x) (p.showFlag y) ≤ √d*dist x y:=by
  simpa only [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using
    (p.grade.toPush.lipschitz_push (Y:=F M)).dist_le_mul x y
lemma matched (step:Step n k) (b:Bool) {x y}
    (h:∀ g∈moves step b,m.act g x=y) :
    (p.link step b).Match (p.showFlag x) (p.showFlag y):=by
  intro t
  rw [p.grade.toPush.cut_push,p.grade.toPush.cut_push]
  exact p.free step b (fun g hg=>by rw [← h g hg];exact ((m.action g).toPush.cut_push ..).symm)
end Projection
namespace Schedule
variable (s:Schedule m moves S) (p:Projection m moves M d)
abbrev C (j i):=trim (s.A j) (s.D j i)
lemma step_C (j i b g) (hg:g∈moves (j,i) b) :
    m.act g (s.C j (side i b))=s.C j i.castSucc:=by
  rw [C,act_trim,s.step_A j i b g hg,s.step_D j i b g hg]
lemma short (j i b) :
    (p.link (j,i) b).Short
      (shift (p.showFlag (s.A j)) (-cutoff)) (shift (p.showFlag (s.A j)) (-cutoff))
      (p.showFlag (s.C j (side i b))) (p.showFlag (s.C j i.castSucc)) width:=by
  have h (a):p.showFlag (s.C j a)∈Icc (shift (p.showFlag (s.A j)) (-cutoff))
      (shift (shift (p.showFlag (s.A j)) (-cutoff)) width):=by
    rw [shift_shift,show -cutoff+width=cutoff by unfold width;ring,
      Projection.showFlag,pushF, ← p.grade.toPush.push_shift, ← p.grade.toPush.push_shift]
    exact ⟨p.grade.toPush.push_mono le_sup_right,p.grade.toPush.push_mono
      (sup_le inf_le_right (monotone_shift _ (by linarith [cutoff_pos])))⟩
  exact ⟨width_pos.le,(p.matched _ b (s.step_A j i b)).shift _,
    p.matched _ b (s.step_C j i b),h _,h _⟩
lemma step_bound (invariant:Invariant m moves H) {x y:F M}
    (hx:SimpleOn p.dom x) (hy:SimpleOn p.dom y)
    {r} (gap:dist x (p.showFlag H)≤r) (j:Fin n) (i:Fin k) :
    pair x (p.showFlag (s.D j i.castSucc)) - pair x (p.showFlag (s.D j i.succ)) ≤
      width*(∑ b,(p.link (j,i) b).cost x y)+2*(r * √d*tail):=by
  have change_trim:pair x (p.showFlag (s.C j i.castSucc)) - pair x (p.showFlag (s.C j i.succ)) ≤
      width * ∑ b,(p.link (j,i) b).cost x y:=by
    have f:=(abs_le.mp ((s.short p j i false).bound hx hy)).2
    have t:=(abs_le.mp ((s.short p j i true).bound hx hy)).1
    rw [side_false] at f
    rw [side_true] at t
    rw [Fintype.sum_bool]
    linarith
  have four (a) :
      |cross x (p.showFlag H) (p.showFlag (s.D j a)) (p.showFlag (s.C j a))| ≤ r * √d*tail:=by
    rw [mul_assoc]
    exact (abs_cross_le ..).trans (mul_le_mul gap ((p.dist_le ..).trans
      (mul_le_mul_of_nonneg_left (s.tail_le j a) (Real.sqrt_nonneg d)))
      dist_nonneg (dist_nonneg.trans gap))
  obtain ⟨g,hg⟩:=s.exists_move j i true
  have gate (z) :
      pair (p.showFlag (m.act g H)) (p.showFlag (m.act g z)) =
        pair (p.showFlag H) (p.showFlag z):=p.gate ..
  rw [invariant _ _ _ hg] at gate
  have gD:=gate (s.D j (side i true))
  have gC:=gate (s.C j (side i true))
  rw [s.step_D j i true g hg,side_true] at gD
  rw [s.step_C j i true g hg,side_true] at gC
  have f:=(abs_le.mp (four i.castSucc)).2
  have t:=(abs_le.mp (four i.succ)).1
  rw [cross_eq,gC,gD] at f
  rw [cross_eq] at t
  linarith only [f,t,change_trim]
variable {p}
lemma carries_bound (invariant:Invariant m moves H)
    {r value} (h:p.Carries S (p.showFlag H) r value) :
    value≤pair (p.showFlag H) (p.showFlag (s.T (Fin.last n))) -
      pair (p.showFlag H) (p.showFlag (s.T 0)) +
      n*k*(2*(r * √d*tail))+r * √d * √n:=by
  obtain ⟨x,y,hx,hy,gap,credit⟩:=h
  let f z:=pair x (p.showFlag z)
  let bill step := ∑ b,(p.link step b).cost x (y step)
  let err:=2*(r * √d*tail)
  have block (j:Fin n) :
      f (s.T j.castSucc) - f (s.T j.succ)≤width*(∑ i,bill (j,i))+k*err - f S:=by
    have a:f (s.D j 0) - f (s.D j (Fin.last k))≤width*(∑ i,bill (j,i))+k*err:=by
      rw [← sum_steps (fun i=>f (s.D j i)),show (k:ℝ)*err = ∑ _:Fin k,err by simp,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _=>s.step_bound p invariant hx (hy _) gap j i
    have b:f (s.D j (Fin.last k))+f S≤f (s.T j.succ):=by
      rw [← s.renew j]
      unfold f Projection.showFlag
      rw [p.add (s.ch_D _ _) s.ch_S,pair_comm,pair_comm x _,pair_comm x _]
      exact pair_cadd ..
    rw [s.start] at a
    linarith only [a,b]
  have total:f (s.T 0) - f (s.T (Fin.last n)) ≤
      width*(∑ step,bill step)+n*(k*err) - n*f S:=by
    have a:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>block j)
    rw [sum_steps (fun j=>f (s.T j)),Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum] at a
    rw [Fintype.sum_prod_type]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using a
  have four:cross x (p.showFlag H) (p.showFlag (s.T (Fin.last n)))
      (p.showFlag (s.T 0))≤r * √d * √n:=by
    rw [mul_assoc]
    exact (cross_le ..).trans (mul_le_mul gap ((p.dist_le ..).trans
      (mul_le_mul_of_nonneg_left s.span (Real.sqrt_nonneg d)))
      dist_nonneg (dist_nonneg.trans gap))
  rw [cross_eq] at four
  dsimp only [f,err] at total
  apply credit.trans
  change n*pair x (p.showFlag S) - width * ∑ step,bill step≤_
  linarith only [four,total]
end Schedule
end Terminal
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Terminal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u
variable [FlagTheory.{u}]
variable {n k:ℕ} {L M:Type u} [RankLat L] [RankLat M] {m:Meter (F L)}
variable {moves:Moves n k} {d:ℝ} {S H:F L}
open Filter Topology
structure Family (m:Meter (F L)) (moves:Moves n k) where
  d:ℝ
  pos:0<d
  M:Type u
  [rankLat:RankLat M]
  proj:Nat.Primes→Projection m moves M d
  limit (x y) :
    Tendsto (fun q=>dist ((proj q).showFlag x) ((proj q).showFlag y)^2)
      cofinite (𝓝 (d*dist x y^2))
instance rinst63a06e90:rankInstanceType (@Family.rankLat) := @Family.rankLat
namespace Projection
def Won (p:Projection m moves M d) (S H:F L) (v:ℝ):Prop :=
  p.Carries S (p.showFlag H) (√d) (v*d)
end Projection
def Winnable {α:Type*} (m:Meter (F L)) (moves:Moves n k) (S:F L)
    (leaf:α→F L) (good:α→Prop) (v:ℝ):Prop :=
  ∀ req:Finset α, ∃ f:Family m moves, ∀ a∈req,good a →
    ∀ᶠ q in cofinite,(f.proj q).Won S (leaf a) v
end Terminal
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Real
universe u
variable [FlagTheory.{u}] {L:Type u} [RankLat L]
def heat (a:ℝ) (x:F L):F L:=rescore (fun t=>exp (a*t)/a) x
omit [FlagTheory.{u}] in
lemma heatFn_mono (a:ℝ):Monotone (fun t=>exp (a*t)/a):=by
  intro t s h
  rcases le_total 0 a with h'|h'
  · exact div_le_div_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h h')) h'
  · exact div_le_div_of_nonpos_of_le h' (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h h'))
def pot (a:ℝ) (x:F L) (U:L):ℝ:=pair (indic U) (heat a x)
def mass (a:ℝ) (x:F L) (U:L):ℝ:=a*pot a x U
variable (a:ℝ) {x y:F L}
lemma heat_mem {S} (hs:MaxFlat S) (hx:x∈S) (cx:Capped x) :
    heat a x∈S:=hs.rescore_mem (heatFn_mono a) hx cx
lemma heat_lives {D} (hx:Lives D x) (cx:Capped x):Lives D (heat a x) :=
  hx.rescore (heatFn_mono a) cx
lemma ae_heat {S μ} (hs:MaxFlat S) (m:ScoreLaw S μ) (hx:x∈S) (cx:Capped x) :
    ∀ᵐ ω ∂μ,ω (heat a x)=exp (a*ω x)/a :=
  m.ae_rescore hs (heatFn_mono a) (by fun_prop) hx cx
lemma pot_supermod (x:F L):Supermod (pot a x):=by
  intro U V
  unfold pot indic
  rw [ind_inf,ind_sup]
  exact pair_supermod ..
lemma pot_mono (cx:Capped x) (cy:Capped y) (h:x≤y) (I:Seg L) :
    I.d (pot a x)≤I.d (pot a y):=by
  have hp:=pair_mono_diff (ind_mono (X:=F L) I.fst_le_snd)
    (show heat a x≤heat a y from rescore_mono (heatFn_mono a) cx cy h)
  exact hp
lemma pot_shift (cx:Capped x) (s:ℝ) (U:L) :
    pot a (shift x s) U=exp (a*s)*pot a x U:=by
  obtain ⟨S,hs,hx,-⟩:=exists_maxFlat_pair x x
  obtain ⟨μ,m⟩:=hs.scores
  have he:heat a (shift x s)=dil (exp (a*s)) (heat a x):=by
    have hs':=hs.shift_mem hx s
    refine m.eq_of_ae hs (heat_mem a hs hs' (cx.shift _))
      (hs.flat.dil_mem (heat_mem a hs hx cx) _) ?_
    filter_upwards [ae_heat a hs m hs' (cx.shift _),m.ae_shift hx s,
      m.ae_dil (heat_mem a hs hx cx) (exp_pos (a*s)).le,ae_heat a hs m hx cx]
      with ω h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄,mul_add,exp_add]
    ring
  unfold pot
  rw [he,pair_dil_right (exp_pos _).le]
lemma d_pot_shift (cx:Capped x) (s:ℝ) (I:Seg L) :
    I.d (pot a (shift x s))=exp (a*s)*I.d (pot a x):=by
  simp [Seg.d,pot_shift a cx,mul_sub]
lemma d_mass (x:F L) (I:Seg L) :
    I.d (mass a x)=a*I.d (pot a x):=by simp [Seg.d,mass,mul_sub]
lemma d_mass_shift (cx:Capped x) (s:ℝ) (I:Seg L) :
    I.d (mass a (shift x s))=exp (a*s)*I.d (mass a x):=by
  rw [d_mass,d_mass,d_pot_shift a cx,mul_left_comm]
variable {a:ℝ}
lemma mass_eq {S μ} (hs:MaxFlat S) (m:ScoreLaw S μ) (hx:x∈S) (cx:Capped x)
    {U:L} (hu:indic U∈S) (ha:a≠0) :
    mass a x U = ∫ ω,ω (indic U)*exp (a*ω x) ∂μ:=by
  have h:=m.integral_mul hu (heat_mem a hs hx cx)
  rw [one_mul] at h
  unfold mass pot
  rw [← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_heat a hs m hx cx] with ω e
  rw [e]
  field_simp
lemma int_mass {S μ} (hs:MaxFlat S) (m:ScoreLaw S μ) (hx:x∈S) (cx:Capped x)
    {U:L} (hu:indic U∈S) (a:ℝ) :
    Integrable (fun ω=>ω (indic U)*exp (a*ω x)) μ:=by
  exact m.int_two hs hu hx (inCap_ind _).capped cx (f:=fun u v=>u*exp (a*v))
    (by fun_prop)
lemma d_mass_mono (ha:0≤a) (cx:Capped x) (cy:Capped y) (h:x≤y) (I:Seg L) :
    I.d (mass a x)≤I.d (mass a y):=by
  rw [d_mass,d_mass]
  exact mul_le_mul_of_nonneg_left (pot_mono a cx cy h I) ha
lemma d_mass_anti (ha:a≤0) (cx:Capped x) (cy:Capped y) (h:x≤y) (I:Seg L) :
    I.d (mass a y)≤I.d (mass a x):=by
  rw [d_mass,d_mass]
  exact mul_le_mul_of_nonpos_left (pot_mono a cx cy h I) ha
lemma mass_zero (ha:a≠0):mass a (0:F L)=len:=by
  ext U
  obtain ⟨S,hs,hx,hu⟩:=exists_maxFlat_pair (0:F L) (indic U)
  obtain ⟨μ,m⟩:=hs.scores
  rw [mass_eq hs m hx capped_zero hu ha]
  calc
    _ = ∫ ω,ω (indic U) ∂μ:=by
      apply integral_congr_ae
      filter_upwards [m.ae_zero] with ω e
      simp [e]
    _=_:=by rw [m.integral hu,one_mul,len_ind]
lemma d_mass_anchor (ha:a≠0) (t:ℝ) (I:Seg L) :
    I.d (mass a (anchor t))=exp (a*t)*I.d len:=by
  rw [anchor,d_mass_shift _ capped_zero,mass_zero ha]
lemma mass_strict (ha:a≠0) (cx:Capped x):StrictMono (mass a x):=by
  intro U V huv
  let I:Seg L:=Seg.mk huv.le
  have hp (t):0<I.d (mass a (anchor t)):=by
    rw [d_mass_anchor ha]
    exact mul_pos (exp_pos _) (sub_pos.mpr (strictMono_len huv))
  rw [← sub_pos]
  change 0<I.d (mass a x)
  obtain ⟨l,u,h₁,h₂⟩:=(show Capped x from cx)
  rcases le_total 0 a with h|h
  · exact (hp l).trans_le (d_mass_mono h (capped_anchor _) cx h₁ _)
  · exact (hp u).trans_le (d_mass_anti h cx (capped_anchor _) h₂ _)
lemma mass_bot (a:ℝ) (x:F L):mass a x ⊥ = 0:=by
  rw [mass,pot,show indic (⊥ : L)=0 from ind_bot,pair_zero_left,mul_zero]
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower
variable {H:Stage} {M:H.Motion}
structure Heater (X:Type*) [Flags X] (T:Tower M) where
  red:Obj X→T.Sub
  mono:Monotone red
  rank (a):(red a).rank=len a
  bot:red ⊥ = ⊥
  top:red ⊤ = ⊤
namespace Heater
variable {X:Type*} [Flags X] {T:Tower M} (r:Heater X T)
def heat (x:X) (L:T.Lat):T.Lat :=
  Classical.epsilon fun N=>∀ K,N≤K ↔
    ∀ t,L.sg⊓(r.red (cut x t)).sg≤(K.down t).sg
section
variable (g:Levels) (x:X) (L:T.Lat)
def run:Fin (g.n+1)→T.Lat :=
  Fin.induction L (fun i=>(r.red (cut x (g i.succ))).move (g.jump i))
lemma run_zero:r.run g x L 0=L:=rfl
lemma run_succ (i:Fin g.n):r.run g x L i.succ =
    (r.red (cut x (g i.succ))).move (g.jump i) (r.run g x L i.castSucc):=by
  rw [run,Fin.induction_succ,run]
lemma run_le (i):r.run g x L i≤L:=by
  induction i using Fin.induction with
  | zero=>rw [run_zero]
  | succ i ih =>
    rw [run_succ]
    exact (Tower.Sub.move_le _ (g.jump_pos i).le _).trans ih
lemma kept (i) :
    L.sg⊓(r.red (cut x (g i))).sg≤(r.run g x L i).sg:=by
  induction i using Fin.induction with
  | zero=>rw [run_zero];exact inf_le_left
  | succ i ih =>
    rw [run_succ]
    intro z hz
    refine Tower.Sub.mem_move_of_mem (ih ⟨hz.1, ?_⟩) hz.2
    exact r.mono (antitone_cut x (g.lt_succ i).le) hz.2
private lemma down_le_down_iff {P Q:T.Lat} {s t:ℝ} :
    P.down s≤Q.down t↔P≤Q.down (t - s):=by
  constructor
  · intro h
    simpa [Lat.down_down,sub_eq_add_neg] using Lat.down_mono (-s) h
  · intro h
    simpa [Lat.down_down] using Lat.down_mono s h
lemma anti (K:T.Lat) :
    Antitone fun i=>r.run g x L i≤K.down (g i):=by
  apply Fin.antitone_iff_succ_le.mpr
  intro i h
  rw [run_succ] at h
  simpa [down_le_down_iff,Levels.jump] using (Tower.Sub.down_le_move ..).trans h
variable {g x} [CutTheory X]
lemma run_last (p:g.Supports x) (K:T.Lat) :
    (r.run g x L (.last _)).down (-g.hi)≤K ↔
    ∀ t,L.sg⊓(r.red (cut x t)).sg≤(K.down t).sg:=by
  rw [← K.down_zero,down_le_down_iff,Lat.down_zero,zero_sub,neg_neg]
  constructor
  · intro h t
    rcases p.exists_eq t with e | ⟨i,le,e⟩
    · rw [e,r.bot]
      exact le_trans inf_le_right bot_le
    rw [e]
    exact (r.kept ..).trans (Lat.sg_le_sg.mpr <|
      (r.anti g x L K (Fin.le_last i) h).trans (K.down_anti le))
  · intro h
    suffices ∀ i,r.run g x L i≤K.down (g i) from this _
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [run_zero]
      specialize h g.lo
      rw [p.lo le_rfl,r.top] at h
      exact fun _ hz=>h ⟨hz,trivial⟩
    | succ i ih =>
      rw [run_succ]
      apply Lat.sg_le_sg.mp
      refine sup_le (le_trans (inf_le_inf (Lat.sg_le_sg.mpr (r.run_le ..)) le_rfl) (h _)) ?_
      rw [Lat.sg_le_sg,down_le_down_iff]
      simpa [Levels.jump]
end
variable [CutTheory X] [ScoreTheory X] {g:Levels} {x y:X} {L K:T.Lat}
lemma heat_le (hx:Simple x):r.heat x L≤K ↔
    ∀ t,L.sg⊓(r.red (cut x t)).sg≤(K.down t).sg:=by
  obtain ⟨g,p⟩:=hx.levels
  exact Classical.epsilon_spec
    (p:=fun N=>∀ K,N≤K ↔ ∀ t,L.sg⊓(r.red (cut x t)).sg≤(K.down t).sg)
    ⟨_,r.run_last L p⟩ K
lemma run_eq (p:g.Supports x) (L) :
    r.run g x L (.last _)=(r.heat x L).down g.hi:=by
  have h:=eq_of_forall_ge_iff fun K=>(r.run_last L p K).trans (r.heat_le p.simple).symm
  rw [← h,Lat.down_down,neg_add_cancel,Lat.down_zero]
lemma heat_mono (hx:Simple x) (hy:Simple y) (le:x≤y) (h:L≤K) :
    r.heat x L≤r.heat y K :=
  (r.heat_le hx).mpr fun t=>le_trans
    (inf_le_inf (Lat.sg_le_sg.mpr h) (Tower.Sub.sg_le_sg.mpr (r.mono (le_iff_cut.mp le t))))
    ((r.heat_le hy).mp le_rfl t)
private lemma down_le_iff {s:ℝ}:L.down s≤K↔L≤K.down (-s):=by
  rw [← K.down_zero,down_le_down_iff,zero_sub,Lat.down_zero]
lemma heat_shift (hx:Simple x) (s L) :
    r.heat (shift x s) L=(r.heat x L).down (-s):=by
  refine eq_of_forall_ge_iff fun K => ?_
  rw [r.heat_le (hx.shift _),down_le_iff,neg_neg,r.heat_le hx]
  constructor
  · intro h t;simpa [cut_shift,Lat.down_down] using h (s+t)
  · intro h t;simpa [cut_shift,Lat.down_down] using h (t - s)
lemma heat_down (hx:Simple x) (L:T.Lat) (s) :
    r.heat x (L.down s)=(r.heat x L).down s:=by
  obtain ⟨g,p⟩:=hx.levels
  have e (i):r.run g x (L.down s) i=(r.run g x L i).down s:=by
    induction i using Fin.induction with
    | zero=>rfl
    | succ i ih=>rw [run_succ,run_succ,ih,Tower.Sub.move_down]
  have e':=congrArg (fun K:T.Lat=>K.down (-g.hi)) (e (.last _))
  simpa [run_eq _ p,Lat.down_down] using e'
lemma heat_zero (L:T.Lat):r.heat 0 L=L:=by
  refine eq_of_forall_ge_iff fun K=>(r.heat_le simple_zero).trans ⟨?_,?_⟩
  · intro h
    specialize h 0
    simp only [Lat.down_zero,cut_zero,ite_eq_left le_rfl,r.top] at h
    exact fun _ hz=>h ⟨hz,trivial⟩
  · intro h t
    rw [cut_zero]
    split
    · rename_i ht
      have h':K.down 0≤K.down t:=K.down_anti ht
      rw [Lat.down_zero] at h'
      exact le_trans inf_le_left (Lat.sg_le_sg.mpr (h.trans h'))
    · rw [r.bot];exact le_trans inf_le_right bot_le
private lemma idx_eq (p:g.Supports x) (L) (a) :
    (r.red a).idx (r.heat x L) L =
    g.lo*len a + ∑ i:Fin g.n,(g.jump i*len a -
      (r.red a).idx (r.run g x L i.castSucc) (r.run g x L i.succ)):=by
  let f i:=(r.red a).idx (r.run g x L i) L
  have diff i j:(r.red a).idx (r.run g x L i) (r.run g x L j)=f i - f j :=
    (eq_sub_iff_add_eq).mpr ((r.red a).idx_add ..)
  simp only [diff,Finset.sum_sub_distrib, ← Finset.sum_mul,g.sum_jump]
  have hf:f 0=0:=by simp [f,run_zero]
  have e:len a*g.hi+f (.last _)=(r.red a).idx (r.heat x L) L:=by
    simp only [f,r.run_eq p, ← r.rank a]
    rw [← Tower.Sub.idx_down _ (r.heat x L),Tower.Sub.idx_add]
  linarith [Fin.sum_univ_castSucc f,Fin.sum_univ_succ f]
lemma le_idx (hx:Simple x) (L) (a) :
    pair x (ind a)≤(r.red a).idx (r.heat x L) L:=by
  obtain ⟨g,p⟩:=hx.levels
  rw [r.idx_eq p,p.pair_ind_eq]
  gcongr with i
  rw [run_succ,le_sub_comm, ← mul_sub,mul_comm, ← r.rank a, ← r.rank (_⊓a)]
  exact Tower.Sub.idx_move_le (r.mono inf_le_left) (r.mono inf_le_right) (g.jump_pos i).le _
lemma idx_heat (hx:Simple x) (L):(r.heat x L).idx L=len x:=by
  obtain ⟨g,p⟩:=hx.levels
  rw [← Tower.Sub.idx_top, ← r.top,r.idx_eq p,p.len_eq, ← total_obj]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [run_succ,Tower.Sub.idx_move (r.mono le_top) (g.jump_pos i).le,rank,rank]
  ring
lemma len_heat (hx:Simple x) (L):len (r.heat x L)=len x+len L :=
  sub_eq_iff_eq_add.mp (by rw [← Lat.idx_eq,r.idx_heat hx])
lemma heat_cadd [H.Strict] {D:Set (Obj X)}
    (hx:SimpleOn D x) (hy:SimpleOn D y) (hD:IsSublattice D)
    (hs:∀ a∈D, ∀ b∈D,L.sg⊓(r.red (a⊔b)).sg =
      (L.sg⊓(r.red a).sg)⊔(L.sg⊓(r.red b).sg)) :
    r.heat (cadd x y) L=r.heat y (r.heat x L):=by
  apply eq_of_len_eq
  · apply (r.heat_le (hx.simple.cadd hy.simple)).mpr
    intro t
    refine (hx.simple.rec_cut_cadd y t (fun a=>a∈D∧L.sg⊓(r.red a).sg≤_) ?_ ?_).2
    · intro s
      refine ⟨hD.infClosed (hx.mem _) (hy.mem _), ?_⟩
      have e:=(r.heat_le (L:=(r.heat x L).down s) hy.simple).mp le_rfl (t-s)
      rw [r.heat_down hy.simple,Lat.down_down,add_sub_cancel] at e
      refine le_trans (le_inf ?_ ?_) e
      · exact le_trans (inf_le_inf le_rfl (Tower.Sub.sg_le_sg.mpr (r.mono inf_le_left)))
          ((r.heat_le hx.simple).mp le_rfl s)
      · exact le_trans inf_le_right (r.mono inf_le_right)
    · rintro a b ⟨ha,h⟩ ⟨hb,k⟩
      rw [hs a ha b hb]
      exact ⟨hD.supClosed ha hb,sup_le h k⟩
  · rw [r.len_heat (hx.simple.cadd hy.simple),r.len_heat hy.simple,r.len_heat hx.simple,
      len_cadd,add_comm (len x),add_assoc]
end Heater
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory Filter
variable {X:Type*} [Flags X] {x y:X}
lemma isCompl_cut (h:cadd x y=0) {t:ℝ} (ht:displ 0 x {t}=0) :
    IsCompl (cut x t) (cut y (-t)):=by
  obtain ⟨S,hs,hx,hy⟩:=exists_maxFlat_pair x y
  obtain ⟨μ,m⟩:=hs.scores
  have ne:∀ᵐ w ∂μ,w x≠t:=by
    rw [ae_iff];simp_rw [not_ne_iff]
    change μ ((fun w=>w x) ⁻¹' {t})=0
    rw [← Measure.map_apply (measurable_pi_apply x) (measurableSet_singleton t),m.map_eval hx]
    simpa
  have a:=hs.cut_mem hx t
  have b:=hs.cut_mem hy (-t)
  have e:∀ᵐ w ∂μ,w x+w y=0:=by
    filter_upwards [m.ae_cadd hx hy,m.ae_zero] with w e z
    rwa [h,z,eq_comm] at e
  have r:∀ᵐ w ∂μ,(w∈seen (cut x t)↔w∉seen (cut y (-t))):=by
    filter_upwards [m.seen_cut hx t,m.seen_cut hy (-t),e,ne] with w s u e ne
    refine s.trans (Iff.trans ?_ (not_congr u).symm)
    rw [not_le];constructor <;> intro <;> rcases ne.lt_or_gt with h|h <;> linarith
  refine IsCompl.of_eq (bot_unique ?_) (top_unique ?_)
  · apply (m.seen_le_iff hs (hs.patch.inf_mem a b) hs.patch.bot_mem).mp
    refine (m.seen_inf a b).subset.trans ?_
    exact r.mono fun _ rw h=>(rw.mp h.1 h.2).elim
  · apply (m.seen_le_iff hs hs.patch.top_mem (hs.patch.sup_mem a b)).mp
    refine EventuallySubset.trans ?_ (m.seen_sup a b).superset
    exact r.mono fun _ rw _=>(or_iff_not_imp_right).mpr rw.mpr
variable {I J:Set ℕ}
def Chamber.back (c:Chamber):Chamber:=⟨c.gate, -c.vec⟩
lemma Chamber.On.back {c:Chamber} (hc:c.On I):c.back.On I :=
  ⟨hc.gate,by simpa [Chamber.back] using hc.support⟩
namespace Meter
variable (m:Meter X)
lemma cadd_back (c:Chamber):cadd (m.eval c) (m.eval c.back)=0:=by
  simp only [eval,Chamber.back,act, ← gateAct_cadd, ← dial_add,add_neg_cancel,m.dial_zero,
    gateAct_zero]
def Level (I:Set ℕ) (u:Obj X):Prop:=∃ x,m.Ch I x ∧ ∃ t,cut x t=u
lemma level_bot:m.Level I ⊥ := ⟨_,m.ch_zero I,1,by simp [cut_zero]⟩
lemma level_top:m.Level I ⊤ := ⟨_,m.ch_zero I,0,by simp [cut_zero]⟩
variable {m} {u v:Obj X}
lemma Ch.level (hx:m.Ch I x) (t):m.Level I (cut x t):=⟨_,hx,t,rfl⟩
lemma Level.mono (hu:m.Level I u) (h:I ⊆ J):m.Level J u :=
  let ⟨_,hx,t,e⟩:=hu;⟨_,hx.mono h,t,e⟩
lemma Level.len_inf (hu:m.Level I u) (hv:m.Level J v)
    (hr:rate X=1) (d:Disjoint I J):len (u⊓v)=len u*len v:=by
  obtain ⟨_,hx,s,rfl⟩:=hu
  obtain ⟨_,hy,t,rfl⟩:=hv
  exact hx.len_inf hy hr d s t
lemma Ch.exists_opp (hx:m.Ch I x):∃ y,m.Ch I y∧Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x y=0:=by
  obtain ⟨c,hc,rfl⟩:=hx
  exact ⟨_,m.ch_eval hc.back,m.cadd_back c⟩
lemma Ch.displ_singleton (hx:m.Ch I x) (hne:x≠0) (t:ℝ) :
    displ 0 x {t}=0:=by
  obtain ⟨c,_,rfl⟩:=hx
  have h:(varianceBits c.vec).toNNReal≠0:=by
    intro h
    have e:varianceBits c.vec=0:=by
      rw [← Real.coe_toNNReal _ (varianceBits_nonneg _),h];norm_cast
    exact hne (size_eq_zero.mp (sq_eq_zero_iff.mp (by rw [size_eval_sq,e,mul_zero])))
  have:=nullSingletonClass_gaussianReal (μ:=0) h
  rw [law_eval]
  simp
lemma Ch.complements (hx:m.Ch I x) :
    ∃ f:ℝ→Obj X,Monotone f∧(∀ t,m.Level I (f t)) ∧ ∀ t,IsCompl (cut x t) (f t):=by
  by_cases hn:x=0
  · subst x
    refine ⟨fun t=>if t≤0 then ⊥ else ⊤, ?_,fun t => ?_,fun t => ?_⟩
    · intro s t h;dsimp only;split_ifs <;> simp;linarith
    · dsimp only;split
      · exact m.level_bot
      · exact m.level_top
    · rw [cut_zero];dsimp only;split <;> exact IsCompl.of_eq (by simp) (by simp)
  obtain ⟨y,hy,e⟩:=hx.exists_opp
  exact ⟨_,fun _ _ h=>antitone_cut y (neg_le_neg h),fun _=>hy.level _,
    fun _=>isCompl_cut e (hx.displ_singleton hn _)⟩
lemma Level.exists_compl (hu:m.Level I u):∃ v,m.Level I v∧IsCompl u v:=by
  obtain ⟨_,hx,t,rfl⟩:=hu
  obtain ⟨_,_,l,c⟩:=hx.complements
  exact ⟨_,l t,c t⟩
lemma Ch.level_round (hx:m.Ch I x) (g:Levels) :
    SimpleOn {u | m.Level I u} (g.round x):=by
  have p:=g.supports_round x
  exact ⟨p.simple,p.cases_cut m.level_top m.level_bot
    (fun _=>by rw [g.cut_round];exact hx.level _)⟩
lemma Ch.opp_round (hx:m.Ch I x) (g:Levels) :
    ∃ y,SimpleOn {u | m.Level I u} y∧Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd (g.round x) y=0:=by
  obtain ⟨f,hf,l,c⟩:=hx.complements
  let d (i:Fin g.mirror.n):=f (g i.rev.succ)
  have a:Antitone d:=fun _ _ h =>
    hf (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr (Fin.rev_le_rev.mpr h)))
  have p:=g.mirror.supports_flag d
  refine ⟨_,⟨p.simple,p.cases_cut m.level_top m.level_bot
    (fun _=>by rw [g.mirror.cut_flag a];exact l _)⟩,?_⟩
  apply Levels.Mirror.cadd_eq (g:=g)
  exact ⟨g.supports_round x,p,fun i=>by
    rw [g.cut_round,g.mirror.cut_flag a]
    simpa [d] using c (g i.succ)⟩
end Meter
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Rare
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {X:Type*} [Flags X] (m:Meter X)
variable {P R C:Type*} {x y:TapeBits→P} {r:TapeBits→R} {c:TapeBits→C}
private lemma recoded (q:Reg P) (g:Gate) (e:∀ w,x (g w)=q w) :
    m.read x=gateAct m.action g (m.dial (ones q.bits)):=by
  have e':x=fun w=>q (g⁻¹ w):=funext fun w=>by rw [← e];simp
  exact m.read_eq (e'.symm ▸ q.balanced.gate g⁻¹) (q.presents e)
lemma dist_payload (h:Balanced (fun w=>(x w,r w,c w)))
    (p:Equiv.Perm (P×R×C))
    (ep:∀ w,(y w,r w,c w)=p (x w,r w,c w)) :
    dist (m.read x) (m.read y) ≤
      dist (m.read (fun w=>(x w,r w))) (m.read (fun w=>(y w,r w))) +
      dist (m.read (fun w=>(x w,c w))) (m.read (fun w=>(y w,c w))):=by
  obtain ⟨b,-⟩:=h.snd.fst.exists_reg_fresh ∅
  obtain ⟨d,hdb⟩:=h.snd.snd.exists_reg_fresh b.bits
  obtain ⟨a,ha⟩:=h.fst.exists_reg_fresh (b.bits ∪ d.bits)
  obtain ⟨hb,hd⟩:=Finset.disjoint_union_right.mp ha
  let q:=a.prod (b.prod d hdb.symm) ha
  let z:=m.dial (-ones q.bits)
  have recover (v:TapeBits→P) (g:Gate)
      (e:∀ w,(v (g w),r (g w),c (g w))=q w) :
      m.read v=cadd
        (cadd (m.read (fun w=>(v w,r w))) (m.read (fun w=>(v w,c w))))
        (gateAct m.action g z):=by
    rw [recoded m a g (fun w=>congrArg Prod.fst (e w)),
      recoded m (a.prod b hb) g (fun w=>congrArg (fun t=>(t.1,t.2.1)) (e w)),
      recoded m (a.prod d hd) g (fun w=>congrArg (fun t=>(t.1,t.2.2)) (e w)),
      ← gateAct_cadd, ← gateAct_cadd]
    have qbits:q.bits=a.bits ∪ (b.bits ∪ d.bits):=rfl
    unfold z
    rw [qbits]
    simp only [← m.dial_add,Reg.prod_bits,ones_union hb,ones_union hd,
      ones_union ha,ones_union hdb.symm]
    apply congrArg
    apply congrArg
    abel
  obtain ⟨g,hg⟩:=h.exists_gate q.balanced
  let k:=q.gate p.symm
  have hy (w):(y ((g*k) w),r ((g*k) w),c ((g*k) w))=q w:=by
    rw [ep,Gate.mul_apply,hg (k w)]
    simp [k]
  have hz:gateAct m.action k z=z:=by
    apply m.neg
    intro x y
    unfold Agree
    refine forall₂_congr fun i hi => ?_
    rw [(q.gate_on _).out _ hi,(q.gate_on _).out _ hi]
  rw [recover _ _ hg,recover _ _ hy,gateAct_mul,hz]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self,add_zero]
  exact dist_cadd_le ..
lemma dist_involution (hx:Balanced x) (hy:Balanced y)
    (f:P→P) (i:Function.Involutive f) (n:∀ a,a≠f a)
    (h:∀ w,y w=x w∨y w=f (x w)) :
    dist (m.read x) (m.read y)≤2 * √(rate X):=by
  let q a:=({a,f a}:Set P)
  let p a:Set.range q:=⟨q a,a,rfl⟩
  have fp a:p (f a)=p a:=by simp [p,q,i a,Set.pair_comm]
  have card (s:Set.range q):Nat.card {a // p a=s}=2:=by
    obtain ⟨_,b,rfl⟩:=s
    have e:{a | p a=p b} = {b,f b}:=by
      ext a
      constructor
      · intro (eq:p a=p b)
        show a∈(p b).val
        rw [← eq]
        exact Or.inl rfl
      · rintro (rfl|rfl)
        · exact Eq.refl _
        · exact fp b
    change Nat.card ↥{a | p a=p b}=2
    rw [e]
    simp [n]
  have est {z} (hz:Balanced z) :
      dist (m.read z) (m.read (fun w=>p (z w))) ≤ √(rate X):=by
    have hp:=hz.map p (by simp [card])
    apply Real.le_sqrt_of_sq_le
    rw [m.dist_read_sq hz hp (fun _ _=>congrArg p),
      ← hz.fiber_card hp (p (z default)),card,Nat.cast_mul,Nat.cast_ofNat,
      Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr hp.card_pos.ne'),add_sub_cancel_right]
    exact mul_le_of_le_one_right rate_nonneg
      ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
  rw [two_mul]
  refine (dist_triangle ..).trans (add_le_add (est hx) ?_)
  have e:(fun w=>p (x w))=(fun w=>p (y w)):=by
    funext w
    rcases h w with e|e <;> simp [e,fp]
  rw [dist_comm,e]
  exact est hy
end OAI.NumberTheory.RFS.Rare
end
noncomputable section
namespace OAI.NumberTheory.RFS.Rare
private lemma pow_est {n m:ℕ} (h:2*n ≤ m) :
    (m+1)^n≤2*m^n:=by
  have h':(2:ℝ)*n ≤ m:=by exact_mod_cast h
  have p:0<(m:ℝ)+1:=by positivity
  have e:1+(-1)/((m:ℝ)+1)=m/((m:ℝ)+1):=by field_simp;ring
  have k:(1:ℝ)/2≤(1+(-1)/((m:ℝ)+1))^n:=by
    refine le_trans ?_ (one_add_mul_le_pow ((le_div_iff₀ p).mpr (by linarith)) n)
    field_simp
    linarith
  rw [e,div_pow,div_le_div_iff₀ (by norm_num) (pow_pos p _),one_mul,mul_comm] at k
  exact_mod_cast k
variable {n:ℕ} {A:Type*}
private lemma embed [Finite A] (h:2*n≤Nat.card A) :
    Nonempty ({x:Fin n→Option A // ¬ ∀ i,x i≠none} ↪ (Fin n→A)):=by
  classical
  let:=Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card] at h
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_subtype_compl,Nat.sub_le_iff_le_add]
  calc
    _≤Fintype.card (Fin n→A)+Fintype.card (Fin n→A):=by
      rw [← two_mul,Fintype.card_fun,Fintype.card_fun,
        Fintype.card_option,Fintype.card_fin]
      exact pow_est h
    _≤_:=by
      refine Nat.add_le_add_left (Fintype.card_le_of_injective
        (fun x=>⟨fun i=>some (x i),fun _=>Option.some_ne_none _⟩) ?_) _
      intro x y e
      exact funext fun i=>Option.some.inj (congrFun (congrArg Subtype.val e) i)
lemma packing [Finite A] (a:A) (h:2*n≤Nat.card A)
    (D:((Fin n→A)×(Fin n→A))→Fin n→Bool)
    (hd:∀ x i,D x i=true→x.1 i=a∧x.2 i=a) :
    ∃ p:Equiv.Perm ((Fin n→A)×(Fin n→A)),
    ∃ g:(Fin n→A)→Fin n→Bool,
      ∀ x,D x≠(fun _=>false) → g (p x).1=D x∧g (p x).2=D x:=by
  obtain ⟨e⟩:=embed h
  let S:={x // D x≠fun _=>false}
  let T:={x:Fin n→Option A // ¬ ∀ i,x i≠none}
  let c (x:S) (r:Fin n→A):T :=
    ⟨fun i=>if D x.val i then none else some (r i),
      fun k=>x.property (funext fun i=>by simpa using k i)⟩
  let f (x:S):=(e (c x x.val.1),e (c x x.val.2))
  let b (t:T) (i):=(t.val i).getD a
  have inv (x:S) (r) (hr:∀ i,D x.val i=true → r i=a):b (c x r)=r:=by
    funext i
    cases hi:D x.val i with
    | true=>simp [b,c,hi,hr i hi]
    | false=>simp [b,c,hi]
  have hf:Function.Injective f:=by
    intro x y xy
    have h1 (x:S):=inv x x.val.1 (fun _ hi=>(hd _ _ hi).1)
    have h2 (x:S):=inv x x.val.2 (fun _ hi=>(hd _ _ hi).2)
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [← h1 x, ← h1 y]
      exact congrArg b (e.injective (congrArg Prod.fst xy))
    · rw [← h2 x, ← h2 y]
      exact congrArg b (e.injective (congrArg Prod.snd xy))
  obtain ⟨p,hp⟩:=Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective hf
  let g:=Function.extend e (fun (t:T) i=>(t.val i).isNone) (fun _ _=>false)
  have hg (x:S) (r):g (e (c x r))=D x.val:=by
    unfold g
    rw [ e.injective.extend_apply]
    funext i
    cases hi:D x.val i <;> simp [c,hi]
  refine ⟨p,g,fun x hx => ?_⟩
  rw [show p x=f ⟨x,hx⟩ from hp ⟨x,hx⟩]
  exact ⟨hg ⟨x,hx⟩ _,hg ⟨x,hx⟩ _⟩
end OAI.NumberTheory.RFS.Rare
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR ProbabilityTheory
variable (u:Param)
def Param.ratio:=(Real.sqrt u.h)⁻¹
lemma Param.ratio_pos:0<u.ratio:=by exact inv_pos.mpr (Real.sqrt_pos.mpr u.h_pos)
lemma Param.ratio_sq:u.ratio^2=u.h⁻¹:=by
  rw [Param.ratio,inv_pow,Real.sq_sqrt u.h_pos.le]
namespace Meter
variable {α β:Type*} {r:TapeBits→α} {s:TapeBits→β}
variable {X:Type*} [Flags X] (m:Meter X)
lemma size_dil_read_sq (hr:Balanced r) {c:ℝ} (hc:0≤c) :
    size (dil c (m.read r))^2=rate X*(c^2*Real.log (Nat.card α)):=by
  rw [size_dil hc,mul_pow,m.size_read_sq hr,mul_left_comm]
lemma law_dil_read (hr:Balanced r) {c:ℝ} (hc:0≤c) :
    displ 0 (dil c (m.read r))=ENNReal.ofReal (rate X) •
        gaussianReal 0 (c^2*Real.log (Nat.card α)).toNNReal:=by
  obtain ⟨g,q,e⟩:=m.exists_read_reg hr
  rw [e,act, ← gateAct_dil,marginal_gateAct, ← m.dial_smul hc,m.dial_law,
    varianceBits_smul,q.variance]
def f (m:Meter X) (u:Param) (r:TapeBits→α):X :=
  dil u.ratio (m.read r)
lemma size_f_sq (hr:Balanced r) :
    size (m.f u r)^2=rate X*(Real.log (Nat.card α)/u.h):=by
  rw [f,m.size_dil_read_sq hr u.ratio_pos.le,u.ratio_sq,div_eq_inv_mul]
lemma law_f (hr:Balanced r) :
    displ 0 (m.f u r)=ENNReal.ofReal (rate X) •
        gaussianReal 0 (Real.log (Nat.card α)/u.h).toNNReal:=by
  rw [f,m.law_dil_read hr u.ratio_pos.le,u.ratio_sq,div_eq_inv_mul]
@[simp] lemma len_f (r:TapeBits→α):len (m.f u r)=0:=by
  simp [f,len_dil u.ratio_pos.le]
lemma dist_f (r:TapeBits→α) (s:TapeBits→β) :
    dist (m.f u r) (m.f u s)=u.ratio*dist (m.read r) (m.read s):=by
  rw [f,f,dist_dil u.ratio_pos.le]
lemma ch_f (hr:Balanced r) {I:Set ℕ} (d:DependsOn r I):m.Ch I (m.f u r) :=
  (m.ch_read hr d).dil _
lemma f_congr (hr:Balanced r) (hs:Balanced s)
    (h:∀ x y,r x=r y↔s x=s y):m.f u r=m.f u s :=
  congrArg _ (m.read_congr hr hs h)
lemma act_f (g:Gate) (hr:Balanced r) (hs:Balanced s)
    (h:∀ x y,r x=r y↔s (g x)=s (g y)) :
    m.act g (m.f u r)=m.f u s:=by
  rw [f,f, ← m.act_read g hr hs h,act,gateAct_dil]
lemma act_f_eq (hr:Balanced r) (g:Gate) :
    m.act g (m.f u r)=m.f u (fun w=>r (g⁻¹ w)) :=
  m.act_f u g hr (hr.gate _) (by simp)
lemma f_prod (h:Balanced (fun w=>(r w,s w))) :
    m.f u (fun w=>(r w,s w))=cadd (m.f u r) (m.f u s):=by
  rw [f,f,f,m.read_prod h,dil_cadd]
end Meter
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.CutMatch
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Set MeasureTheory
variable {ι:Type*} {l:Filter ι} [l.NeBot] {X:ι→Type*} {Y:Type*}
  [∀ i,Flags (X i)] [Flags Y] (M:CutMatch l X Y)
lemma le {A a B b} (h:M.Rel A a) (k:M.Rel B b) (u:∀ i,A i≤B i):a≤b :=
  inf_eq_left.mp (eq_of_len_eq inf_le_left <|
    tendsto_nhds_unique ((M.trace (M.inf h k)).congr
      (fun i=>congrArg len (inf_eq_left.mpr (u i)))) (M.trace h))
lemma eq {A a B b} (h:M.Rel A a) (k:M.Rel B b) (u:∀ i,A i=B i):a=b :=
  le_antisymm (M.le h k (fun i=>(u i).le)) (M.le k h (fun i=>(u i).ge))
lemma exists_common_law (x:∀ i,X i) (r:∀ i,rate (X i)=rate Y)
    (μ:Measure ℝ) (k:∀ i,displ 0 (x i)=μ)
    (h:∀ t, ∃ a,M.Rel (fun i=>cut (x i) t) a) :
    ∃ y,M.Lim x y∧(∀ t,M.Rel (fun i=>cut (x i) t) (cut y t))∧displ 0 y=μ:=by
  choose A hA using h
  have anti:Antitone A :=
    fun _ _ h=>M.le (hA _) (hA _) fun _=>antitone_cut _ h
  let ⟨i⟩:=Filter.nonempty_of_neBot l
  have tr (t:ℝ):len (A t)=len (cut (x i) t) :=
    tendsto_nhds_unique (M.trace (hA t)) (tendsto_const_nhds.congr fun j=>by
      rw [← tail_displ, ← tail_displ,k,k])
  have fil:IsFil A:=by
    refine ⟨anti,fun t => ?_, ?_⟩
    · refine tendsto_iff_dist_tendsto_zero.mpr
        ((tendsto_iff_dist_tendsto_zero.mp (cut_left (x i) t)).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [dist_comm,dist_comm (A s),dist_rank_of_le (antitone_cut _ hs),
        dist_rank_of_le (anti hs),tr,tr]
    · have e:tailLen A=tailLen (cut (x i)) :=
        funext fun _=>by simp only [tailLen,tr,total_obj,r]
      rw [e]
      exact (isFil_cut _).tail
  obtain ⟨y,rfl⟩:=exists_cut (X:=Y) A fil
  have law:displ 0 y=μ:=by
    rw [← k i]
    apply Measure.ext_of_Ici
    intro t
    have e:=congrArg ENNReal.ofReal
      (((tail_displ y t).trans (tr t)).trans (tail_displ _ _).symm)
    rwa [ofReal_measureReal,ofReal_measureReal] at e
  exact ⟨y,M.lim_of_common_law hA (fun j=>(k j).trans law.symm),hA,law⟩
lemma exists_meter (m:∀ i,Meter (X i)) (ρ:GateAction (Obj Y))
    (r:∀ i,rate (X i)=rate Y)
    (motion:∀ g {A a},M.Rel A a→M.Rel (fun i=>(m i).action g (A i)) (ρ g a))
    (levels:∀ v t, ∃ a,M.Rel (fun i=>cut ((m i).dial v) t) a) :
    ∃ b:Meter Y,b.action=ρ ∧ ∀ v t,M.Rel (fun i=>cut ((m i).dial v) t) (cut (b.dial v) t):=by
  choose y lim cuts law using fun v =>
    M.exists_common_law (fun i=>(m i).dial v) r _
      (fun i=>((m i).dial_law v).trans (by rw [r])) (levels v)
  have gate (g:Gate) (v w:Vec)
      (h:∀ i,(m i).act g ((m i).dial v)=(m i).dial w) :
      gateAct ρ g (y v)=y w:=by
    apply cut_ext
    intro t
    rw [cut_gateAct]
    exact M.eq (motion g (cuts v t)) (cuts w t)
      fun i=>(cut_gateAct ..).symm.trans (congrArg (fun x=>cut x t) (h i))
  refine ⟨{
    action:=ρ
    dial:=y
    dial_zero := ?_
    dial_dist_sq := ?_
    dial_law:=law
    pos S T g h:=gate g _ _ fun i=>(m i).pos S T g h
    neg S T g h:=gate g _ _ fun i=>(m i).neg S T g h
  },rfl,cuts⟩
  · exact cut_ext fun t=>M.eq (cuts 0 t) (M.step_zero.match_cut t)
      fun i=>by rw [(m i).dial_zero]
  · intro v w
    exact tendsto_nhds_unique (((lim v).tendsto_dist (lim w)).pow 2)
      (tendsto_const_nhds.congr fun i=>by rw [(m i).dial_dist_sq,r])
end OAI.NumberTheory.RFS.CutMatch
end
section
section
section
namespace OAI.NumberTheory.RFS.Blocks
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
universe u
variable {L:Type u} [RankLat L] {ι:Type} [Fintype ι]
structure Separates (b:Blocks L ι) (D:Set L) (f:L→ℝ):Prop where
  base:IsBasisLattice D
  block_mem:∀ i,b.block i∈D
  bot:f ⊥ = 0
  submod:∀ X∈D, ∀ Y∈D,f (X⊓Y)+f (X⊔Y)≤f X+f Y
  sum_le_top : ∑ i,f (b.block i)≤f ⊤
namespace Separates
variable {b:Blocks L ι} {D:Set L} {f:L→ℝ} (h:b.Separates D f)
include h
lemma iSup_le_cost {A:ι→L} (hA:∀ i,A i∈D) (hle:∀ i,A i≤b.block i) :
    f (⨆ i,A i) ≤ ∑ i,f (A i):=by
  classical
  suffices ∀ s:Finset ι,f (s.sup A) ≤ ∑ i∈s,f (A i) by
    simpa [Finset.sup_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty=>simpa using h.bot.le
  | @insert i s hi ih =>
    have hs:s.sup A∈D:=by
      rw [Finset.sup_eq_iSup]
      exact h.base.supClosed.iSup_mem h.base.bot_mem fun _ =>
        h.base.supClosed.iSup_mem h.base.bot_mem fun _=>hA _
    have hs':s.sup A≤b.mask s :=
      Finset.sup_le fun j hj=>(hle _).trans (b.block_le_mask hj)
    have hd:A i⊓s.sup A = ⊥ := by
      refine bot_unique ((inf_le_inf (hle i) hs').trans ?_)
      simp [block_inf_mask,hi]
    rw [Finset.sup_insert,Finset.sum_insert hi]
    have hm:=h.submod _ (hA i) _ hs
    rw [hd,h.bot,zero_add] at hm
    exact hm.trans (by gcongr)
lemma sum_grade_le [LinearOrder ι] {X} (hx:X∈D) :
    ∑ i,f (b.block i⊓b.grade X)≤f X:=by
  have step (i):f (b.block i⊓b.grade X)≤f (b.block i) -
      (f (b.mask (Set.Iic i)⊔X) - f (b.mask (Set.Iio i)⊔X)):=by
    rw [block_inf_grade,mask_Iic,sup_assoc]
    linarith only [h.submod _ (h.block_mem i) _
      (h.base.supClosed (b.mask_mem h.base h.block_mem (Set.Iio i)) hx)]
  refine (Finset.sum_le_sum fun i _=>step i).trans ?_
  rw [Finset.sum_sub_distrib,sum_prefix_diff (fun s=>f (b.mask s⊔X)),
    mask_univ,mask_empty,top_sup_eq,bot_sup_eq]
  linarith only [h.sum_le_top]
lemma eq_sum {X} (hx:X∈D) (hs:b.Split X) :
    f X = ∑ i,f (b.block i⊓X):=by
  apply le_antisymm
  · conv_lhs=>rw [← hs]
    exact h.iSup_le_cost (fun i=>h.base.infClosed (h.block_mem i) hx) (fun _=>inf_le_left)
  · let:=LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
    simpa only [hs.grade] using h.sum_grade_le hx
lemma top_eq:f ⊤ = ∑ i,f (b.block i):=by
  simpa using h.eq_sum h.base.top_mem b.split_top
lemma glue_eq {A} (ha:∀ i,A i∈D) :
    f (b.glue A) = ∑ i,f (b.block i⊓A i):=by
  rw [h.eq_sum (b.glue_mem h.base h.block_mem ha) (b.split_glue _)]
  simp
lemma grade_le [LinearOrder ι] {X} (hx:X∈D):f (b.grade X)≤f X:=by
  rw [h.eq_sum (b.grade_mem h.base h.block_mem hx) (b.split_grade _)]
  exact h.sum_grade_le hx
variable [FlagTheory.{u}]
lemma spread_grF_le [LinearOrder ι] {x} (hx:SimpleOn D x) :
    spread f (b.grF x) ≤ spread f x:=by
  refine integral_mono ((b.simple_grF hx.simple).integrable_layer h.bot)
    (hx.simple.integrable_layer h.bot) fun t => ?_
  unfold layer
  rw [cut_grF]
  gcongr
  exact h.grade_le (hx.mem t)
lemma spread_mix {x:ι→F L} (hx:∀ i,SimpleOn D (x i)) :
    spread f (b.mix x) = ∑ i,spread (fun U=>f (b.block i⊓U)) (x i):=by
  unfold spread
  rw [← integral_finsetSum _ fun i _=>(hx i).simple.integrable_layer
    (show f (b.block i ⊓ ⊥)=0 by simp [h.bot])]
  congr 1
  ext t
  simp [layer,cut_mix,h.glue_eq (fun i=>(hx i).mem t),h.top_eq,Finset.sum_sub_distrib]
set_option maxHeartbeats 475000 in
lemma spread_eq_sum {x} (hx:SimpleOn D x) (hs:b.Fits x) :
    spread f x = ∑ i,spread (fun U=>f (b.block i⊓U)) x:=by
  unfold spread
  rw [← integral_finsetSum _ fun i _=>hx.simple.integrable_layer
    (show f (b.block i ⊓ ⊥)=0 by simp [h.bot])]
  congr 1
  ext t
  simp [layer,h.eq_sum (hx.mem t) (hs t),h.top_eq,Finset.sum_sub_distrib]
lemma spread_add {x} (hx:SimpleOn D x) (hs:b.Fits x) (s:ι→ℝ) :
    spread f (b.add x s)=spread f x + ∑ i,s i*f (b.block i):=by
  rw [add,h.spread_mix fun i=>hx.shift (s i),h.spread_eq_sum hx hs,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx.simple.spread_shift (by simp [h.bot]),inf_top_eq]
lemma spread_step_le [LinearOrder ι] {x} (hx:SimpleOn D x) (hs:b.Fits x)
    {s} {T:F L→F L} (hy:SimpleOn D (T (b.add x s))) :
    spread f (b.step s T x) ≤ spread f x +
        (spread f (T (b.add x s)) - spread f (b.add x s))/2:=by
  have hx':=b.simpleOn_add h.base h.block_mem hx s
  have hm:SimpleOn D (halfChord (b.add x s) _):=hx'.chord hy h.base.toIsSublattice _
  rw [step,h.spread_add (b.simpleOn_grF h.base h.block_mem hm) (b.fits_grF _)]
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  have hle:=(h.spread_grF_le hm).trans
    (hx'.spread_chord_le hy h.base.toIsSublattice h.bot h.submod _)
  dsimp only at hle
  linarith only [hle,h.spread_add hx hs s]
end Separates
end OAI.NumberTheory.RFS.Blocks
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Terminal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u
variable [FlagTheory.{u}]
variable {n k:ℕ} {L M:Type u} [RankLat L] [RankLat M] {m:Meter (F L)}
variable {moves:Moves n k} {d:ℝ} {S H:F L}
open Filter Topology
namespace Projection
variable {p:Projection m moves M d}
lemma fallback (p:Projection m moves M d) (hd:0<d)
    (h:Invariant m moves H) (hS:pair H S=0) {v:ℝ} (hv:v<0) :
    p.Won S H v:=by
  have win:v*d<n*pair (p.showFlag H) (p.showFlag S):=by
    refine lt_of_lt_of_le (mul_neg_of_neg_of_pos hv hd)
      (mul_nonneg (Nat.cast_nonneg _) ?_)
    have e:=p.grade.le_pair_push (Y:=F M) H S
    rw [hS,mul_zero] at e
    exact e
  have ht:=Levels.tendsto_round_approx (p.showFlag H)
  obtain ⟨i,hi,hi'⟩:=(((ht.pair tendsto_const_nhds).const_mul (n:ℝ)).eventually_const_lt win
    |>.and (Metric.tendsto_nhds.mp ht (√d) (Real.sqrt_pos.mpr hd))).exists
  let x:=(Levels.approx i).round (p.showFlag H)
  have supp:(Levels.approx i).Supports x:=Levels.supports_round ..
  have me:SimpleOn p.dom x:=by
    refine ⟨supp.simple,supp.cases_cut (X:=F M) (P:=(· ∈ p.dom)) p.top_mem p.bot_mem ?_⟩
    intro j
    unfold x
    rw [Levels.cut_round,p.grade.toPush.cut_push]
    exact p.mem _
  have costs (step b):(p.link step b).cost x x=0:=by
    apply Link.Match.cost
    refine supp.cases_cut (X:=F M) (P:=fun a=>(p.link step b).Free a a)
      (p.link step b).free_top (p.link step b).free_bot ?_
    intro j
    unfold x
    rw [Levels.cut_round]
    exact p.matched step b (h step b) _
  refine ⟨x,fun _=>x,me,fun _=>me,hi'.le, ?_⟩
  simp only [merit,costs,Finset.sum_const_zero,mul_zero,sub_zero]
  exact hi.le
variable {r v:ℝ} {a:F M}
lemma Carries.change (h:p.Carries S a r v)
    {a':F M} {r' v':ℝ} (ha:r+dist a a'≤r') (hv:v'≤v) :
    p.Carries S a' r' v':=by
  obtain ⟨x,y,hx,hy,gap,credit⟩:=h
  exact ⟨x,y,hx,hy,(dist_triangle ..).trans ((add_le_add gap le_rfl).trans ha),hv.trans credit⟩
lemma Carries.interpolate {a':F M} {v':ℝ}
    (h:p.Carries S a r v) (h':p.Carries S a' r v') (t:I) :
    p.Carries S (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord a a' t) r ((1 - (t:ℝ))*v+t*v'):=by
  obtain ⟨x,y,hx,hy,gap,credit⟩:=h
  obtain ⟨x',y',hx',hy',gap',credit'⟩:=h'
  have hl:=sub_nonneg.mpr t.prop.2
  have hr:=t.prop.1
  refine ⟨_,_,hx.chord hx' p.lattice t,fun step=>(hy step).chord (hy' step) p.lattice t, ?_, ?_⟩
  · apply (dist_chord_le ..).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left gap hl)
      (mul_le_mul_of_nonneg_left gap' hr)).trans
    exact le_of_eq (by ring)
  · apply (add_le_add (mul_le_mul_of_nonneg_left credit hl)
      (mul_le_mul_of_nonneg_left credit' hr)).trans
    have cost:=mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s:=Finset.univ) fun step _ =>
        Finset.sum_le_sum (s:=Finset.univ) fun b _ =>
        (p.link step b).cost_chord hx (hy step) hx' (hy' step) t) width_pos.le
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at cost
    have sig:=mul_le_mul_of_nonneg_left (pair_chord x x' (p.showFlag S) t) (Nat.cast_nonneg n)
    unfold merit
    linarith only [sig,cost]
end Projection
namespace Family
variable (f:Family m moves)
lemma pair_limit (x y) :
    Tendsto (fun q=>pair ((f.proj q).showFlag x) ((f.proj q).showFlag y))
      cofinite (𝓝 (f.d*pair x y)):=by
  simp_rw [pair, ← mul_div_assoc,mul_sub,mul_add]
  have e (q z):size ((f.proj q).showFlag z)^2=f.d*size z^2 :=
    (f.proj q).grade.size_push_sq z
  simp_rw [e]
  exact ((f.limit x y).const_sub _).div_const _
lemma chord_limit (x y:F L) (t:I) :
    Tendsto (fun q=>dist (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord ((f.proj q).showFlag x) ((f.proj q).showFlag y) t)
      ((f.proj q).showFlag (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t))) cofinite (𝓝 0):=by
  have hi:=(((f.limit x y).const_sub (f.d*dist x y^2)).const_mul
    ((1 - (t:ℝ))*t)).sqrt
  rw [sub_self,mul_zero,Real.sqrt_zero] at hi
  refine squeeze_zero (fun _=>dist_nonneg) (fun q => ?_) hi
  rw [dist_comm]
  exact Real.le_sqrt_of_sq_le (chord_defect (f.proj q).grade.toPush.dist_push_sq_le x y t)
def Won (S H:F L) (v:ℝ):Prop :=
  ∀ ε:ℝ,0<ε → ∀ᶠ q in cofinite,(f.proj q).Carries S ((f.proj q).showFlag H)
    (√f.d+ε) (v*f.d)
variable {f} {v:ℝ}
lemma won_of_eventually (h:∀ᶠ q in cofinite,(f.proj q).Won S H v) :
    f.Won S H v:=by
  intro ε hε
  filter_upwards [h] with q hq
  exact Projection.Carries.change hq (by simpa using hε.le) le_rfl
lemma Won.interpolate {H':F L} {v':ℝ} (h:f.Won S H v) (h':f.Won S H' v') (t:I) :
    f.Won S (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord H H' t) ((1 - (t:ℝ))*v+t*v'):=by
  intro ε hε
  filter_upwards [h _ (half_pos hε),h' _ (half_pos hε),
    (f.chord_limit H H' t).eventually_lt_const (half_pos hε)] with q a b c
  exact (a.interpolate b t).change (by linarith) (le_of_eq (by ring))
end Family
end Terminal
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real MeasureTheory
universe u
variable [FlagTheory.{u}] {L:Type u} [RankLat L]
  (S:BlockSystem L) {A B:Set ℕ} {U V:L} {x y:F L} {a:ℝ}
lemma mass_inf (h:Disjoint A B) (hx:S.On A x) (hy:S.On B y)
    (hu:U∈S.lattice A) (hv:V∈S.lattice B)
    (cx:Capped x) (cy:Capped y) (ha:a≠0) :
    mass a (cadd x y) (U⊓V)=mass a x U*mass a y V:=by
  obtain ⟨F,hs,fx,fy,fu,fv⟩:=S.flat_rect h hx hy
    (S.on_indic.mpr hu) (S.on_indic.mpr hv)
  have fuv:indic (U⊓V)∈F:=hs.patch.inf_mem fu fv
  obtain ⟨μ,m⟩:=hs.scores
  have hi:=S.indepFun hs m h
    ((S.measurable_score fu (S.on_indic.mpr hu)).mul ((S.measurable_score fx hx).const_mul a).exp)
    ((S.measurable_score fv (S.on_indic.mpr hv)).mul ((S.measurable_score fy hy).const_mul a).exp)
  rw [mass_eq hs m (hs.flat.cadd_mem fx fy) (cx.cadd cy) fuv ha,
    mass_eq hs m fx cx fu ha,mass_eq hs m fy cy fv ha]
  refine (integral_congr_ae ?_).trans
    (hi.integral_mul_eq_mul_integral (by fun_prop) (by fun_prop))
  filter_upwards [m.ae_cadd fx fy,m.ae_ind fu,m.ae_ind fv,m.ae_inf fu fv]
    with ω hxy h₁ h₂ h₃
  have e:indic (U⊓V)=indic U⊓indic V:=ind_inf _ _
  simp only [Pi.mul_apply,e,h₃,hxy,mul_add,exp_add]
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rw [h₁,h₂] <;> simp
lemma mass_sort {F} (hs:MaxFlat F) (hx:x∈F) (cx:Capped x)
    (hu:indic U∈F) (hv:indic V∈F) (a:ℝ) :
    mass a x (U⊓V)+mass a x (U⊔V)=mass a x U+mass a x V:=by
  unfold mass pot indic
  rw [ind_inf,ind_sup, ← mul_add, ← mul_add,hs.flat.pair_sort hu hv (heat_mem a hs hx cx)]
lemma flat_seg (x:F L) (I:Seg L) :
    ∃ F,MaxFlat F∧x∈F∧indic I.fst∈F∧indic I.snd∈F:=by
  obtain ⟨F,hs,f,g⟩:=chains_flat (antitone_cut x).isChain_range
    (IsChain.pair I.fst_le_snd)
  exact ⟨F,hs,hs.of_cuts fun t=>f _ ⟨t,rfl⟩,g _ (by simp),g _ (by simp)⟩
lemma mass_factor (h:Disjoint A B) (hx:S.On A x) (hy:S.On B y)
    {I:Seg L} (hl:I.fst∈S.lattice A) (hu:I.snd∈S.lattice A)
    (hv:V∈S.lattice B) (cx:Capped x) (cy:Capped y) (ha:a≠0) :
    mass a (cadd x y) (I.res V) - mass a (cadd x y) I.fst =
      I.d (mass a x)*mass a y V:=by
  obtain ⟨_,hs,fx,fl,fu⟩:=flat_seg x I
  obtain ⟨_,ht,fy,fv⟩:=exists_maxFlat_pair y (indic V)
  obtain ⟨F,hr,f,g⟩:=S.flat h hs.flat ht.flat
  have hi:indic (I.snd⊓V)∈F :=
    hr.patch.inf_mem (f _ fu (S.on_indic.mpr hu)) (g _ fv (S.on_indic.mpr hv))
  have e:=mass_sort hr (hr.flat.cadd_mem (f _ fx hx) (g _ fy hy)) (cx.cadd cy)
    (f _ fl (S.on_indic.mpr hl)) hi a
  rw [← inf_assoc,inf_eq_left.mpr I.fst_le_snd,
    mass_inf S h hx hy hl hv cx cy ha,
    mass_inf S h hx hy hu hv cx cy ha] at e
  rw [Seg.res,inf_comm V]
  unfold Seg.d
  linarith
lemma mass_res (h:Disjoint A B) (hx:S.On A x)
    {I:Seg L} (hl:I.fst∈S.lattice A) (hu:I.snd∈S.lattice A)
    (hv:V∈S.lattice B) (cx:Capped x) (ha:a≠0) :
    mass a x (I.res V) - mass a x I.fst=I.d (mass a x)*len V:=by
  simpa [mass_zero ha] using
    mass_factor S h hx (S.on_zero B) hl hu hv cx capped_zero ha
lemma res_probe_sup (h:Disjoint A B)
    {I:Seg L} (he:I.snd∈S.lattice A)
    (hu:U∈S.lattice B) (hv:V∈S.lattice B) :
    I.res (U⊔V)=I.res U⊔I.res V:=by
  have e:=S.on_indic.mpr he
  obtain ⟨_,hs,fe,fu,-,fv⟩:=S.flat_rect h e (S.on_indic.mpr hu) e (S.on_indic.mpr hv)
  have d:I.snd⊓(U⊔V)=I.snd⊓U⊔I.snd⊓V:=hs.patch.distrib fe fu fv
  unfold Seg.res
  rw [inf_comm,d,inf_comm U,inf_comm V]
  rw [sup_sup_sup_comm I.fst,sup_idem]
omit [FlagTheory.{u}] in
lemma Seg.res_res {T:Type*} [Lattice T] [IsModularLattice T]
    {J I:Seg T} (h:J≤I) (x:T) :
    J.res (I.res x)=J.res x:=by
  unfold res
  rw [sup_inf_assoc_of_le _ (h.1.trans J.fst_le_snd),inf_assoc,inf_eq_right.mpr h.2,
      ← sup_assoc,sup_eq_left.mpr h.1]
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real
open scoped BigOperators
set_option maxRecDepth 8192 in
@[simp] def α (p:Param) {ι:Type}:Option ι→ℝ
  | none => -(1/ρ p)
  | some _=>1/θ p
section
variable (p:Param) {ι:Type}
set_option maxRecDepth 8192 in
lemma α_neg:α p (none:Option ι)<0 :=
  neg_neg_of_pos (one_div_pos.mpr (ρ_pos p))
set_option maxRecDepth 8192 in
lemma α_pos (i:ι):0<α p (some i) :=
  one_div_pos.mpr (θ_pos p)
set_option maxRecDepth 8192 in
lemma α_ne (l:Option ι):α p l≠0:=by
  cases l with
  | none=>exact (α_neg p).ne
  | some i=>exact (α_pos p i).ne'
end
universe u
structure Lab (p:Param) (ι:Type) (L:Type u) [FlagTheory.{u}] [RankLat L] where
  x:Option ι→F L
  cap (l):Capped (x l)
namespace Lab
variable {p:Param} {ι:Type} [FlagTheory.{u}] {L:Type u} [RankLat L]
  (X:Lab p ι L)
set_option maxRecDepth 8192 in
def μ (l:Option ι):=mass (α p l) (X.x l)
set_option maxRecDepth 8192 in
lemma strict (l):StrictMono (X.μ l):=mass_strict (α_ne p l) (X.cap l)
set_option maxRecDepth 8192 in
lemma nn (l) (I:Seg L):0≤I.d (X.μ l) :=
  I.d_nonneg (X.strict l).monotone
set_option maxRecDepth 8192 in
lemma sub:Submod (X.μ none):=by
  intro U V
  unfold μ mass
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonpos_left (pot_supermod _ _ U V) (α_neg p).le
set_option maxRecDepth 8192 in
lemma supermod (i):Supermod (X.μ (some i)):=by
  intro U V
  unfold μ mass
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (pot_supermod _ _ U V) (α_pos p i).le
set_option maxRecDepth 8192 in
def Supported (D:CompleteSublattice L):=∀ l,Lives D (X.x l)
instance:Zero (Lab p ι L):=⟨⟨fun _=>0,fun _=>capped_zero⟩⟩
set_option maxRecDepth 8192 in
@[simp] lemma zero_x (l):(0:Lab p ι L).x l=0:=rfl
set_option maxRecDepth 8192 in
lemma μ_zero (l):(0:Lab p ι L).μ l=len:=mass_zero (α_ne p l)
variable [Fintype ι]
set_option maxRecDepth 8192 in
def game:Game p L where
  a:=X.μ none
  b U:=𝔼 i,X.μ (some i) U
  mono_a:=(X.strict _).monotone
  mono_b:=fun _ _ h=>avg_le fun _=>(X.strict _).monotone h
  sub_a:=X.sub
  sup_b U V:=by
    simp only [← Finset.expect_add_distrib]
    exact avg_le fun i=>X.supermod i U V
set_option maxRecDepth 8192 in
lemma game_a:X.game.a=X.μ none:=rfl
set_option maxRecDepth 8192 in
lemma game_b (U):X.game.b U=𝔼 i,X.μ (some i) U:=rfl
set_option maxRecDepth 8192 in
lemma d_b (I:Seg L):I.d X.game.b=𝔼 i,I.d (X.μ (some i)) :=
  (Finset.expect_sub_distrib ..).symm
set_option maxRecDepth 8192 in
lemma d_le_b (i:ι) (I:Seg L):I.d (X.μ (some i))≤N ι*I.d X.game.b:=by
  rw [d_b]
  exact single_le_avg (f:=fun j=>I.d (X.μ (some j))) (fun _=>X.nn _ _) i
set_option maxRecDepth 8192 in
lemma projectsCost {D} (h:X.Supported D) (z:ℝ):ProjectsCost D (X.game.obj z):=by
  have hpot (l):ProjectsCost D (fun U => -pot (α p l) (X.x l) U) :=
    projectsCost_pair _ (heat_lives _ (h l) (X.cap l))
  have hroot:ProjectsCost D (X.μ none):=by
    have h:=(hpot none).mul (neg_nonneg.mpr (α_neg (ι:=ι) p).le)
    simpa only [neg_mul_neg] using! h
  have hend (i:ι):ProjectsCost D (fun U => -X.μ (some i) U):=by
    have h:=(hpot (some i)).mul (α_pos p i).le
    simpa only [mul_neg] using! h
  have h:=(hroot.mul (exp_pos (K p*z)).le).add (projectsCost_avg hend)
  simpa only [Finset.expect_neg_distrib, ← sub_eq_add_neg] using! h
set_option maxRecDepth 8192 in
lemma optimal {D} (h:X.Supported D) {I:Seg L} (ha:I.fst∈D) (hb:I.snd∈D) (z:ℝ) :
    ∃ U∈D,X.game.Opt I z U :=
  X.game.exists_opt_mem I z (X.projectsCost h z) ha hb
set_option maxRecDepth 8192 in
lemma zero_a:(0:Lab p ι L).game.a=len:=μ_zero _
variable [Nonempty ι]
set_option maxRecDepth 8192 in
lemma zero_b:(0:Lab p ι L).game.b=len:=by
  ext;simp [game_b,μ_zero]
set_option maxRecDepth 8192 in
lemma zero_band (I:Seg L):(0:Lab p ι L).game.Band I 0 0 :=
  Game.band_zero (zero_a.trans zero_b.symm)
set_option maxRecDepth 8192 in
lemma zero_value:(0:Lab p ι L).game.value ⊤ = total L:=by
  rw [Game.value_diag (zero_a.trans zero_b.symm),zero_a]
  simp [Seg.d,Seg.top_fst,Seg.top_snd]
omit [Nonempty ι] in
set_option maxRecDepth 8192 in
lemma near (Y:Lab p ι L) (e:ℝ)
    (lo:∀ l,shift (X.x l) (-e)≤Y.x l)
    (hi:∀ l,Y.x l ≤ shift (X.x l) e) :
    X.game.Near Y.game e:=by
  have move (l) (s:ℝ) (I:Seg L) :
      I.d (mass (α p l) (shift (X.x l) s))=exp (α p l*s)*I.d (X.μ l) :=
    d_mass_shift _ (X.cap l) s I
  constructor
  · intro I
    rw [game_a,game_a,show -e/ρ p=α p (none:Option ι)*e by simp [div_eq_mul_inv];ring,
      ← move]
    exact d_mass_anti (α_neg p).le (Y.cap _) ((X.cap _).shift _) (hi _) _
  · intro I
    rw [game_a,game_a,show e/ρ p=α p (none:Option ι) * -e by simp [div_eq_mul_inv];ring,
      ← move]
    exact d_mass_anti (α_neg p).le ((X.cap _).shift _) (Y.cap _) (lo _) _
  · intro I
    rw [d_b,d_b,Finset.mul_expect]
    refine avg_le fun i => ?_
    rw [show -e/θ p=α p (some i) * -e by simp [div_eq_mul_inv];ring, ← move]
    exact d_mass_mono (α_pos p i).le ((X.cap _).shift _) (Y.cap _) (lo _) _
  · intro I
    rw [d_b,d_b,Finset.mul_expect]
    refine avg_le fun i => ?_
    rw [show e/θ p=α p (some i)*e by simp [div_eq_mul_inv];ring, ← move]
    exact d_mass_mono (α_pos p i).le (Y.cap _) ((X.cap _).shift _) (hi _) _
set_option maxRecDepth 8192 in
lemma exists_band (I:Seg L):∃ e:ℝ,X.game.Band I (-e) e:=by
  choose l u h using X.cap
  obtain ⟨e,he⟩:=(Set.finite_range (fun i=>max (-l i) (u i))).bddAbove
  have hm (i):=max_le_iff.mp (he (Set.mem_range_self i))
  have hn:(0:Lab p ι L).game.Near X.game e :=
    near 0 _ _ (fun i=>(anchor_mono (neg_le.mp (hm i).1)).trans (h i).1)
      (fun i=>(h i).2.trans (anchor_mono (hm i).2))
  exact ⟨e,by simpa using (zero_band I).perturb hn⟩
end Lab
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Set hiding pair_comm
variable {X:Type*} [Flags X]
lemma empirical (x y:ℕ→X) (h:∀ n,cadd (x n) (y n)=0)
    (hy:∀ i j,i<j→0≤pair (x i) (y j))
    (z:X) (R c:ℝ) (hR:∀ n,size (x n)=R) (hc:∀ n,c≤pair (x n) z) :
    c≤0:=by
  have aux (n:ℕ):∃ u,n*c≤pair u z∧size u^2≤n*R^2 ∧
      ∀ j≥n,0≤pair u (y j):=by
    induction n with
    | zero=>exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨u,h₁,h₂,h₃⟩:=ih
      refine ⟨cadd (x n) u, ?_, ?_,fun j hj =>
        (add_nonneg (hy n j hj) (h₃ j (le_of_lt hj))).trans (pair_cadd ..)⟩
      · push_cast
        exact le_trans (by linarith [hc n]) (pair_cadd ..)
      · rw [size_sq_cadd,hR,Nat.cast_succ]
        have p:=pair_cadd (x n) (y n) u
        rw [h,pair_zero_left,pair_comm (y n) u] at p
        linarith [h₃ n le_rfl]
  by_contra! ch
  obtain ⟨n,hn⟩:=exists_nat_gt (R^2*size z^2/c^2)
  have hp:(0:ℝ)<n:=lt_of_le_of_lt (by positivity) hn
  obtain ⟨u,h₁,h₂,-⟩:=aux n
  rw [div_lt_iff₀ (by positivity)] at hn
  exact (lt_irrefl (((n:ℝ)*c)^2)) (calc
    ((n:ℝ)*c)^2≤(size u*size z)^2 :=
      pow_le_pow_left₀ (by positivity) (h₁.trans (pair_le ..)) 2
    _≤n*(R^2*size z^2):=by rw [mul_pow, ← mul_assoc];gcongr
    _<n*(n*c^2):=mul_lt_mul_of_pos_left hn hp
    _=_:=by ring)
private def centerInd (u:Obj X):X:=shift (ind u) (-len u)
private lemma pair_centerInd (hr:rate X=1) (u v:Obj X) :
    pair (centerInd u) (centerInd v)=len (u⊓v) - len u*len v:=by
  simp only [centerInd,pair_shift_left,pair_shift_right,len_shift,hr,len_ind,pair_ind]
  ring
lemma len_add_of_isCompl {L:Type*} [RankLat L] {u v:L} (h:IsCompl u v) :
    len u+len v=total L:=by
  rw [← len_val,h.inf_eq_bot,h.sup_eq_top,len_bot,zero_add,len_top]
lemma cadd_ind_of_isCompl {u v:Obj X} (h:IsCompl u v) :
    cadd (ind u) (ind v)=anchor 1:=by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq,size_sq_cadd,size_sq_ind,size_sq_ind,pair_ind,h.inf_eq_bot,len_bot,
    pair_anchor,len_cadd,len_ind,len_ind, ← ind_top,size_sq_ind,len_top,
    len_add_of_isCompl h]
  ring
lemma pair_add_ind_le {u v:Obj X} (h:IsCompl u v) (z:X) :
    pair (ind u) z+pair (ind v) z≤len z:=by
  exact (pair_cadd ..).trans (by rw [cadd_ind_of_isCompl h,pair_comm,pair_anchor,one_mul])
private lemma center_opp (hr:rate X=1) {u v:Obj X} (h:IsCompl u v) :
    cadd (centerInd u) (centerInd v)=0:=by
  rw [centerInd,centerInd,cadd_shift, ← neg_add,len_add_of_isCompl h,total_obj,hr,
    cadd_ind_of_isCompl h,shift_anchor,add_neg_cancel,anchor_zero]
lemma exists_disjoint_embeddings {I:Set ℕ} (hI:I.Infinite) :
    ∃ f:ℕ→ℕ ↪ ℕ,(∀ n,range (f n) ⊆ I) ∧
      ∀ i j,i≠j→Disjoint (range (f i)) (range (f j)):=by
  let F:=(Encodable.encode' (ℕ×ℕ)).trans (hI.natEmbedding I)
  let g:=F.trans (Function.Embedding.subtype _)
  refine ⟨fun n=>⟨fun k=>g (n,k), ?_⟩, ?_, ?_⟩
  · exact fun _ _ e=>congrArg Prod.snd (g.injective e)
  · rintro n _ ⟨k,rfl⟩
    exact (F (n,k)).property
  · refine fun i j h=>disjoint_left.mpr ?_
    rintro _ ⟨k,rfl⟩ ⟨l,e⟩
    exact h (congrArg Prod.fst (g.injective e.symm))
lemma gateAct_ind (ρ:GateAction (Obj X)) (g:Gate) (u:Obj X) :
    gateAct ρ g (ind u)=ind (ρ g u) :=
  (ρ g).toPush.push_ind _
namespace Meter.Level
variable {m:Meter X} {I:Set ℕ} {u:Obj X}
lemma exists_action (hu:m.Level I u) (e:ℕ ↪ ℕ) (he:range e ⊆ I) :
    ∃ g:Gate,g.On I∧m.Level (range e) (m.action g u):=by
  obtain ⟨_,⟨c,hc,rfl⟩,t,rfl⟩:=hu
  obtain ⟨g,o,h⟩:=m.realize_rename_id e c.bits
  refine ⟨g,o.mono (Set.union_subset ((c.on_iff).mp hc)
    ((Set.image_subset_range ..).trans he)),?_⟩
  refine ⟨_,m.ch_eval (c.rename_range e),t,?_⟩
  rw [← h c c.on_bits]
  exact cut_gateAct ..
lemma pair_le_prod (hu:m.Level I u) (hr:rate X=1) (hI:I.Infinite)
    {z:X} (hz:∀ g:Gate,g.On I→m.act g z=z) :
    pair (ind u) z≤len u*len z:=by
  obtain ⟨e,he,d⟩:=exists_disjoint_embeddings hI
  choose g hg hp using fun n=>hu.exists_action _ (he n)
  let p (n):=m.action (g n) u
  choose q hq h using fun n=>(hp n).exists_compl
  have a (n):centerInd (p n)=m.act (g n) (centerInd u):=by
    unfold p centerInd Meter.act
    rw [gateAct_shift,gateAct_ind,(m.action _).len_eq]
  suffices pair (centerInd u) z≤0 by rw [centerInd,pair_shift_left] at this;linarith
  refine empirical (fun n=>centerInd (p n)) (fun n=>centerInd (q n))
    (fun n=>center_opp hr (h n)) ?_ z (size (centerInd u)) _ ?_ ?_
  · intro i j lt
    rw [pair_centerInd hr,(hp i).len_inf (hq j) hr (d i j lt.ne),sub_self]
  · intro n;rw [a];exact size_gateAct ..
  · intro n
    rw [← pair_gateAct m.action (g n) (centerInd u),a]
    rw [show gateAct m.action (g n) z=z from hz _ (hg n)]
lemma len_inf_le (hu:m.Level I u) (hr:rate X=1) (hI:I.Infinite)
    {a:Obj X} (ha:∀ g:Gate,g.On I→m.action g a=a) :
    len (u⊓a)≤len u*len a:=by
  simpa only [pair_ind,len_ind] using hu.pair_le_prod hr hI (z:=ind a)
    (fun g h=>by rw [act,gateAct_ind,ha g h])
end Meter.Level
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Rare
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {X:Type*} [Flags X] {m:Meter X}
lemma amplify (ht:m.Tensor) {A B:Type*} {z:TapeBits→A} (hz:Balanced z)
    (f g:A→B) (hf:Balanced (fun w=>f (z w))) (hg:Balanced (fun w=>g (z w)))
    (n:ℕ) :
    ∃ v:TapeBits→Fin n→A,Balanced v ∧
      Balanced (fun w i=>f (v w i))∧Balanced (fun w i=>g (v w i)) ∧
      dist (m.read (fun w i=>f (v w i))) (m.read (fun w i=>g (v w i)))^2 =
        n*dist (m.read (fun w=>f (z w))) (m.read (fun w=>g (z w)))^2:=by
  induction n with
  | zero =>
      refine ⟨fun _=>Fin.elim0,balanced_subsingleton _,balanced_subsingleton _,
        balanced_subsingleton _, ?_⟩
      simp [m.read_subsingleton]
  | succ n ih =>
      obtain ⟨v,hv,hfv,hgv,e⟩:=ih
      let a:ℕ ↪ ℕ:=⟨(2*·),by intro i j eq;dsimp at eq;omega⟩
      let b:ℕ ↪ ℕ:=⟨(2*·+1),by intro i j eq;dsimp at eq;omega⟩
      have d:Disjoint (a '' Set.univ) (b '' Set.univ):=by
        rw [Set.disjoint_left]
        rintro _ ⟨i,_,rfl⟩ ⟨j,_,eq⟩
        change 2*j+1=2*i at eq
        omega
      have ez:=(dependsOn_univ z).rename a
      have ev:=(dependsOn_univ v).rename b
      let p w:Fin (n+1)→A:=Fin.cons (z (w ∘ a)) (v (w ∘ b))
      let k:=Fin.consEquiv (fun _:Fin (n+1)=>B)
      have ek (u:A→B) :
          (fun w i=>u (p w i)) =
          (fun w=>k (u (z (w ∘ a)),fun i=>u (v (w ∘ b) i))):=by
        funext w i
        cases i using Fin.cases <;> simp [p,k]
      refine ⟨p,((hz.rename a).prod (hv.rename b) ez ev d).equiv
        (Fin.consEquiv (fun _=>A)), ?_⟩
      have fa:=ez.map f
      have ga:=ez.map g
      have fb:=ev.map (fun t i=>f (t i))
      have gb:=ev.map (fun t i=>g (t i))
      have fp:=(hf.rename a).prod (hfv.rename b) fa fb d
      have gp:=(hg.rename a).prod (hgv.rename b) ga gb d
      rw [ek,ek g]
      refine ⟨fp.equiv k,gp.equiv k, ?_⟩
      rw [m.read_equiv fp,m.read_equiv gp,m.read_prod fp,m.read_prod gp,
        ht.dist_sq d (m.ch_read fp.fst fa) (m.ch_read gp.fst ga)
          (m.ch_read fp.snd fb) (m.ch_read gp.snd gb),
        m.dist_read_rename hf hg,m.dist_read_rename hfv hgv,e,Nat.cast_succ]
      ring
private def flip (d:Bool):Equiv.Perm Bool where
  toFun x:=x ^^ d
  invFun x:=x ^^ d
  left_inv x:=by cases x <;> cases d <;> decide
  right_inv x:=by cases x <;> cases d <;> decide
variable {n:ℕ}
private def xor (d:Fin n→Bool):Equiv.Perm (Fin n→Bool) :=
  Equiv.piCongrRight (fun i=>flip (d i))
private lemma row {A:Type*} {r:TapeBits→A} {x y:TapeBits→Fin n→Bool}
    (m:Meter X) (hn:0<n)
    (hx:Balanced (fun w=>(x w,r w))) (hy:Balanced (fun w=>(y w,r w)))
    (g:A→Fin n→Bool)
    (h:∀ w,y w=x w∨y w=xor (g (r w)) (x w)) :
    dist (m.read (fun w=>(x w,r w))) (m.read (fun w=>(y w,r w))) ≤
      2 * √(rate X):=by
  classical
  let d a:=if g a=fun _=>false then fun _=>true else g a
  have hd (a):d a≠fun _=>false:=by
    unfold d
    split
    · intro e
      simpa using congrFun e ⟨0,hn⟩
    · assumption
  refine dist_involution m hx hy (fun t=>(xor (d t.2) t.1,t.2)) ?_ ?_ ?_
  · rintro ⟨v,a⟩
    exact Prod.ext ((xor (d a)).symm_apply_apply v) rfl
  · rintro ⟨v,a⟩ e
    refine hd a (funext fun i => ?_)
    have l:v i=(v i ^^ d a i):=congrFun (congrArg Prod.fst e) i
    cases hv:v i <;> simpa [hv] using l.symm
  · intro w
    rcases h w with e|e
    · left;simp [e]
    by_cases k:g (r w)=fun _=>false
    · left
      rw [e,k]
      exact Prod.ext (funext fun i=>Bool.xor_false _) rfl
    · right;simpa [d,k]
variable {A:Type*}
private lemma block [Finite A] (m:Meter X)
    (a:A) (hn:0<n) (hn':2*n≤Nat.card A)
    {x y:TapeBits→Fin n→Bool} (rc:TapeBits→(Fin n→A)×(Fin n→A))
    (hx:Balanced (fun w=>(x w,rc w)))
    (D:((Fin n→A)×(Fin n→A))→Fin n→Bool)
    (hd:∀ z i,D z i=true→z.1 i=a∧z.2 i=a)
    (e:∀ w,y w=xor (D (rc w)) (x w)) :
    dist (m.read x) (m.read y)≤4 * √(rate X):=by
  obtain ⟨p,g,hg⟩:=packing a hn' D hd
  let r w:=(p (rc w)).1
  let c w:=(p (rc w)).2
  have bx:Balanced (fun w=>(x w,r w,c w)) :=
    hx.equiv (Equiv.prodCongr (Equiv.refl _) p)
  let k:=Equiv.prodCongrLeft (fun z=>xor (D (p.symm z)))
  have ek (w):(y w,r w,c w)=k (x w,r w,c w):=by
    refine Prod.ext ?_ rfl
    change y w=xor (D (p.symm (p (rc w)))) (x w)
    rw [p.symm_apply_apply,e]
  have fy:Balanced (fun w=>(y w,r w,c w)):=(funext ek).symm ▸ bx.equiv k
  have eq (w):y w=x w ∨
      (y w=xor (g (r w)) (x w)∧y w=xor (g (c w)) (x w)):=by
    rw [e]
    by_cases h:D (rc w)=fun _=>false
    · left
      rw [h]
      exact funext fun _=>Bool.xor_false _
    · right
      simp [r,c,(hg _ h).1,(hg _ h).2]
  rw [show (4:ℝ)=2+2 by norm_num,add_mul]
  refine (dist_payload m bx k ek).trans (add_le_add ?_ ?_)
  · exact row m hn (bx.equiv (Equiv.prodAssoc ..).symm).fst
      (fy.equiv (Equiv.prodAssoc ..).symm).fst g fun w=>(eq w).imp_right And.left
  · let swap:=Equiv.prodCongr (Equiv.refl (Fin n→Bool))
      (Equiv.prodComm (Fin n→A) (Fin n→A))
    exact row m hn ((bx.equiv swap).equiv (Equiv.prodAssoc ..).symm).fst
      ((fy.equiv swap).equiv (Equiv.prodAssoc ..).symm).fst g
      fun w=>(eq w).imp_right And.right
lemma square_pair (ht:m.Tensor) (k:ℕ) (hn:0<n) (hn':2*n≤2^k) :
    ∃ x y:TapeBits→Bool,Balanced x∧Balanced y ∧
      prob (fun w=>x w≠y w)=((2^k)^2)⁻¹ ∧
      n*dist (m.read x) (m.read y)^2≤(4 * √(rate X))^2:=by
  let A:=Fin (2^k)
  let a:A:=⟨0,pow_pos (by decide) _⟩
  have ca:Nat.card A=2^k:=Nat.card_fin _
  have card:Nat.card (Bool×A×A)=2^(1+(k+k)):=by
    rw [Nat.card_prod,Nat.card_prod,ca,pow_add,pow_add,pow_one,
      Nat.card_eq_fintype_card,Fintype.card_bool]
  obtain ⟨z,-⟩:=Reg.exists_disjoint card ∅
  let d (t:A×A):=decide (t=(a,a))
  let g (t:Bool×A×A):=flip (d t.2) t.1
  have hy:Balanced (fun w=>g (z w)) :=
    (z.balanced.equiv (Equiv.prodCongrLeft fun t=>flip (d t))).fst
  refine ⟨_,_,z.balanced.fst,hy,?_,?_⟩
  · have e (t:Bool×A×A):t.1≠g t↔t.2=(a,a):=by
      rcases t with ⟨b,t⟩
      by_cases h:t=(a,a) <;> cases b <;> simp [g,d,h,flip]
    rw [prob_congr (fun w=>e (z w)),z.balanced.snd.prob_eq,Nat.card_prod,ca]
    simp [sq]
  obtain ⟨v,hv,-,-,e⟩:=amplify ht z.balanced Prod.fst g z.balanced.fst hy n
  rw [← e]
  let rc (w):=(fun i=>(v w i).2.1,fun i=>(v w i).2.2)
  refine pow_le_pow_left₀ dist_nonneg (block m a hn (ca.symm ▸ hn') rc ?_
    (fun t i=>d (t.1 i,t.2 i)) ?_ (fun _=>rfl)) _
  · exact (hv.equiv (Equiv.arrowProdEquivProdArrow ..)).equiv
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowProdEquivProdArrow ..))
  · simp [d]
end OAI.NumberTheory.RFS.Rare
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Flag
variable {X Y Z:V.Flag}
lemma pair_marker (X:V.Flag) (U:V.Sub):X.pair U.flag=X.moment U :=
  (X.pair_comm _).trans (U.pair_flag X)
lemma moment_mono (h:X.Within 0 1):Monotone X.moment:=by
  intro u v e
  have l:=moment_mono_slope ((within_iff _ _ _ G.mod_zero G.mod_one).mp h).1 e
  rw [moment_const,moment_const] at l
  simpa using l
lemma pair_mono (h:X.Within 0 1) (e:Y≤Z):X.pair Y≤X.pair Z:=by
  rw [pair_comm X Y,pair_comm X Z,pair,pair]
  have l:=(legal_moment.app (legal_auto V)).app (legal_auto X)
  rw [lift_layer _ _ l,lift_layer _ _ l]
  apply Piece.integral_le
  intro t
  rw [density_val,density_val]
  exact sub_le_sub (moment_mono h (e t)) le_rfl
lemma moment_nonneg (h:X.Within 0 1) (u:V.Sub):0≤X.moment u :=
  X.moment_bot ▸ moment_mono h bot_le
lemma moment_slope (h:X.Within 0 1) {u v:V.Sub} (e:u≤v) :
    X.moment v - X.moment u≤v.dim - u.dim:=by
  have l:=moment_mono_slope ((within_iff _ _ _ G.mod_zero G.mod_one).mp h).2 e
  simpa using l
lemma moment_le (h:X.Within 0 1) (u:V.Sub):X.moment u≤u.dim :=
  by simpa using moment_slope h (bot_le (a:=u))
lemma moment_mid (X Y:V.Flag) (U) :
    (X.moment U+Y.moment U)/2≤(X.mid Y).moment U:=by
  simp only [←pair_marker];exact mid_pair ..
lemma tr_mid (X Y:V.Flag):(X.mid Y).tr=(X.tr+Y.tr)/2:=by
  exact Flag.tr_mid X Y
lemma moment_lip (U:V.Sub) (X Y:V.Flag) :
    |X.moment U - Y.moment U| ≤ X.d Y*(1+V.dim):=by
  simp only [←pair_marker]
  apply (pair_lip ..).trans
  apply mul_le_mul_of_nonneg_left _ (d_nonneg ..)
  linarith only [norm_unit U.flag_within,sq_nonneg (U.flag.norm-1/2)]
variable {W:C.Obj} (f:Hom V W)
def fill (X:V.Flag):=X.tr - X.moment f.ker
lemma legal_fill:Legal (@fill G kx C):=by unfold fill;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Scale.legal_sub w13) (Plot.app (Plot.app (legal_tr w13) (((w4.reindex w6).reindex w10).reindex w14)) w16)) (Plot.app (Plot.app (Plot.app (legal_moment w13) (((w4.reindex w6).reindex w10).reindex w14)) w16) (Plot.app (Plot.app (Plot.app (Hom.legal_ker w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14)))))))))))))
lemma fill_mid (X Y:V.Flag):fill f (X.mid Y)≤(fill f X+fill f Y)/2:=by
  rw [fill,tr_mid,fill,fill];linarith only [moment_mid X Y f.ker]
lemma fill_lip (X Y:V.Flag) : |fill f X - fill f Y| ≤ X.d Y*(2+2*V.dim):=by
  rw [fill,fill,←moment_top,←moment_top]
  exact abs_le.mpr (by constructor <;>
    linarith only [abs_le.mp (moment_lip ⊤ X Y),abs_le.mp (moment_lip f.ker X Y)])
lemma fill_marker (U:V.Sub):fill f U.flag=(f.image U).dim:=by
  rw [fill,U.tr_flag,U.moment_flag,inf_comm]
  linarith only [f.dim_inf_ker_add_image U]
lemma fill_nonneg (h:X.Within 0 1):0≤fill f X :=
  sub_nonneg.mpr (by rw [←moment_top];exact moment_mono h le_top)
lemma fill_le (h:X.Within 0 1):fill f X≤V.dim:=by
  rw [fill,←moment_top]
  apply (sub_le_self _ (moment_nonneg h _)).trans
  simpa using moment_le h ⊤
lemma pay_marker (U) (h:X.Within 0 1) :
    X.moment U≤fill f X+(U⊓f.ker).dim:=by
  rw [fill,←moment_top]
  linarith only [X.supermodular_moment U f.ker,moment_le h (U⊓f.ker),
    moment_mono h (le_top (a:=U⊔f.ker))]
lemma fill_lift (X:V.Flag):fill f X=X.lift (fun U=>(f.image U).dim):=by
  rw [fill,tr,moment]
  have l:Legal (fun u:V.Sub=>(f.ker⊓u).dim) :=
    legal_fun fun P _ h=>((Sub.legal_dim P).app (legal_auto V P)).app
      ((((Sub.legal_inf P).app (legal_auto V P)).app (legal_auto f.ker P)).app h)
  rw [← lift_sub _ _ _ (Sub.legal_dim.app (legal_auto V)) l]
  apply congrArg X.lift
  funext u
  rw [inf_comm]
  linarith only [f.dim_inf_ker_add_image u]
lemma fill_leak (h:X.Within 0 1):fill f X=X.leak f 0:=by
  rw [fill_lift]
  have l:Legal (fun U=>(f.image U).dim) :=
    legal_fun fun P _ h=>((Sub.legal_dim P).app (legal_auto W P)).app
      (((((Hom.legal_image P).app (legal_auto V P)).app (legal_auto W P)).app
        (legal_auto f P)).app h)
  rw [lift_layer _ _ l,leak_layer]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [density_val,leakDensity_val]
  unfold Sub.leak
  simp only [cut_zero]
  split
  · rw [h.low ‹_›];simp
  · simp
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
namespace OAI.NumberTheory.RFS.Edge
open Conjectures.Bsd.SeedC03.HeckeWeil.AR ProbabilityTheory
abbrev Dir (u:Param):=Fin u.d→ℤ
abbrev Key (u:Param):=Fin u.d→u.Γ
variable {u:Param} {X:Type*} [Flags X]
  (m:Meter X) (p:Packet u) (q:Key u) (e:Dir u)
def joint (w:TapeBits):=(p.tag q e w,p.b w)
lemma balanced:Balanced (joint p q e):=(p.balanced_retag q e).snd
lemma joint_dep:DependsOn (joint p q e) p.bits :=
  (p.tag_dep q e).prod (p.b.dep.mono p.b_subset)
def code:u.Γ := ∑ i,e i•q i
lemma tag_code (w) :
    p.tag q e w=p.tag q 0 w+(p.b w:ℤ)•code q e:=by
  simp only [Packet.tag,tag,Pi.zero_apply,mul_zero,add_zero,add_smul,mul_smul,
    Finset.sum_add_distrib,code,Finset.smul_sum]
  abel
lemma tag_base:DependsOn (p.tag q 0) p.m.bits:=by
  intro x y h
  simp [Packet.tag,tag,p.m.dep h]
def root:=m.f u (joint p q 0)
def point:=m.f u (p.tag q e)
def bit:=m.f u p.b
def cell:Option u.Γ→X
  | none=>root m p q
  | some c=>point m p q (Function.invFun (code q) c)
lemma point_ch:m.Ch p.bits (point m p q e) :=
  m.ch_f u (p.balanced_tag q e) (p.tag_dep q e)
lemma base_ch:m.Ch p.m.bits (point m p q 0) :=
  m.ch_f u (p.balanced_tag q 0) (tag_base p q)
lemma bit_ch:m.Ch p.b.bits (bit m p) :=
  m.ch_f u p.b.balanced p.b.dep
lemma cell_ch:∀ c,m.Ch p.bits (cell m p q c)
  | none=>m.ch_f u (balanced ..) (joint_dep ..)
  | some _=>point_ch ..
lemma cell_center (c):len (cell m p q c)=0:=by
  cases c <;> exact m.len_f ..
lemma cell_code:cell m p q (some (code q e))=point m p q e:=by
  rw [cell,point,point]
  refine congrArg (m.f u) (funext fun w => ?_)
  rw [tag_code _ _ e,tag_code,Function.apply_invFun_apply (f:=code q)]
lemma split:root m p q=cadd (point m p q e) (bit m p):=by
  have eq:=m.f_congr u (balanced p q 0) (balanced p q e) (fun x y=>by
    rw [joint,joint,joint,joint,tag_code p q e x,tag_code p q e y]
    simp only [Prod.mk.injEq,and_congr_left_iff]
    intro h;rw [h,add_left_inj])
  exact eq.trans (m.f_prod u (balanced ..))
lemma bit_size (hn:rate X=1):size (bit m p)=1:=by
  apply (sq_eq_sq₀ (size_nonneg _) zero_le_one).mp
  rw [bit,m.size_f_sq u p.b.balanced,hn,one_mul,one_pow,Nat.card_fin]
  exact div_self u.h_pos.ne'
lemma bit_law (hn:rate X=1):displ 0 (bit m p)=gaussianReal 0 1:=by
  rw [bit,m.law_f u p.b.balanced,hn,ENNReal.ofReal_one,one_smul,Nat.card_fin,
    show Real.log u.r=u.h from rfl,div_self u.h_pos.ne',Real.toNNReal_one]
lemma cell_law (hn:rate X=1) (c) :
    ∃ V:NNReal,(V:ℝ)≤u.P∧displ 0 (cell m p q c)=gaussianReal 0 V:=by
  cases c with
  | some _ =>
    rw [cell,point,m.law_f u (p.balanced_tag ..),hn,ENNReal.ofReal_one,one_smul]
    refine ⟨_, ?_,rfl⟩
    change ((u.g/u.h).toNNReal:ℝ)≤_
    rw [Real.coe_toNNReal _ (by (have:=u.h_pos;have:=u.g_pos;positivity))]
    (rw [u.g_real,mul_div_cancel_right₀ _ u.h_pos.ne'];linarith only [u.ubP])
  | none =>
    rw [cell,root,m.law_f u (balanced ..),hn,ENNReal.ofReal_one,one_smul,Nat.card_prod,
      Nat.card_fin,Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (Nat.card_pos (α:=u.Γ)).ne')
        (by exact_mod_cast u.r_pos.ne')]
    refine ⟨_, ?_,rfl⟩
    change (((u.g+u.h)/u.h).toNNReal:ℝ)≤_
    rw [Real.coe_toNNReal _ (by (have:=u.h_pos;have:=u.g_pos;positivity))]
    (rw [u.g_real,add_div,mul_div_cancel_right₀ _ u.h_pos.ne',div_self u.h_pos.ne'];linarith only [u.ubP])
lemma displ_add_left [ScoreTheory X] (x y:X) :
    displ x (cadd x y)=displ 0 y:=by
  obtain ⟨_,h,hx,hy⟩:=exists_maxFlat_pair x y
  obtain ⟨μ,law⟩:=h.scores
  have e:=law.map_diff hx (h.flat.cadd_mem hx hy)
  have f:=law.map_eval hy
  rw [ENNReal.ofReal_one,one_smul] at e f
  rw [← e, ← f]
  refine MeasureTheory.Measure.map_congr ((law.ae_cadd hx hy).mono fun ω hw => ?_)
  dsimp only
  rw [hw,add_sub_cancel_left]
lemma point_diff [ScoreTheory X] [LawTheory X] (hn:rate X=1) :
    displ (root m p q) (point m p q e)=gaussianReal 0 1:=by
  rw [← displ_rev,split m p q e,displ_add_left,bit_law _ _ hn,gaussianReal_map_neg,neg_zero]
lemma cell_diff [ScoreTheory X] [LawTheory X] (hn:rate X=1) (c) :
    displ (cell m p q none) (cell m p q (some c))=gaussianReal 0 1 :=
  point_diff m p q _ hn
end OAI.NumberTheory.RFS.Edge
end
noncomputable section
namespace OAI.NumberTheory.RFS.Activation
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Set
universe u
variable {L:Type u} [RankLat L]
def deficit (f:L→ℝ) (U:L):ℝ:=f U - f ⊤
structure GoodCost (D:Set L) (f:L→ℝ):Prop where
  base:IsBasisLattice D
  bot:f ⊥ = 0
  submod:∀ U∈D, ∀ V∈D,f (U⊓V)+f (U⊔V)≤f U+f V
  nonneg:∀ U∈D,0≤deficit f U
lemma GoodCost.separates {D:Set L} {f} (hf:GoodCost D f)
    {ι:Type} [Fintype ι] (b:Blocks L ι) (hb:∀ i,b.block i∈D)
    (hs : ∑ i,f (b.block i)≤f ⊤):b.Separates D f :=
  ⟨hf.base,hb,hf.bot,hf.submod,hs⟩
variable [FlagTheory.{u}]
def tally (f:L→ℝ) (x:F L) (a b:ℝ) :=
  ∫ t in Ioc a b,f (cut x t)
variable {D:Set L} {x y:F L} {a b c d:ℝ} {f g:L→ℝ}
lemma tally_mono (hx:Simple x) (hy:Simple y)
    (h:∀ t∈Ioc a b,f (cut x t)≤g (cut y t)):tally f x a b≤tally g y a b :=
  setIntegral_mono_on (hx.integrableOn _) (hy.integrableOn _) measurableSet_Ioc h
lemma tally_sub_le (hx:Simple x) (h:∀ t,0≤f (cut x t)) (ha:c≤a) (hb:b≤d) :
    tally f x a b≤tally f x c d :=
  setIntegral_mono_set (hx.integrableOn _) (.of_forall h) (ae_of_all _ (Ioc_subset_Ioc ha hb))
lemma tally_nonneg (h:∀ t,0≤f (cut x t)):0≤tally f x a b:=integral_nonneg h
lemma tally_const (x:F L) (r:ℝ) (hab:a≤b) :
    tally (fun _=>r) x a b=(b - a)*r:=by
  simp [tally,Real.volume_real_Ioc,hab]
lemma tally_add (hx:Simple x) (f g:L→ℝ) (a b:ℝ) :
    tally (fun U=>f U+g U) x a b=tally f x a b+tally g x a b :=
  integral_add (hx.integrableOn _) (hx.integrableOn _)
lemma tally_shift (f:L→ℝ) (x:F L) (s a b:ℝ) :
    tally f (shift x s) a b=tally f x (a-s) (b-s):=by
  unfold tally
  simp_rw [cut_shift]
  rw [← (measurePreserving_sub_right volume s).setIntegral_preimage_emb
    (MeasurableEquiv.subRight s).measurableEmbedding _ (Ioc (a-s) (b-s))]
  simp
namespace GoodCost
variable (hf:GoodCost D f)
include hf
lemma tally_eq (hx:Simple x) (h:InCap a b x) (hab:a≤b) :
    tally (deficit f) x a b=spread f x - b*f ⊤ := by
  unfold deficit tally
  rw [hx.spread_eq hf.bot h,integral_sub (hx.integrableOn _) (integrable_const _),
    setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul]
  ring
omit [FlagTheory] in
lemma deficit_sup {U V} (hU:U∈D) (hV:V∈D) :
    deficit f (U⊔V)≤deficit f U+deficit f V:=by
  have h:=hf.nonneg _ (hf.base.infClosed hU hV)
  unfold deficit at *
  linarith only [hf.submod _ hU _ hV,h]
lemma tally_cadd (hx:SimpleOn D x) (hy:SimpleOn D y)
    (h:InCap a b x) (h':InCap c d y) (hab:a≤b) (hcd:c≤d) :
    tally (deficit f) (cadd x y) (a+c) (b+d) ≤
      tally (deficit f) x a b+tally (deficit f) y c d:=by
  rw [hf.tally_eq hx.simple h hab,hf.tally_eq hy.simple h' hcd,
    hf.tally_eq (hx.simple.cadd hy.simple) (cap_cadd h h') (add_le_add hab hcd)]
  linarith only [hx.spread_cadd_le hy hf.base.toIsSublattice hf.bot hf.submod]
end GoodCost
lemma cadd_anchor_sup (x y:F L) (c:ℝ) :
    cadd x (anchor c⊔y)=shift x c⊔cadd x y:=by
  obtain ⟨S,hS,hx,hy⟩:=exists_maxFlat_pair x y
  obtain ⟨μ,h⟩:=hS.scores
  have ha:=hS.anchor_mem c
  have hc:=hS.flat.cadd_mem hx hy
  have hd:=hS.shift_mem hx c
  have hm:=hS.sup_mem ha hy
  refine h.eq_of_ae hS (hS.flat.cadd_mem hx hm) (hS.sup_mem hd hc) ?_
  filter_upwards [h.ae_cadd hx hy,h.ae_shift hx c,h.ae_anchor c,
    h.ae_cadd hx hm,h.ae_sup ha hy,h.ae_sup hd hc]
  intros
  simp [*, add_max]
lemma GoodCost.tally_cadd_tail (hf:GoodCost D f)
    (hx:SimpleOn D x) (hy:SimpleOn D y)
    (h:InCap a b x) (h':y≤anchor d) (hab:a≤b) (hcd:c≤d) :
    tally (deficit f) (cadd x y) (b+c) (b+d) ≤
      tally (deficit f) x a b+tally (deficit f) y c d:=by
  let z:=anchor c⊔y
  have hz:SimpleOn D z :=
    (hf.base.simpleOn_anchor _).sup hy hf.base.toIsSublattice
  have hz':InCap c d z:=⟨le_sup_left,sup_le (anchor_mono hcd) h'⟩
  have hcost:=hf.tally_cadd hx hz h hz' hab hcd
  have he:tally (deficit f) z c d=tally (deficit f) y c d :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht=>by
      simp [z,cut_sup,cut_anchor,ht.1.not_ge]
  rw [he] at hcost
  have hm:=hx.cadd hz hf.base.toIsSublattice
  refine le_trans ?_ ((tally_sub_le hm.simple (fun t=>hf.nonneg _ (hm.mem t))
    (add_le_add hab (le_refl c)) le_rfl).trans hcost)
  refine le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_)
  simp [z,cadd_anchor_sup,cut_sup,cut_shift,h.cut_bot (lt_sub_iff_add_lt.mpr ht.1)]
lemma GoodCost.tally_cadd_tax (hf:GoodCost D f)
    (hx:SimpleOn D x) (hy:SimpleOn D y)
    (h:InCap a b x) (h':y≤anchor d) (hab:a≤b) (hcd:c≤d)
    {tax:L→ℝ} (htax:MonotoneOn tax D) :
    tally (fun U=>deficit f U+tax U) (cadd x y) (b+c) (b+d) ≤
      tally (deficit f) x a b+tally (fun U=>deficit f U+tax U) y c d:=by
  have hm:=hx.cadd hy hf.base.toIsSublattice
  have hn:=hy.shift b
  have hle:cadd x y ≤ shift y b:=(cadd_mono h.2 le_rfl).trans_eq (anchor_cadd ..)
  have he:tally tax (shift y b) (b+c) (b+d)=tally tax y c d:=by simp [tally_shift]
  rw [tally_add hm.simple,tally_add hy.simple, ← add_assoc, ← he]
  apply add_le_add (hf.tally_cadd_tail hx hy h h' hab hcd)
  exact tally_mono hm.simple hn.simple fun t _=>htax (hm.mem t) (hn.mem t) (cut_mono hle t)
end OAI.NumberTheory.RFS.Activation
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Flag
variable {X Y:C.Obj} {I:NSA.Obj.{0}} [G.Small I] {A:I→C.Obj}
variable {l:Legal A} {x y:∀ i,(A i).Flag} {lx:Legal x} {ly:Legal y}
lemma via_eval (i):(Flag.pi x l lx).Via (Hom.eval A i) (x i):=by
  intro t;rw [Hom.image_le]
  intro _ _ h;rw [Hom.mem_preimage,Hom.eval_apply];exact Sub.eval_mem h i
lemma via_single (i):(x i).Via (Hom.single A i) (Flag.pi x l lx):=by
  intro t;rw [Hom.image_le,cut_pi,Hom.preimage_single_pi l (legal_cut_pi l lx t)]
private lemma legalSumFlags (l:Legal A) (lx:Legal x) (ly:Legal y) :
    Legal (fun i=>x i+y i) :=
  legal_fun fun _ _ h=>((Flag.legal_add.map (l.map h)).app (lx.map h)).app (ly.map h)
lemma plus_pi:Flag.pi x l lx+Flag.pi y l ly =
    Flag.pi (fun i=>x i+y i) l (legalSumFlags l lx ly):=by
  have q:=legalSumFlags l lx ly
  apply le_antisymm
  · intro t;refine Sub.le_iff.mpr fun _ h => ?_
    rw [cut_pi,Sub.mem_pi l (legal_cut_pi l q t)];intro i
    rw [←Hom.eval_apply]
    exact ((via_eval i).plus (via_eval i)) t (Hom.mem_image_of_mem _ h)
  · intro t
    rw [cut_pi,Sub.pi_eq_join l (legal_cut_pi l q t)]
    refine Sub.join_le ?_ ?_
    · intro i;exact ((via_single i).plus (via_single i)) t
    · refine legal_fun fun P _ hi => ?_
      have hs:=((((Hom.legal_single P).app (legal_auto I P)).app
        (plot_proof (fun _=>(inferInstance:G.Small I)))).app (l P)).app hi
      exact ((((Hom.legal_image P).app (l.map hi)).app (legal_auto (Obj.pi A) P)).app
        hs).app ((legal_cut_pi l q t).map hi)
lemma via_sum {x:X.Flag} {y:Y.Flag} {f:I→(Hom X Y)}
    (h:∀ i,x.Via (f i) y) (lf:Legal f:=by assumption) :
    x.Via (Hom.sum f) y:=by
  intro t;rw [Hom.image_le]
  refine Sub.le_iff.mpr fun z hx => ?_
  rw [Hom.mem_preimage,Hom.sum_apply lf]
  refine Sub.sum_mem _ (fun i=>h i t (Hom.mem_image_of_mem _ hx)) ?_
  exact legal_fun fun P _ hi=>((((Hom.legal_apply P).app (legal_auto X P)).app
    (legal_auto Y P)).app (lf.map hi)).app (legal_auto z P)
lemma via_copi {f:∀ i,Hom (A i) Y} {g:Y.Flag}
    (h:∀ i,(x i).Via (f i) g) (lf:Legal f:=by assumption) :
    (Flag.pi x l lx).Via (Hom.copi f) g:=by
  intro t
  rw [cut_pi,Hom.image_copi_pi l lf (legal_cut_pi l lx t)]
  exact Sub.join_le (fun i=>h i t) (legal_fun fun P _ e =>
    ((((Hom.legal_image P).app (l.map e)).app (legal_auto Y P)).app
      (lf.map e)).app ((legal_cut_pi l lx t).map e))
lemma Axis.pi (h:∀ i,Axis (x i) (y i)):Axis (Flag.pi x l lx) (Flag.pi y l ly):=by
  rw [Axis,plus_pi]
  have e:(fun i=>x i+y i)=fun _=>0:=funext fun i=>(h i).add
  apply HX.Obj.Flag.ext
  intro t
  simp only [cut_pi,e,cut_zero]
  split
  · exact Sub.pi_top l
  · exact Sub.pi_bot
lemma leak_fee {X:V.Flag} {y:Y.Flag} {f:Hom V Y}
    {e:(fixed ℝ)} {m:G.Mod e}
    (h:(X.shift (-e) m.neg).Via f y) (n:0≤e) :
    X.leak f y≤G.res e*V.dim:=by
  apply (X.leak_triangle f y (X.shift (-e) m.neg) y).trans
  rw [h.leak,over_self,add_zero,add_zero]
  have h0:0≤G.res e:=by
    rw [← G.res_zero];exact (Scale.res_le_iff G.mod_zero m).mpr (.of_le n)
  conv_rhs=>rw [←max_eq_left h0]
  exact over_le_of_le_shift (ma:=m) (by simp)
variable (x y z:V.Flag) (a b:(fixed ℝ)) (m:G.Mod a) (n:G.Mod b)
lemma add_shift:x+y.shift a m=(x+y).shift a m:=by
  rw [plus_comm,shift_add,y.plus_comm]
lemma cancel_shift:x.shift a m+y.shift (-a) m.neg=x+y:=by
  rw [shift_add,add_shift,shift_shift];simp
lemma cancel_ring :
    ringBack (x.shift a m) (y.shift (-a) m.neg) z=ringBack x y z:=by
  rw [ringBack,add_shift z,cancel_shift];rfl
end OAI.NumberTheory.EllipticRank.SAM
end
section
section
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical
open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
variable {K:Type} [Field K] [NumberField K] (E:WeierstrassCurve K) [E.IsElliptic]
variable {H M:IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
variable {m q N r:ℕ}
def Pack (H:IntermediateField K (L K)) (m N r:ℕ) (R:H→Prop) :=
    ∃ a:Fin N→Cand E H (2*m),
      (∀ i,coc E (a i)∧trial E (a i) r R) ∧ ∀ i j,i<j → ¬equiv E m (a i) (a j)
lemma monotone_pack {R S:H→Prop} (h:∀ x,R x→S x)
    (hp:Pack E H m N r R):Pack E H m N r S:=by
  obtain ⟨a,ha,hb⟩:=hp
  refine ⟨a,fun i=>⟨(ha i).1,?_⟩,hb⟩
  obtain ⟨A,hA,e,k⟩:=(ha i).2
  refine ⟨A,fun j l=>h _ (hA j l),e,fun σ t => ?_⟩
  obtain ⟨B,hB,hh⟩:=k σ t
  exact ⟨B,fun j l=>h _ (hB j l),hh⟩
lemma equal_classes (d:SplitData E (2*m) M H) {x y:C E m} {a b:Cand E H (2*m)}
    (hx:∀ σ,x.val σ=2•rise E a σ) (hy:∀ σ,y.val σ=2•rise E b σ)
    (he:(Quot.mk _ x:Sel E m)=Quot.mk _ y):equiv E m a b:=by
  obtain ⟨t,ht,ht'⟩:=ArithmeticFibre.lift_difference (diff E) (fun z:C E m=>z.val)
    (tors E m) (fun z w ⟨t,h1,h2⟩=>⟨t,h1,funext h2⟩) he
  have h2:(2*m)•t=0:=by rw [mul_smul,show m•t=0 from ht];rfl
  obtain ⟨u,hu⟩:=d.lift_division t ⟨0,by rw [map_zero,h2]⟩
  change embed E H.val u=t at hu
  have hm:m•u=0:=by
    apply Affine.Point.map_injective (W':=E.toAffine) H.val
    change embed E H.val (m•u)=embed E H.val 0
    rw [map_nsmul,hu,map_zero];exact ht
  have hu':(2*m)•u=0:=by rw [mul_smul,hm];rfl
  refine ⟨⟨u,hu'⟩,hm,?_⟩
  intro σ
  obtain ⟨ρ,hρ⟩:=AlgEquiv.restrictNormalHom_surjective (F:=K) (K₁:=H) (L K) σ
  change res H ρ=σ at hρ
  subst σ
  have hs:=congrFun ht' ρ
  change x.val ρ - y.val ρ=act E ρ t - t at hs
  rw [hx,hy,← hu,act_embed] at hs
  apply Affine.Point.map_injective (W':=E.toAffine) H.val
  rw [map_sub,map_sub,map_nsmul,map_nsmul]
  exact hs
lemma blocked (d:SplitData E (2*m) M H) (hm:2 ≤ m) (hlt:Nat.card (Sel E m)<N) :
    ∃ r, ¬Pack E H m N r (IsIntegral ℤ):=by
  by_contra! h
  have:=over_finite (K:=K) (H:=H)
  have:=(tors_card E d).1
  unfold Pack at h
  obtain ⟨a,ha⟩:=frequently_exists.mp (Eventually.frequently (f:=u) (Eventually.of_forall h))
  have hf:=(Ultrafilter.frequently_iff_eventually (f:=U)).mp ha
  obtain ⟨_,hc,hne⟩:=hf.exists
  let f:Fin N→C E m:=fun i=>⟨fun σ=>2•rise E (a i) σ,
    doubled E d hm (hc i).1 (hf.mono fun _ hn=>(hn.1 i).2)⟩
  let g:Fin N→Sel E m:=fun i=>Quot.mk _ (f i)
  have aux (i j) (hij:i<j) (he:g i=g j):False :=
    hne i j hij (equal_classes E d (x:=f i) (y:=f j) (fun _=>rfl) (fun _=>rfl) he)
  have inj:Function.Injective g:=by
    intro i j he
    exact le_antisymm (le_of_not_gt fun hij=>aux j i hij he.symm)
      (le_of_not_gt fun hij=>aux i j hij he)
  have:=(countLaw K E m hm).1
  exact hlt.not_ge ((Nat.card_fin N).symm.le.trans (Nat.card_le_card_of_injective g inj))
end Witness
end
end PRank
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.Panels
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G:Scale} {κ:Sig G} {H:HX G κ}
variable {I:Type} (P:Panels H I)
variable {X Y:H.Obj} {s:Obs G} {U:X.Sub}
lemma natural_apply (i) (f:(HX.Hom X Y)) (x:X.El s) :
    P.proj i Y (f x)=f (P.proj i X x):=by
  rw [← Hom.comp_apply,P.natural,Hom.comp_apply]
lemma idem_apply (i) (x:X.El s) :
    P.proj i X (P.proj i X x)=P.proj i X x:=by
  rw [← Hom.comp_apply,P.idem]
lemma orthog_apply {i j} (h:i≠j) (x:X.El s) :
    P.proj i X (P.proj j X x)=0:=by
  rw [← Hom.comp_apply,P.orthog h,Hom.zero_apply]
lemma proj_mem (i) {x:X.El s} (h:((U).contains x)):((U).contains (P.proj i X x)):=by
  obtain ⟨y,rfl⟩:=Sub.exists_inc h
  rw [P.natural_apply]
  exact U.inc_mem _
lemma mem_image (i) {x:X.El s} :
    (((P.proj i X).image U).contains x)↔((U).contains x)∧P.proj i X x=x:=by
  rw [Hom.mem_image]
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨P.proj_mem i h,P.idem_apply ..⟩
  · exact fun ⟨h,e⟩=>⟨x,h,e⟩
lemma image_le (i) (U:X.Sub):(P.proj i X).image U≤U:=by
  intro _ _ hx
  exact ((P.mem_image i).mp hx).1
lemma image_inf (i) (U V:X.Sub) :
    (P.proj i X).image (U⊓V)=(P.proj i X).image U⊓(P.proj i X).image V:=by
  apply HX.Obj.Sub.ext;intro x
  simp only [mem_image,Sub.mem_inf]
  tauto
lemma sum_mem_sup (F:Finset I) {x:X.El s} (hx:((U).contains x)) :
    ((F.sup (fun i=>(P.proj i X).image U)).contains ((∑ i∈F,P.proj i X) x)):=by
  classical
  induction F using Finset.induction_on with
  | empty=>simp
  | insert i F h ih =>
    rw [Finset.sum_insert h,Finset.sup_insert,Hom.add_apply]
    exact Sub.mem_sup.mpr ⟨_,Hom.mem_image.mpr ⟨x,hx,rfl⟩,_,ih,rfl⟩
lemma dim_sup (F:Finset I) (U:X.Sub) :
    (F.sup (fun i=>(P.proj i X).image U)).dim = ∑ i∈F,((P.proj i X).image U).dim:=by
  classical
  induction F using Finset.induction_on with
  | empty=>simp
  | insert i F h ih =>
    have ker:(F.sup (fun j=>(P.proj j X).image U))≤(P.proj i X).ker:=by
      apply Finset.sup_le
      intro j hj _ x hx
      obtain ⟨x,_,rfl⟩:=Hom.mem_image.mp hx
      exact Hom.mem_ker.mpr (P.orthog_apply (ne_of_mem_of_not_mem hj h).symm x)
    have dis:(P.proj i X).image U⊓F.sup (fun j=>(P.proj j X).image U) = ⊥ := by
      apply bot_unique
      intro _ x hx
      rw [Sub.mem_inf,mem_image] at hx
      exact Sub.mem_bot.mpr (hx.1.2.symm.trans (Hom.mem_ker.mp (ker hx.2)))
    rw [Finset.sum_insert h,Finset.sup_insert, ← ih, ← Sub.dim_inf_add_sup,dis,
      Sub.dim_bot,zero_add]
variable [Fintype I]
lemma sup_image (U:X.Sub):Finset.univ.sup (fun i=>(P.proj i X).image U)=U:=by
  apply le_antisymm (Finset.sup_le (fun i _=>P.image_le ..))
  intro _ _ hx
  simpa only [P.total,Hom.id_apply] using P.sum_mem_sup Finset.univ hx
lemma sum_dim (U:X.Sub) : ∑ i,((P.proj i X).image U).dim=U.dim:=by
  rw [← P.dim_sup,P.sup_image]
lemma sum_leak (U V:X.Sub) :
    ∑ i,((P.proj i X).image U).leak ((P.proj i X).image V)=U.leak V:=by
  simp_rw [Sub.leak_eq, ← Hom.image_sup,Finset.sum_sub_distrib,P.sum_dim]
end OAI.NumberTheory.RFS.Panels
end
