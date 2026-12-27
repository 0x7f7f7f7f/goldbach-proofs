import Conjectures.Bsd.PortNeutralUnitary.A42

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Stack.Plus.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Stack
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical
open Ob Arr Cut
namespace Stack

def zero (C : Sheet) : C.Stack Empty :=
  (nil C).reindex (Equiv.equivOfIsEmpty _ _)

@[simp] theorem zero_total : (zero C).total = 0 := rfl
section
variable [Unique ι] (X : C.Ob)
@[simp] alias unique_totalPort := Conjectures.Bsd.SeedC03.Sheet.Stack.unique_total
@[simp] alias unique_partPort := Conjectures.Bsd.SeedC03.Sheet.Stack.unique_part
@[simp] alias unique_incPort := Conjectures.Bsd.SeedC03.Sheet.Stack.unique_inc
@[simp] alias unique_prPort := Conjectures.Bsd.SeedC03.Sheet.Stack.unique_pr

theorem unique_box (U : ι → C.Cut) : (unique ι X).box U = U default ⊓ X.full := by
  let := Fintype.ofFinite ι
  simp [box_eq, Finset.univ_unique, map_id]
@[simp] alias single_totalPort := Conjectures.Bsd.SeedC03.Sheet.Stack.single_total
@[simp] alias single_partPort := Conjectures.Bsd.SeedC03.Sheet.Stack.single_part
@[simp] alias single_incPort := Conjectures.Bsd.SeedC03.Sheet.Stack.single_inc
@[simp] alias single_prPort := Conjectures.Bsd.SeedC03.Sheet.Stack.single_pr

theorem single_box (U : Unit → C.Cut) : (single X).box U = U () ⊓ X.full :=
  unique_box ..
end
section
variable (X Y : C.Ob)

def pair (X Y : C.Ob) : C.Stack Bool :=
  ofElem (fun b => cond b Y X) ((Sheet.HasPlus.plus X Y))
    (fun b => cond b (X.inr Y) (X.inl Y)) (fun b => cond b (X.snd Y) (X.fst Y))
    (fun b => by cases b <;> exact ⟨rfl,rfl⟩)
    (fun b => by cases b <;> exact ⟨rfl,rfl⟩)
    (fun b c x => by cases b <;> cases c <;> simp)
    (fun x => by
      rw [Fintype.sum_bool, add_comm]
      exact C.pair_fst_snd X Y x)

@[simp] theorem pair_total : (pair X Y).total = (Sheet.HasPlus.plus X Y) := rfl

@[simp] theorem pair_part : (pair X Y).part = fun b => cond b Y X := rfl

@[simp] theorem pair_inc : (pair X Y).inc = fun b => cond b (X.inr Y) (X.inl Y) := rfl

@[simp] theorem pair_pr : (pair X Y).pr = fun b => cond b (X.snd Y) (X.fst Y) := rfl

theorem pair_pack (x : Bool → C.El) :
    (pair X Y).pack x = X.zip Y (x false) (x true) := by
  rw [pack_eq, Fintype.sum_bool, add_comm]; rfl

theorem pair_box (U : Bool → C.Cut) :
    (pair X Y).box U = X.box Y (U false) (U true) :=
  eq_of_forall_ge_iff fun W => by
    rw [box_le_iff, Ob.box, sup_le_iff, Bool.forall_bool]; rfl

theorem pair_lift {Z : C.Ob} {f : Bool → C.Arr}
    (hf : ∀ i, (Sheet.Arr.On (f i) Z ((pair X Y).part i))) :
    (pair X Y).lift Z f = (f false).pair (f true) := by
  refine (lift_on ..).ext ((hf false).pair (hf true)) fun x _ => ?_
  rw [lift_apply _ hf, pair_pack]
  exact ((hf false).pair_apply (hf true) x).symm

theorem pair_desc {Z : C.Ob} {f : Bool → C.Arr}
    (hf : ∀ i, (Sheet.Arr.On (f i) ((pair X Y).part i) Z)) :
    (pair X Y).desc Z f = (f false).copair (f true) := by
  refine (desc_on ..).ext ((hf false).copair (hf true)) fun x _ => ?_
  rw [desc_apply _ hf, Fintype.sum_bool, add_comm,
    copair_apply ((hf false).tgt.trans (hf true).tgt.symm), (hf false).src, (hf true).src]
  rfl

theorem pair_diag (X' Y' : C.Ob) {f : Bool → C.Arr}
    (hf : ∀ i, (Sheet.Arr.On (f i) ((pair X Y).part i) ((pair X' Y').part i))) :
    (pair X Y).diag (pair X' Y') f = (Sheet.HasPlus.plus (f false) (f true)) := by
  rw [diag_eq_lift, pair_lift, plus_eq_pair, (hf false).src, (hf true).src]
  · rfl
  exact fun i => (hf i).comp (pr_on ..)
end
variable [Finite ι] [Finite κ] (s : C.Stack ι) (t : C.Stack κ)
@[simp] alias plus_totalPort := Conjectures.Bsd.SeedC03.Sheet.Stack.plus_total
@[simp] alias plus_partPort := Conjectures.Bsd.SeedC03.Sheet.Stack.plus_part
@[simp] alias plus_incPort := Conjectures.Bsd.SeedC03.Sheet.Stack.plus_inc
@[simp] alias plus_prPort := Conjectures.Bsd.SeedC03.Sheet.Stack.plus_pr

theorem plus_pack (x : ι ⊕ κ → C.El) :
    (s.plus t).pack x =
      s.total.zip t.total (s.pack fun i => x (.inl i)) (t.pack fun j => x (.inr j)) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [pack_eq, Fintype.sum_sum_type, zip, pack_eq, pack_eq, map_sum, map_sum]
  rfl

theorem plus_box (U : ι ⊕ κ → C.Cut) :
    (s.plus t).box U =
      s.total.box t.total (s.box fun i => U (.inl i)) (t.box fun j => U (.inr j)) :=
  eq_of_forall_ge_iff fun W => by
    rw [box_le_iff, Ob.box, sup_le_iff, map_box_le_iff, map_box_le_iff, Sum.forall]; rfl

theorem plus_lift (X : C.Ob) (f : ι ⊕ κ → C.Arr) :
    (s.plus t).lift X f =
      (s.lift X fun i => f (.inl i)).pair (t.lift X fun j => f (.inr j)) :=
  Arr.ext rfl rfl fun x => by
    rw [pair_apply (by rfl), lift_apply', plus_pack, lift_apply', lift_apply']
    rfl

theorem plus_desc (Y : C.Ob) (f : ι ⊕ κ → C.Arr) :
    (s.plus t).desc Y f =
      (s.desc Y fun i => f (.inl i)).copair (t.desc Y fun j => f (.inr j)) :=
  Arr.ext rfl rfl fun x => by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    rw [copair_apply (by rfl), desc_apply', Fintype.sum_sum_type, desc_apply', desc_apply']
    rfl

theorem plus_diag (s' : C.Stack ι) (t' : C.Stack κ) (f : ι ⊕ κ → C.Arr) :
    (s.plus t).diag (s'.plus t') f =
      (Sheet.HasPlus.plus ((s.diag s' fun i => f (.inl i))) ((t.diag t' fun j => f (.inr j)))) :=
  Arr.ext rfl rfl fun x => by
    rw [plus_applyP, diag_apply, plus_pack, diag_apply, diag_apply]
    rfl
end Stack
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Stack.Wt.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Stack
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical
namespace Stack
variable [Finite ι] [Finite κ] (s t : C.Stack ι) {f : ι → C.Arr}

theorem mono_diag (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i)))
    (hm : ∀ i, (f i).Mono) : (s.diag t f).Mono :=
  (s.mono_diag_iff t hf).mpr hm

theorem epi_diag (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i)))
    (hm : ∀ i, (f i).Epi) : (s.diag t f).Epi :=
  (s.epi_diag_iff t hf).mpr hm

theorem iso_diag (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i)))
    (hm : ∀ i, (f i).Iso) : (s.diag t f).Iso :=
  (s.iso_diag_iff t hf).mpr hm

theorem stack_part_apply (X : ι → C.Ob) (i : ι) : (stack X).part i = X i := rfl

theorem reindex_part_apply (e : κ ≃ ι) (i : κ) :
    (s.reindex e).part i = s.part (e i) := rfl

theorem single_part_apply (X : C.Ob) (i : Unit) : (single X).part i = X := rfl

theorem pair_part_left (X Y : C.Ob) : (pair X Y).part false = X := rfl

theorem pair_part_right (X Y : C.Ob) : (pair X Y).part true = Y := rfl

theorem plus_part_left (v : C.Stack κ) (i : ι) :
    (s.plus v).part (.inl i) = s.part i := rfl

theorem plus_part_right (v : C.Stack κ) (j : κ) :
    (s.plus v).part (.inr j) = v.part j := rfl
end Stack
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Stack.Mat.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Stack
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical
open Ob Arr Cut
namespace Stack
variable {ρ : Type*}
  {M : κ → ι → C.Arr} {a : C.Arr}
section
variable [Finite ι] [Finite κ] [Finite ρ]
  (s : C.Stack ι) (t : C.Stack κ) (u : C.Stack ρ)
  {X : C.Ob}

theorem mat_eq_lift (M : κ → ι → C.Arr) :
    s.mat t M = t.lift s.total fun i => s.desc (t.part i) (M i) := rfl

theorem pr_mat (M : κ → ι → C.Arr) (i : κ) :
    (Sheet.Arr.comp (t.pr i) (s.mat t M)) = s.desc (t.part i) (M i) := by
  rw [mat_eq_lift, pr_lift]
  exact fun _ => by (expose_names; exact on_iff.mpr ⟨src_desc s (t.part x) (M x), tgt_desc s (t.part x) (M x)⟩)

theorem mat_inc (M : κ → ι → C.Arr) (j : ι) :
    (Sheet.Arr.comp (s.mat t M) (s.inc j)) = t.lift (s.part j) fun i => M i j := by
  refine t.pr_ext (X := s.part j) (by exact on_iff.mpr ⟨Eq.trans (src_comp (s.mat t M) (s.inc j)) (src_inc s j), Eq.trans (tgt_comp (s.mat t M) (s.inc j)) (tgt_mat s t M)⟩) (by exact on_iff.mpr ⟨src_lift t (s.part j) fun i => M i j, tgt_lift t (s.part j) fun i => M i j⟩) fun i => ?_
  rw [← comp_assoc, pr_mat, desc_inc', pr_lift']

theorem mat_eq_desc (M : κ → ι → C.Arr) :
    s.mat t M = s.desc t.total fun j => t.lift (s.part j) fun i => M i j := by
  refine s.inc_ext (mat_on ..) (by exact on_iff.mpr ⟨src_desc s t.total fun j => t.lift (s.part j) fun i => M i j, tgt_desc s t.total fun j => t.lift (s.part j) fun i => M i j⟩) fun j => ?_
  rw [mat_inc, desc_inc]
  exact fun _ => by (expose_names; exact on_iff.mpr ⟨src_lift t (s.part x) fun i => M i x, tgt_lift t (s.part x) fun i => M i x⟩)

theorem pr_mat_inc (hM : ∀ i j, (Sheet.Arr.On (M i j) (s.part j) (t.part i))) (i : κ) (j : ι) :
    (Sheet.Arr.comp (t.pr i) ((Sheet.Arr.comp (s.mat t M) (s.inc j)))) = M i j := by
  rw [← comp_assoc, pr_mat, desc_inc s (hM i)]

theorem eq_mat_iff (hM : ∀ i j, (Sheet.Arr.On (M i j) (s.part j) (t.part i)))
    (ha : (Sheet.Arr.On a s.total t.total)) :
    a = s.mat t M ↔ ∀ i j, (Sheet.Arr.comp (t.pr i) ((Sheet.Arr.comp a (s.inc j)))) = M i j := by
  constructor
  · rintro rfl; exact s.pr_mat_inc t hM
  intro h
  exact s.block_ext t ha (by exact on_iff.mpr ⟨src_mat s t M, tgt_mat s t M⟩) fun i j => by rw [pr_mat_inc s t hM, h]

theorem mat_entries (ha : (Sheet.Arr.On a s.total t.total)) :
    (s.mat t fun i j => (Sheet.Arr.comp (t.pr i) ((Sheet.Arr.comp a (s.inc j))))) = a := by
  symm
  rw [eq_mat_iff]
  · exact fun _ _ => rfl
  · exact fun _ _ => by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp (t.pr x) (a.comp (s.inc x_1))) (Eq.trans (src_comp a (s.inc x_1)) (src_inc s x_1)), Eq.trans (tgt_comp (t.pr x) (a.comp (s.inc x_1))) (tgt_pr t x)⟩)
  · exact ha

theorem mat_lift {f : ι → C.Arr}
    (M : κ → ι → C.Arr) (hf : ∀ j, (Sheet.Arr.On (f j) X (s.part j))) :
    (Sheet.Arr.comp (s.mat t M) (s.lift X f)) =
      t.lift X fun i => X.sumAll (t.part i) fun j => (Sheet.Arr.comp (M i j) (f j)) := by
  rw [mat_eq_lift, lift_comp _ (lift_on ..)]
  simp only [desc_lift s _ _ hf]

theorem desc_mat (X : C.Ob) (g : κ → C.Arr)
    (hM : ∀ i j, (Sheet.Arr.On (M i j) (s.part j) (t.part i))) :
    (Sheet.Arr.comp (t.desc X g) (s.mat t M)) =
      s.desc X fun j => (s.part j).sumAll X fun i => (Sheet.Arr.comp (g i) (M i j)) := by
  rw [mat_eq_desc, comp_desc _ (desc_on ..)]
  apply congrArg (s.desc X)
  funext j
  rw [desc_lift]
  exact fun i => hM i j

theorem mat_comp_mat (N : ρ → κ → C.Arr)
    (hM : ∀ i j, (Sheet.Arr.On (M i j) (s.part j) (t.part i))) :
    (Sheet.Arr.comp (t.mat u N) (s.mat t M)) =
      s.mat u fun i j => (s.part j).sumAll (u.part i) fun k => (Sheet.Arr.comp (N i k) (M k j)) := by
  rw [mat_eq_lift, lift_comp _ (mat_on ..)]
  simp only [desc_mat s t _ _ hM]
  rfl

theorem diag_mat (t' : C.Stack κ) {g : κ → C.Arr}
    (hg : ∀ i, (Sheet.Arr.On (g i) (t.part i) (t'.part i))) (M : κ → ι → C.Arr) :
    (Sheet.Arr.comp (t.diag t' g) (s.mat t M)) = s.mat t' fun i j => (Sheet.Arr.comp (g i) (M i j)) := by
  rw [mat_eq_desc, comp_desc _ (diag_on ..), mat_eq_desc]
  simp only [diag_lift t t' hg]

theorem mat_diag (s' : C.Stack ι) (M : κ → ι → C.Arr)
    {f : ι → C.Arr} (hf : ∀ j, (Sheet.Arr.On (f j) (s.part j) (s'.part j))) :
    (Sheet.Arr.comp (s'.mat t M) (s.diag s' f)) = s.mat t fun i j => (Sheet.Arr.comp (M i j) (f j)) := by
  rw [mat_eq_lift, lift_comp _ (diag_on ..), mat_eq_lift]
  simp only [desc_diag s s' _ _ hf]

theorem lift_desc {g : κ → C.Arr}
    (hg : ∀ i, (Sheet.Arr.On (g i) X (t.part i))) (f : ι → C.Arr) :
    (Sheet.Arr.comp (t.lift X g) (s.desc X f)) = s.mat t fun i j => (Sheet.Arr.comp (g i) (f j)) := by
  rw [mat_eq_lift, lift_comp _ (desc_on ..)]
  apply congrArg (t.lift _)
  funext i
  rw [comp_desc _ (hg i)]

theorem diag_eq_mat [DecidableEq ι] (s' : C.Stack ι) {f : ι → C.Arr}
    (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (s'.part i))) :
    s.diag s' f =
      s.mat s' fun i j => if i = j then f i else (s.part j).zero (s'.part i) := by
  rw [eq_mat_iff]
  · intro i j
    rw [← comp_assoc, pr_diag s s' hf, comp_assoc]
    split
    · subst j; rw [pr_inc, comp_id (hf i).src]
    · rw [pr_inc_ne _ ‹_›, comp_zero, (hf i).tgt]
  · intro i j
    split
    · subst j; exact hf i
    · exact on_iff.mpr ⟨src_zero (s.part j) (s'.part i), tgt_zero (s.part j) (s'.part i)⟩
  · exact on_iff.mpr ⟨src_diag s s' f, tgt_diag s s' f⟩

theorem id_eq_mat [DecidableEq ι] :
    s.total.id =
      s.mat s fun i j => if i = j then (s.part i).id else (s.part j).zero (s.part i) := by
  rw [← s.diag_id, diag_eq_mat]
  exact fun _ => by (expose_names; exact on_iff.mpr ⟨src_id (s.part x), tgt_id (s.part x)⟩)

theorem reindex_mat {α : Type*} [Finite α] (d : ρ ≃ ι) (e : α ≃ κ) (M : κ → ι → C.Arr) :
    (s.reindex d).mat (t.reindex e) (fun i j => M (e i) (d j)) = s.mat t M := by
  rw [mat_eq_lift, mat_eq_lift]
  simp only [reindex_part, reindex_total, reindex_desc]
  exact t.reindex_lift e _ (fun i => s.desc (t.part i) (M i))

theorem map_mat_box_le_iff (hM : ∀ i j, (Sheet.Arr.On (M i j) (s.part j) (t.part i)))
    (U : ι → C.Cut) (V : κ → C.Cut) :
    (s.mat t M).map (s.box U) ≤ t.box V ↔ ∀ i j, (M i j).map (U j) ≤ V i := by
  rw [map_box_le_box_iff _ _ rfl]
  simp only [pr_mat_inc s t hM]
end
section
variable [Fintype ι] [Finite κ] (s : C.Stack ι) (t : C.Stack κ)

theorem pr_mat_apply (hM : ∀ i j, (Sheet.Arr.On (M i j) (s.part j) (t.part i))) (i : κ) (x : C.El) :
    t.pr i (s.mat t M x) = ∑ j, M i j (s.pr j x) := by
  rw [← comp_apply, pr_mat, desc_apply s (hM i)]

theorem pr_mat_pack (hM : ∀ i j, (Sheet.Arr.On (M i j) (s.part j) (t.part i))) (i : κ) (x : ι → C.El) :
    t.pr i (s.mat t M (s.pack x)) = ∑ j, M i j (x j) := by
  rw [← comp_apply, pr_mat, desc_pack s (hM i)]
end
variable [Finite ι] (s : C.Stack ι) {f g : ι → C.Arr}
section
variable (X : C.Ob)

theorem lift_add (hp : ∀ i, (f i).Par (g i)) :
    s.lift X (fun i => f i + g i) = s.lift X f + s.lift X g := by
  unfold lift
  rw [← sumAll_add]
  · exact sumAll_congr _ _ fun i => by rw [comp_add _ (hp i)]
  · exact fun i => by exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (s.inc i) (f i)) ((fun i => (par_iff.mp (hp i)).left) i)) (Eq.symm (src_comp (s.inc i) (g i))), Eq.trans (Eq.trans (tgt_comp (s.inc i) (f i)) (tgt_inc s i)) (Eq.symm (Eq.trans (tgt_comp (s.inc i) (g i)) (tgt_inc s i)))⟩

theorem lift_neg (f : ι → C.Arr) :
    s.lift X (fun i => -f i) = -s.lift X f := by simp [lift, sumAll_neg]

theorem lift_sub (hp : ∀ i, (f i).Par (g i)) :
    s.lift X (fun i => f i - g i) = s.lift X f - s.lift X g := by
  change s.lift X (fun i => f i + -g i) = _
  rw [lift_add, lift_neg]
  · rfl
  · exact hp

theorem lift_zero :
    s.lift X (fun i => (X).zero (s.part i)) =
      X.zero s.total := by
  unfold lift
  exact sumAll_zero (fun i => by simp)
end
section
variable (X : C.Ob)

theorem desc_add (hp : ∀ i, (f i).Par (g i)) :
    s.desc X (fun i => f i + g i) = s.desc X f + s.desc X g := by
  unfold desc
  rw [← sumAll_add]
  · exact sumAll_congr _ _ fun i => by rw [add_comp (hp i) _]
  · exact fun i => by exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (f i) (s.pr i)) (src_pr s i)) (Eq.symm (Eq.trans (src_comp (g i) (s.pr i)) (src_pr s i))), Eq.trans (Eq.trans (tgt_comp (f i) (s.pr i)) ((fun i => (par_iff.mp (hp i)).right) i)) (Eq.symm (tgt_comp (g i) (s.pr i)))⟩

theorem desc_neg (f : ι → C.Arr) :
    s.desc X (fun i => -f i) = -s.desc X f := by simp [desc, sumAll_neg]

theorem desc_sub (hp : ∀ i, (f i).Par (g i)) :
    s.desc X (fun i => f i - g i) = s.desc X f - s.desc X g := by
  change s.desc X (fun i => f i + -g i) = _
  rw [desc_add, desc_neg]
  · rfl
  · exact hp

theorem desc_zero :
    s.desc X (fun i => (s.part i).zero (X)) =
      s.total.zero X := by
  unfold desc
  exact sumAll_zero (fun i => by simp)
end
section
variable (t : C.Stack ι)

theorem diag_add (hp : ∀ i, (f i).Par (g i)) :
    s.diag t (fun i => f i + g i) = s.diag t f + s.diag t g := by
  unfold diag
  rw [← sumAll_add]
  · exact sumAll_congr _ _ fun i => by rw [comp_add _ (hp i), add_comp (by exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (t.inc i) (f i)) ((fun i => (par_iff.mp (hp i)).left) i)) (Eq.symm (src_comp (t.inc i) (g i))), Eq.trans (Eq.trans (tgt_comp (t.inc i) (f i)) (tgt_inc t i)) (Eq.symm (Eq.trans (tgt_comp (t.inc i) (g i)) (tgt_inc t i)))⟩) _]
  · exact fun i => by exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp ((t.inc i).comp (f i)) (s.pr i)) (src_pr s i)) (Eq.symm (Eq.trans (src_comp ((t.inc i).comp (g i)) (s.pr i)) (src_pr s i))), Eq.trans (Eq.trans (tgt_comp ((t.inc i).comp (f i)) (s.pr i)) (Eq.trans (tgt_comp (t.inc i) (f i)) (tgt_inc t i))) (Eq.symm (Eq.trans (tgt_comp ((t.inc i).comp (g i)) (s.pr i)) (Eq.trans (tgt_comp (t.inc i) (g i)) (tgt_inc t i))))⟩

theorem diag_neg (f : ι → C.Arr) :
    s.diag t (fun i => -f i) = -s.diag t f := by simp [diag, sumAll_neg]

theorem diag_sub (hp : ∀ i, (f i).Par (g i)) :
    s.diag t (fun i => f i - g i) = s.diag t f - s.diag t g := by
  change s.diag t (fun i => f i + -g i) = _
  rw [diag_add, diag_neg]
  · rfl
  · exact hp

theorem diag_zero :
    s.diag t (fun i => (s.part i).zero (t.part i)) =
      s.total.zero t.total := by
  unfold diag
  exact sumAll_zero (fun i => by simp)
end
variable [Finite κ] (t : C.Stack κ) {N : κ → ι → C.Arr}

theorem mat_add (hp : ∀ i j, (M i j).Par (N i j)) :
    s.mat t (fun i j => M i j + N i j) = s.mat t M + s.mat t N := by
  simp only [mat_eq_lift, desc_add s _ (hp _)]
  rw [lift_add]
  exact fun _ => by (expose_names; exact par_iff.mpr ⟨Eq.trans (src_desc s (t.part x) (M x)) (Eq.symm (src_desc s (t.part x) (N x))), Eq.trans (tgt_desc s (t.part x) (M x)) (Eq.symm (tgt_desc s (t.part x) (N x)))⟩)

theorem mat_neg (M : κ → ι → C.Arr) :
    s.mat t (fun i j => -M i j) = -s.mat t M := by
  simp only [mat_eq_lift, desc_neg, lift_neg]

theorem mat_sub (hp : ∀ i j, (M i j).Par (N i j)) :
    s.mat t (fun i j => M i j - N i j) = s.mat t M - s.mat t N := by
  simp only [mat_eq_lift, desc_sub s _ (hp _)]
  rw [lift_sub]
  exact fun _ => by (expose_names; exact par_iff.mpr ⟨Eq.trans (src_desc s (t.part x) (M x)) (Eq.symm (src_desc s (t.part x) (N x))), Eq.trans (tgt_desc s (t.part x) (M x)) (Eq.symm (tgt_desc s (t.part x) (N x)))⟩)

theorem mat_zero :
    s.mat t (fun i j => (s.part j).zero (t.part i)) = s.total.zero t.total := by
  simp only [mat_eq_lift, desc_zero, lift_zero]
end Stack
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Stack.Matrix.Basic.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Stack
open Arr
variable {C : Sheet} {W : C.Ob} {ι κ η : Type*}
section
variable [Finite ι] [Finite κ] (s : C.Stack ι) (t : C.Stack κ)
variable (hs : ∀ i, s.part i = W) (ht : ∀ j, t.part j = W)
variable (M N : Matrix κ ι W.End) (r r' : ι → W.End)

include hs ht in
private theorem matOn (i j) : (Sheet.Arr.On ((M i j).arr) (s.part j) (t.part i)) := by
  rw [hs, ht]; exact (M i j).on

include hs in
private theorem rowOn (i) : (Sheet.Arr.On ((r i).arr) (s.part i) W) := by
  rw [hs]; exact (r i).on

include hs in
private theorem colOn (i) : (Sheet.Arr.On ((r i).arr) W (s.part i)) := by
  rw [hs]; exact (r i).on

include hs ht in
theorem pr_opMat_inc (i j) :
    (Sheet.Arr.comp (t.pr i) ((Sheet.Arr.comp (s.opMat t M) (s.inc j)))) = (M i j).arr :=
  s.pr_mat_inc t (matOn s t hs ht M) i j

include hs ht in
theorem eq_opMat_iff {a : C.Arr} (ha : (Sheet.Arr.On a s.total t.total)) :
    a = s.opMat t M ↔ ∀ i j, (Sheet.Arr.comp (t.pr i) ((Sheet.Arr.comp a (s.inc j)))) = (M i j).arr :=
  s.eq_mat_iff t (matOn s t hs ht M) ha

theorem opMat_toOpMat {a : C.Arr} (ha : (Sheet.Arr.On a s.total t.total)) :
    s.opMat t (s.toOpMat t hs ht a) = a :=
  s.mat_entries t ha

theorem toOpMat_opMat :
    s.toOpMat t hs ht (s.opMat t M) = M :=
  Matrix.ext fun i j => Ob.Hom.ext (s.pr_opMat_inc t hs ht M i j)

include hs ht in
theorem opMat_injective :
    Function.Injective (s.opMat (W := W) t) :=
  Function.LeftInverse.injective (s.toOpMat_opMat t hs ht)

include hs in
theorem opRow_inc (i) :
    (Sheet.Arr.comp (s.opRow r) (s.inc i)) = (r i).arr :=
  s.desc_inc (s.rowOn hs r) i

include hs in
theorem pr_opCol (i) :
    (Sheet.Arr.comp (s.pr i) (s.opCol r)) = (r i).arr :=
  s.pr_lift (s.colOn hs r) i

include ht in
theorem pr_opMat (i) :
    (Sheet.Arr.comp (t.pr i) (s.opMat t M)) = s.opRow (M i) := by
  unfold opMat
  rw [pr_mat, ht]
  rfl

include hs in
theorem opMat_inc (j) :
    (Sheet.Arr.comp (s.opMat t M) (s.inc j)) = t.opCol (fun i => M i j) := by
  unfold opMat
  rw [mat_inc, hs]
  rfl

theorem opMat_add : s.opMat t (M + N) = s.opMat t M + s.opMat t N :=
  s.mat_add t (fun i j => (M i j).par (N i j))

theorem opMat_neg : s.opMat t (-M) = -(s.opMat t M) :=
  s.mat_neg t (fun i j => (M i j).arr)

theorem opMat_sub : s.opMat t (M - N) = s.opMat t M - s.opMat t N :=
  s.mat_sub t (fun i j => (M i j).par (N i j))

@[simp] theorem opMat_zero :
    s.opMat t (0 : Matrix κ ι W.End) = s.total.zero t.total := by
  conv => lhs; arg -1; rw [← sub_self (0 : Matrix κ ι W.End)]
  rw [opMat_sub]
  exact add_neg_arr _

theorem opRow_add : s.opRow (r + r') = s.opRow r + s.opRow r' :=
  s.desc_add W (fun i => (r i).par (r' i))

theorem opRow_neg : s.opRow (-r) = -(s.opRow r) :=
  s.desc_neg W (fun i => (r i).arr)

theorem opRow_sub : s.opRow (r - r') = s.opRow r - s.opRow r' :=
  s.desc_sub W (fun i => (r i).par (r' i))

@[simp] theorem opRow_zero :
    s.opRow (0 : ι → W.End) = s.total.zero W := by
  conv => lhs; arg -1; rw [← sub_self (0 : ι → W.End)]
  rw [opRow_sub]
  exact add_neg_arr _

theorem opCol_add : s.opCol (r + r') = s.opCol r + s.opCol r' :=
  s.lift_add W (fun i => (r i).par (r' i))

theorem opCol_neg : s.opCol (-r) = -(s.opCol r) :=
  s.lift_neg W (fun i => (r i).arr)

theorem opCol_sub : s.opCol (r - r') = s.opCol r - s.opCol r' :=
  s.lift_sub W (fun i => (r i).par (r' i))

@[simp] theorem opCol_zero :
    s.opCol (0 : ι → W.End) = W.zero s.total := by
  conv => lhs; arg -1; rw [← sub_self (0 : ι → W.End)]
  rw [opCol_sub]
  exact add_neg_arr _

include hs ht in
theorem map_opMat_box_le_iff (U : ι → C.Cut) (V : κ → C.Cut) :
    (s.opMat t M).map (s.box U) ≤ t.box V ↔
      ∀ i j, (M i j).arr.map (U j) ≤ V i :=
  s.map_mat_box_le_iff t (matOn s t hs ht M) U V
variable [DecidableEq ι]

include hs in
theorem opMat_diagonal (v : C.Stack ι) (hv : ∀ i, v.part i = W) (d : ι → W.End) :
    s.opMat v (Matrix.diagonal d) = s.diag v (fun i => (d i).arr) := by
  rw [diag_eq_mat]
  · refine congrArg (s.mat v) (funext fun i => funext fun j => ?_)
    simp only [Matrix.diagonal_apply, hs, hv]
    split <;> rfl
  · intro i
    rw [hs, hv]; exact (d i).on

include hs in
theorem opMat_one :
    s.opMat s (1 : Matrix ι ι W.End) = s.total.id := by
  rw [← Matrix.diagonal_one, s.opMat_diagonal hs s hs, ← s.diag_id]
  refine congrArg (s.diag s) (funext fun i => ?_)
  rw [hs]; rfl
end
section
variable [Finite ι] [Fintype κ] [Finite η]
variable (s : C.Stack ι) (t : C.Stack κ) (v : C.Stack η)
variable (hs : ∀ i, s.part i = W) (ht : ∀ j, t.part j = W) (hv : ∀ k, v.part k = W)

include hs ht hv in
theorem opMat_mul (N : Matrix η κ W.End) (M : Matrix κ ι W.End) :
    s.opMat v (N * M) = (Sheet.Arr.comp (t.opMat v N) (s.opMat t M)) := by
  unfold opMat
  rw [s.mat_comp_mat t v _ (matOn s t hs ht M)]
  refine congrArg (s.mat v) (funext fun i => funext fun j => ?_)
  rw [Matrix.mul_apply, Ob.Hom.arr_sumAll, hs, hv]
  rfl

include hs ht in
theorem opRow_vecMul (r : κ → W.End) (M : Matrix κ ι W.End) :
    s.opRow (Matrix.vecMul r M) = (Sheet.Arr.comp (t.opRow r) (s.opMat t M)) := by
  unfold opRow opMat
  rw [s.desc_mat t _ _ (matOn s t hs ht M)]
  refine congrArg (s.desc W) (funext fun i => ?_)
  rw [Matrix.vecMul, dotProduct, Ob.Hom.arr_sumAll, hs]
  rfl

include hs ht in
theorem opCol_mulVec (M : Matrix ι κ W.End) (r : κ → W.End) :
    s.opCol (Matrix.mulVec M r) = (Sheet.Arr.comp (t.opMat s M) (t.opCol r)) := by
  unfold opCol opMat
  rw [t.mat_lift s _ (colOn t ht r)]
  refine congrArg (s.lift W) (funext fun i => ?_)
  rw [Matrix.mulVec, dotProduct, Ob.Hom.arr_sumAll, hs]
  rfl

include ht in
theorem opRow_opCol (p q : κ → W.End) :
    (Sheet.Arr.comp (t.opRow p) (t.opCol q)) = (dotProduct p q).arr := by
  unfold opRow opCol
  rw [t.desc_lift _ _ (colOn t ht q), dotProduct, Ob.Hom.arr_sumAll]
  rfl

include hv in
theorem opCol_opRow (p : η → W.End) (q : ι → W.End) :
    (Sheet.Arr.comp (v.opCol p) (s.opRow q)) = s.opMat v (Matrix.vecMulVec p q) :=
  s.lift_desc v (colOn v hv p) _

theorem pr_opMat_apply (s : C.Stack κ) (t : C.Stack ι)
    (hs : ∀ j, s.part j = W) (ht : ∀ i, t.part i = W)
    (M : Matrix ι κ W.End) (i : ι) (x : C.El) :
    t.pr i (s.opMat t M x) = ∑ j, (M i j).arr (s.pr j x) :=
  s.pr_mat_apply t (matOn s t hs ht M) i x

theorem pr_opMat_pack (s : C.Stack κ) (t : C.Stack ι)
    (hs : ∀ j, s.part j = W) (ht : ∀ i, t.part i = W)
    (M : Matrix ι κ W.End) (i : ι) (x : κ → C.El) :
    t.pr i (s.opMat t M (s.pack x)) = ∑ j, (M i j).arr (x j) :=
  s.pr_mat_pack t (matOn s t hs ht M) i x

include ht in
theorem opRow_apply (p : κ → W.End) (x : C.El) :
    t.opRow p x = ∑ j, (p j).arr (t.pr j x) :=
  t.desc_apply (rowOn t ht p) x

include ht in
theorem opRow_pack (p : κ → W.End) (x : κ → C.El) :
    t.opRow p (t.pack x) = ∑ j, (p j).arr (x j) :=
  t.desc_pack (rowOn t ht p) x
end
section
variable [Fintype ι] [Fintype κ]
variable (s : C.Stack ι) (t : C.Stack κ)
variable (hs : ∀ i, s.part i = W) (ht : ∀ j, t.part j = W)
variable (M : Matrix κ ι W.End)
include hs ht

theorem mono_opMat [DecidableEq ι] (N : Matrix ι κ W.End) (h : N * M = 1) :
    (s.opMat t M).Mono := by
  apply mono_of_left_inv (g := t.opMat s N)
  rw [← s.opMat_mul t s hs ht hs, h, s.opMat_one hs, src_opMat]

theorem epi_opMat [DecidableEq κ] (N : Matrix ι κ W.End) (h : M * N = 1) :
    (s.opMat t M).Epi := by
  apply epi_of_right_inv (g := t.opMat s N)
  rw [← t.opMat_mul s t ht hs ht, h, t.opMat_one ht, tgt_opMat]

theorem iso_opMat_iff [DecidableEq ι] [DecidableEq κ] :
    (s.opMat t M).Iso ↔ ∃ N : Matrix ι κ W.End, M * N = 1 ∧ N * M = 1 := by
  constructor
  · intro h
    refine ⟨t.toOpMat s ht hs (s.opMat t M).inv, ?_, ?_⟩
    · apply t.opMat_injective t ht ht
      rw [t.opMat_mul s t ht hs ht, t.opMat_one ht, opMat_toOpMat, h.comp_inv, tgt_opMat]
      exact ⟨by simp, by simp⟩
    · apply s.opMat_injective s hs hs
      rw [s.opMat_mul t s hs ht hs, s.opMat_one hs, opMat_toOpMat, h.inv_comp, src_opMat]
      exact ⟨by simp, by simp⟩
  · rintro ⟨N,h,h'⟩
    exact ⟨s.mono_opMat t hs ht M N h', s.epi_opMat t hs ht M N h⟩
end

theorem iso_opMat_iff_isUnit [Fintype ι] [DecidableEq ι] (s t : C.Stack ι)
    (hs : ∀ i, s.part i = W) (ht : ∀ j, t.part j = W) (M : Matrix ι ι W.End) :
    (s.opMat t M).Iso ↔ IsUnit M := by rw [s.iso_opMat_iff t hs ht, isUnit_iff_exists]
section
variable [Finite ι] [Finite κ] {V : C.Ob}
variable (s : C.Stack ι) (t : C.Stack κ) (s' : C.Stack ι) (t' : C.Stack κ)

theorem opMat_natural (M : Matrix κ ι W.End) (N : Matrix κ ι V.End)
    (f : ι → C.Arr) (g : κ → C.Arr)
    (hf : ∀ j, (Sheet.Arr.On (f j) (s.part j) (s'.part j))) (hg : ∀ i, (Sheet.Arr.On (g i) (t.part i) (t'.part i)))
    (h : ∀ i j, (Sheet.Arr.comp (g i) ((M i j).arr)) = (Sheet.Arr.comp ((N i j).arr) (f j))) :
    (Sheet.Arr.comp (t.diag t' g) (s.opMat t M)) = (Sheet.Arr.comp (s'.opMat t' N) (s.diag s' f)) := by
  unfold opMat
  rw [s.diag_mat t t' hg, s.mat_diag t' s' _ hf]
  simp_rw [h]

theorem opRow_natural (p : ι → W.End) (q : ι → V.End)
    (f : ι → C.Arr) (g : C.Arr)
    (hf : ∀ j, (Sheet.Arr.On (f j) (s.part j) (s'.part j))) (hg : (Sheet.Arr.On g W V))
    (h : ∀ j, (Sheet.Arr.comp g ((p j).arr)) = (Sheet.Arr.comp ((q j).arr) (f j))) :
    (Sheet.Arr.comp g (s.opRow p)) = (Sheet.Arr.comp (s'.opRow q) (s.diag s' f)) := by
  unfold opRow
  rw [s.comp_desc hg, s.desc_diag s' _ _ hf]
  simp_rw [h]

theorem opCol_natural (p : ι → W.End) (q : ι → V.End)
    (f : C.Arr) (g : ι → C.Arr)
    (hf : (Sheet.Arr.On f W V)) (hg : ∀ i, (Sheet.Arr.On (g i) (s.part i) (s'.part i)))
    (h : ∀ i, (Sheet.Arr.comp (g i) ((p i).arr)) = (Sheet.Arr.comp ((q i).arr) f)) :
    (Sheet.Arr.comp (s.diag s' g) (s.opCol p)) = (Sheet.Arr.comp (s'.opCol q) f) := by
  unfold opCol
  rw [s.diag_lift s' hg, s'.lift_comp hf]
  simp_rw [h]

theorem reindex_opMat {ρ : Type*} [Finite η] [Finite ρ]
    (d : η ≃ ι) (e : ρ ≃ κ) (M : Matrix κ ι W.End) :
    (s.reindex d).opMat (t.reindex e) (M.submatrix e d) = s.opMat t M :=
  s.reindex_mat t d e (fun i j => (M i j).arr)
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
variable {C : Sheet} (W : C.Ob) {ι κ η : Type*}
section
variable [Finite ι] [Finite κ]
variable (M : Matrix κ ι W.End) (p : ι → W.End)

theorem eq_opMat_iff {a : C.Arr} (ha : (Sheet.Arr.On a (W.cols ι) (W.cols κ))) :
    a = W.opMat M ↔ ∀ i j,
      (Sheet.Arr.comp ((W.colsStack κ).pr i) ((Sheet.Arr.comp a ((W.colsStack ι).inc j)))) = (M i j).arr :=
  (W.colsStack ι).eq_opMat_iff _ (fun _ => rfl) (fun _ => rfl) M ha

theorem opMat_toOpMat {a : C.Arr} (ha : (Sheet.Arr.On a (W.cols ι) (W.cols κ))) :
    W.opMat (W.toOpMat κ ι a) = a :=
  (W.colsStack ι).opMat_toOpMat _ _ _ ha

theorem toOpMat_opMat : W.toOpMat κ ι (W.opMat M) = M :=
  (W.colsStack ι).toOpMat_opMat _ _ _ M

theorem opMat_injective :
    Function.Injective (W.opMat (ι := ι) (κ := κ)) :=
  (W.colsStack ι).opMat_injective _ (fun _ => rfl) (fun _ => rfl)

theorem pr_opMat_inc (i j) :
    (Sheet.Arr.comp ((W.colsStack κ).pr i) ((Sheet.Arr.comp (W.opMat M) ((W.colsStack ι).inc j)))) = (M i j).arr :=
  (W.colsStack ι).pr_opMat_inc _ (fun _ => rfl) (fun _ => rfl) M i j

theorem pr_opMat (i) :
    (Sheet.Arr.comp ((W.colsStack κ).pr i) (W.opMat M)) = W.opRow (M i) :=
  (W.colsStack ι).pr_opMat _ (fun _ => rfl) M i

theorem opMat_inc (j) :
    (Sheet.Arr.comp (W.opMat M) ((W.colsStack ι).inc j)) = W.opCol (fun i => M i j) :=
  (W.colsStack ι).opMat_inc _ (fun _ => rfl) M j

theorem opRow_inc (i) : (Sheet.Arr.comp (W.opRow p) ((W.colsStack ι).inc i)) = (p i).arr :=
  (W.colsStack ι).opRow_inc (fun _ => rfl) p i

theorem pr_opCol (i) : (Sheet.Arr.comp ((W.colsStack ι).pr i) (W.opCol p)) = (p i).arr :=
  (W.colsStack ι).pr_opCol (fun _ => rfl) p i

theorem opMat_natural {V : C.Ob} (N : Matrix κ ι V.End) (f : W.Hom V)
    (h : ∀ i j, (Sheet.Arr.comp f.arr ((M i j).arr)) = (Sheet.Arr.comp ((N i j).arr) f.arr)) :
    (Sheet.Arr.comp ((f.cols κ).arr) (W.opMat M)) = (Sheet.Arr.comp (V.opMat N) ((f.cols ι).arr)) :=
  (W.colsStack ι).opMat_natural (W.colsStack κ)
    (V.colsStack ι) (V.colsStack κ) M N (fun _ => f.arr) (fun _ => f.arr)
    (fun _ => f.on) (fun _ => f.on) h

theorem commute_opMat (f : W.End) (h : ∀ i j, Commute f (M i j)) :
    (Sheet.Arr.comp ((f.cols κ).arr) (W.opMat M)) = (Sheet.Arr.comp (W.opMat M) ((f.cols ι).arr)) :=
  W.opMat_natural M M f (fun i j => congrArg Hom.arr (h i j).eq)
variable [DecidableEq ι]

theorem opMat_diagonal :
    W.opMat (Matrix.diagonal p) = (W.colsStack ι).diag (W.colsStack ι) (fun i => (p i).arr) :=
  (W.colsStack ι).opMat_diagonal (fun _ => rfl) _ (fun _ => rfl) p

theorem opMat_diagonal_const (x : W.End) :
    W.opMat (Matrix.diagonal (fun _ : ι => x)) = (x.cols ι).arr :=
  W.opMat_diagonal _

theorem opMat_one :
    W.opMat (1 : Matrix ι ι W.End) = (W.cols ι).id :=
  (W.colsStack ι).opMat_one (fun _ => rfl)
end
section
variable [Finite ι] [Fintype κ] [Finite η]

theorem opMat_mul (N : Matrix η κ W.End) (M : Matrix κ ι W.End) :
    W.opMat (N * M) = (Sheet.Arr.comp (W.opMat N) (W.opMat M)) :=
  (W.colsStack ι).opMat_mul _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) N M

theorem opRow_vecMul (p : κ → W.End) (M : Matrix κ ι W.End) :
    W.opRow (Matrix.vecMul p M) = (Sheet.Arr.comp (W.opRow p) (W.opMat M)) :=
  (W.colsStack ι).opRow_vecMul _ (fun _ => rfl) (fun _ => rfl) p M

theorem opCol_mulVec (M : Matrix ι κ W.End) (p : κ → W.End) :
    W.opCol (Matrix.mulVec M p) = (Sheet.Arr.comp (W.opMat M) (W.opCol p)) :=
  (W.colsStack ι).opCol_mulVec _ (fun _ => rfl) (fun _ => rfl) M p

theorem pr_opMat_apply (M : Matrix ι κ W.End) (i : ι) (x : C.El) :
    (W.colsStack ι).pr i (W.opMat M x) = ∑ j, (M i j).arr ((W.colsStack κ).pr j x) :=
  (W.colsStack κ).pr_opMat_apply _ (fun _ => rfl) (fun _ => rfl) M i x

theorem opRow_apply (p : κ → W.End) (x : C.El) :
    W.opRow p x = ∑ j, (p j).arr ((W.colsStack κ).pr j x) :=
  (W.colsStack κ).opRow_apply (fun _ => rfl) p x
end
section
variable [Fintype ι] [Fintype κ]
variable (M : Matrix κ ι W.End)

theorem mono_opMat [DecidableEq ι] (N : Matrix ι κ W.End) (h : N * M = 1) :
    (W.opMat M).Mono :=
  (W.colsStack ι).mono_opMat _ (fun _ => rfl) (fun _ => rfl) M N h

theorem epi_opMat [DecidableEq κ] (N : Matrix ι κ W.End) (h : M * N = 1) :
    (W.opMat M).Epi :=
  (W.colsStack ι).epi_opMat _ (fun _ => rfl) (fun _ => rfl) M N h

theorem iso_opMat_iff_isUnit [DecidableEq ι] (M : Matrix ι ι W.End) :
    (W.opMat M).Iso ↔ IsUnit M :=
  (W.colsStack ι).iso_opMat_iff_isUnit _ (fun _ => rfl) (fun _ => rfl) M
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
end
end

-- Cat.Stack.ColsWt.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}
open scoped Classical
namespace Arr
variable (f : C.Arr) (ι : Type*) [Finite ι]

theorem cols_on : (Sheet.Arr.On (f.cols ι) (f.src.cols ι) (f.tgt.cols ι)) := ⟨rfl,rfl⟩

@[simp] theorem src_cols : (f.cols ι).src = f.src.cols ι := rfl

@[simp] theorem tgt_cols : (f.cols ι).tgt = f.tgt.cols ι := rfl
end Arr
namespace Ob
variable (X Y : C.Ob) (ι κ : Type*) [Finite ι] [Finite κ]

theorem colsStack_part_apply (i : ι) : (X.colsStack ι).part i = X := rfl
section
variable (f : C.Arr)

theorem colsMap_on : (Sheet.Arr.On (X.colsMap Y ι f) (X.cols ι) (Y.cols ι)) := ⟨rfl,rfl⟩

@[simp] theorem src_colsMap : (X.colsMap Y ι f).src = X.cols ι := rfl

@[simp] theorem tgt_colsMap : (X.colsMap Y ι f).tgt = Y.cols ι := rfl
end
section
variable {ι κ} {K : Type*} [Field K] [C.Linear K] (M : Matrix ι κ K) (f : ι → K)

theorem mtrx_on : (Sheet.Arr.On (X.mtrx M) (X.cols κ) (X.cols ι)) := ⟨rfl,rfl⟩

@[simp] theorem src_mtrx : (X.mtrx M).src = X.cols κ := rfl

@[simp] theorem tgt_mtrx : (X.mtrx M).tgt = X.cols ι := rfl

theorem col_on : (Sheet.Arr.On (X.col f) X (X.cols ι)) := ⟨rfl,rfl⟩

@[simp] theorem src_col : (X.col f).src = X := rfl

@[simp] theorem tgt_col : (X.col f).tgt = X.cols ι := rfl

theorem row_on : (Sheet.Arr.On (X.row f) (X.cols ι) X) := ⟨rfl,rfl⟩

@[simp] theorem src_row : (X.row f).src = X.cols ι := rfl

@[simp] theorem tgt_row : (X.row f).tgt = X := rfl
end
variable [C.Tensor]

theorem tensorJoin_on : (Sheet.Arr.On (X.tensorJoin Y ι κ) (X.cols ι * Y.cols κ) ((X * Y).cols (ι × κ))) := ⟨rfl,rfl⟩

@[simp] theorem src_tensorJoin : (X.tensorJoin Y ι κ).src = X.cols ι * Y.cols κ := rfl

@[simp] theorem tgt_tensorJoin : (X.tensorJoin Y ι κ).tgt = (X * Y).cols (ι × κ) := rfl

theorem tensorJoinRight_on : (Sheet.Arr.On (X.tensorJoinRight Y ι) (X.cols ι * Y) ((X * Y).cols ι)) := ⟨rfl,rfl⟩

@[simp] theorem src_tensorJoinRight : (X.tensorJoinRight Y ι).src = X.cols ι * Y := rfl

@[simp] theorem tgt_tensorJoinRight : (X.tensorJoinRight Y ι).tgt = (X * Y).cols ι := rfl

theorem tensorJoinLeft_on : (Sheet.Arr.On (X.tensorJoinLeft Y κ) (X * Y.cols κ) ((X * Y).cols κ)) := ⟨rfl,rfl⟩

@[simp] theorem src_tensorJoinLeft : (X.tensorJoinLeft Y κ).src = X * Y.cols κ := rfl

@[simp] theorem tgt_tensorJoinLeft : (X.tensorJoinLeft Y κ).tgt = (X * Y).cols κ := rfl

theorem rowsTensor_le_full [C.Rectangle] (U V : C.Cut) :
    X.rowsTensor Y ι κ U V ≤ ((X * Y).cols (ι × κ)).full :=
  (X.tensorJoin Y ι κ).map_le_full _
end Ob
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Stack.ColsBasic.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}
open scoped Classical
variable {X Y : C.Ob} {f g : C.Arr}
namespace Ob
section
variable (X Y) (ι : Type*) [Finite ι]

@[simp] theorem colsMap_id : X.colsMap X ι X.id = (X.cols ι).id :=
  (X.colsStack ι).diag_id

@[simp] theorem colsMap_zero : X.colsMap Y ι (X.zero Y) = (X.cols ι).zero (Y.cols ι) :=
  (X.colsStack ι).diag_zero (Y.colsStack ι)

theorem colsMap_add (p : f.Par g) :
    X.colsMap Y ι (f + g) = X.colsMap Y ι f + X.colsMap Y ι g :=
  (X.colsStack ι).diag_add (Y.colsStack ι) (f := fun _ => f) (g := fun _ => g) (fun _ => p)

theorem colsMap_sub (p : f.Par g) :
    X.colsMap Y ι (f - g) = X.colsMap Y ι f - X.colsMap Y ι g :=
  (X.colsStack ι).diag_sub (Y.colsStack ι) (f := fun _ => f) (g := fun _ => g) (fun _ => p)

theorem colsMap_neg (f : C.Arr) :
    X.colsMap Y ι (-f) = -X.colsMap Y ι f :=
  (X.colsStack ι).diag_neg (Y.colsStack ι) (fun _ => f)
end
variable (ι : Type*) [Finite ι]

theorem colsMap_eq (h : (Sheet.Arr.On f X Y)) : X.colsMap Y ι f = f.cols ι := by
  rw [← h.src, ← h.tgt]; rfl

theorem colsMap_comp (h : (Sheet.Arr.On f X Y)) (Z : C.Ob) (g : C.Arr) :
    X.colsMap Z ι ((Sheet.Arr.comp g f)) = (Sheet.Arr.comp (Y.colsMap Z ι g) (X.colsMap Y ι f)) :=
  ((X.colsStack ι).diag_comp_diag (Y.colsStack ι) (Z.colsStack ι)
    (f := fun _ => f) (fun _ => h) (fun _ => g)).symm

theorem colsMap_inc (h : (Sheet.Arr.On f X Y)) (i : ι) :
    (Sheet.Arr.comp (X.colsMap Y ι f) ((X.colsStack ι).inc i)) = (Sheet.Arr.comp ((Y.colsStack ι).inc i) f) :=
  (X.colsStack ι).diag_inc (Y.colsStack ι) (f := fun _ => f) (fun _ => h) i

theorem pr_colsMap (h : (Sheet.Arr.On f X Y)) (i : ι) :
    (Sheet.Arr.comp ((Y.colsStack ι).pr i) (X.colsMap Y ι f)) = (Sheet.Arr.comp f ((X.colsStack ι).pr i)) :=
  (X.colsStack ι).pr_diag (Y.colsStack ι) (f := fun _ => f) (fun _ => h) i
end Ob
namespace Arr
variable (ι : Type*) [Finite ι]

theorem On.cols (h : (Sheet.Arr.On f X Y)) : (Sheet.Arr.On (f.cols ι) (X.cols ι) (Y.cols ι)) := by
  simp [h.src,h.tgt]

theorem cols_eq (h : (Sheet.Arr.On f X Y)) : f.cols ι = X.colsMap Y ι f :=
  (Ob.colsMap_eq ι h).symm

@[simp] theorem cols_id (X : C.Ob) : X.id.cols ι = (X.cols ι).id :=
  X.colsMap_id ι

@[simp] theorem cols_zero (X Y : C.Ob) :
    (X.zero Y).cols ι = (X.cols ι).zero (Y.cols ι) :=
  X.colsMap_zero Y ι

theorem cols_comp (h : f.tgt = g.src) :
    ((Sheet.Arr.comp g f)).cols ι = (Sheet.Arr.comp (g.cols ι) (f.cols ι)) := by
  simpa only [cols,src_comp,tgt_comp,← h] using
    (Ob.colsMap_comp ι (show (Sheet.Arr.On f f.src f.tgt) from ⟨rfl,rfl⟩) g.tgt g)

theorem cols_add (p : f.Par g) :
    (f + g).cols ι = f.cols ι + g.cols ι := by
  simp only [cols,src_add,tgt_add,p.src,p.tgt]
  exact Ob.colsMap_add _ _ _ p

theorem cols_sub (p : f.Par g) :
    (f - g).cols ι = f.cols ι - g.cols ι := by
  simp only [cols,src_sub,tgt_sub,p.src,p.tgt]
  exact Ob.colsMap_sub _ _ _ p

theorem cols_neg (f : C.Arr) : (-f).cols ι = -f.cols ι :=
  Ob.colsMap_neg _ _ _ _

theorem cols_inc (h : (Sheet.Arr.On f X Y)) (i : ι) :
    (Sheet.Arr.comp (f.cols ι) ((X.colsStack ι).inc i)) = (Sheet.Arr.comp ((Y.colsStack ι).inc i) f) := by
  rw [cols_eq ι h, Ob.colsMap_inc ι h]

theorem pr_cols (h : (Sheet.Arr.On f X Y)) (i : ι) :
    (Sheet.Arr.comp ((Y.colsStack ι).pr i) (f.cols ι)) = (Sheet.Arr.comp f ((X.colsStack ι).pr i)) := by
  rw [cols_eq ι h, Ob.pr_colsMap ι h]

theorem map_cols_box (h : (Sheet.Arr.On f X Y)) (U : ι → C.Cut) :
    (f.cols ι).map ((X.colsStack ι).box U) = (Y.colsStack ι).box (fun i => f.map (U i)) := by
  rw [cols_eq ι h]
  exact Stack.map_diag_box _ _ (f := fun _ => f) (fun _ => h) U

theorem comap_cols_box (h : (Sheet.Arr.On f X Y)) (U : ι → C.Cut) :
    (f.cols ι).comap ((Y.colsStack ι).box U) = (X.colsStack ι).box (fun i => f.comap (U i)) := by
  rw [cols_eq ι h]
  exact Stack.comap_diag_box _ _ (f := fun _ => f) (fun _ => h) U

theorem im_cols (f : C.Arr) :
    (f.cols ι).im = (f.tgt.colsStack ι).box (fun _ => f.im) :=
  (f.src.colsStack ι).im_diag (f.tgt.colsStack ι) (f := fun _ => f) (fun _ => ⟨rfl,rfl⟩)

theorem ker_cols (f : C.Arr) :
    (f.cols ι).ker = (f.src.colsStack ι).box (fun _ => f.ker) :=
  (f.src.colsStack ι).ker_diag (f.tgt.colsStack ι) (f := fun _ => f) (fun _ => ⟨rfl,rfl⟩)

theorem Mono.cols (h : f.Mono) : (f.cols ι).Mono :=
  (f.src.colsStack ι).mono_diag (f.tgt.colsStack ι) (f := fun _ => f)
    (fun _ => ⟨rfl,rfl⟩) (fun _ => h)

theorem Epi.cols (h : f.Epi) : (f.cols ι).Epi :=
  (f.src.colsStack ι).epi_diag (f.tgt.colsStack ι) (f := fun _ => f)
    (fun _ => ⟨rfl,rfl⟩) (fun _ => h)

theorem Iso.cols (h : f.Iso) : (f.cols ι).Iso :=
  (f.src.colsStack ι).iso_diag (f.tgt.colsStack ι) (f := fun _ => f)
    (fun _ => ⟨rfl,rfl⟩) (fun _ => h)
end Arr
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Direct.Basic.lean
section
section
open Finset Finset.SupIndep
variable {ι L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
variable {s : Finset ι} {U A B : ι → L}

lemma PortAuxPortNeutralUnitary.Disjoint.sup_inf_sup {x y a b c d : L} (h : Disjoint x y)
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ x) (hd : d ≤ y) :
    (a ⊔ b) ⊓ (c ⊔ d) = a ⊓ c ⊔ b ⊓ d := by
  have cyl {a b : L} (ha : a ≤ x) (hb : b ≤ y) :
      (a ⊔ y) ⊓ (b ⊔ x) = a ⊔ b := by
    rw [sup_inf_assoc_of_le y (ha.trans le_sup_right), inf_comm y,
      sup_inf_assoc_of_le x hb, h.eq_bot, sup_bot_eq]
  have meet {x y a c : L} (h : Disjoint x y) (ha : a ≤ x) (hc : c ≤ x) :
      (a ⊔ y) ⊓ (c ⊔ y) = a ⊓ c ⊔ y := by
    have hit : (a ⊔ y) ⊓ x = a := by
      rw [sup_inf_assoc_of_le _ ha, h.symm.eq_bot, sup_bot_eq]
    rw [← inf_sup_assoc_of_le c le_sup_right]
    congr 1
    rw [← inf_eq_right.mpr hc, ← inf_assoc, hit, inf_eq_right.mpr hc]
  rw [← cyl ha hb, ← cyl hc hd, inf_inf_inf_comm,
    meet h ha hc, meet h.symm hb hd, cyl (inf_le_left.trans ha) (inf_le_left.trans hb)]

namespace PortAuxPortNeutralUnitary.Finset.SupIndep
lemma sup_inf_sup (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    s.sup A ⊓ s.sup B = s.sup (fun i => A i ⊓ B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha' i hi := ha i (mem_insert_of_mem hi)
    have hb' i hi := hb i (mem_insert_of_mem hi)
    have hd := h (subset_insert ..) (mem_insert_self ..) hi
    rw [sup_insert, sup_insert, sup_insert, ← ih (h.subset (subset_insert ..)) ha' hb']
    exact hd.sup_inf_sup (ha i (mem_insert_self ..)) (sup_mono_fun ha')
      (hb i (mem_insert_self ..)) (sup_mono_fun hb')

lemma sup_inf_component (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) {i : ι} (hi : i ∈ s) :
    s.sup A ⊓ U i = A i := by
  classical
  rw [← insert_erase hi, sup_insert, sup_inf_assoc_of_le _ (ha i hi)]
  have hd := (h (erase_subset i s) hi (notMem_erase _ _)).symm.mono_left
    (sup_mono_fun (fun j hj => ha j (mem_of_mem_erase hj)))
  rw [hd.eq_bot, sup_bot_eq]

lemma sup_inf_sub_sum (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) {t : Finset ι} (ht : t ⊆ s) :
    s.sup A ⊓ t.sup U = t.sup A := by
  classical
  have ha' i hi := ha i (ht hi)
  have hd := (h.disjoint_sup_sup sdiff_subset ht sdiff_disjoint).mono_left
    (sup_mono_fun (fun j hj => ha j (sdiff_subset hj)))
  rw [← union_sdiff_of_subset ht, sup_union, sup_inf_assoc_of_le _ (sup_mono_fun ha'),
    hd.eq_bot, sup_bot_eq]

lemma sup_le_sup_iff (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    s.sup A ≤ s.sup B ↔ ∀ i ∈ s, A i ≤ B i := by
  refine ⟨fun hh i hi => ?_, fun hh => sup_mono_fun hh⟩
  rw [← h.sup_inf_component ha hi, ← h.sup_inf_component hb hi]
  exact inf_le_inf_right _ hh

lemma sup_eq_sup_iff (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    s.sup A = s.sup B ↔ ∀ i ∈ s, A i = B i := by
  refine ⟨fun hh i hi => ?_, fun hh => sup_congr rfl hh⟩
  rw [← h.sup_inf_component ha hi, ← h.sup_inf_component hb hi, hh]
end PortAuxPortNeutralUnitary.Finset.SupIndep
open Finset
namespace PortAuxPortNeutralUnitary.Finset
open Finset
variable {ι L M : Type*} [Lattice L] [OrderBot L] [Lattice M] [OrderBot M]

lemma map_sup_below {s : Finset ι} (U : ι → L) {x : L} (f : L → M)
    (hf0 : f ⊥ = ⊥)
    (hf : ∀ a b, a ≤ x → b ≤ x → f (a ⊔ b) = f a ⊔ f b)
    (hx : s.sup U ≤ x) :
    f (s.sup U) = s.sup (fun i => f (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf0
  | @insert i s _ ih =>
    rw [sup_insert] at hx
    obtain ⟨hi,hs⟩ := Base.sup_le_iff.mp hx
    rw [sup_insert, hf _ _ hi hs, ih hs, sup_insert]

lemma SupIndep.map_below {s : Finset ι} {U : ι → L} (h : s.SupIndep U)
    {x : L} (f : L → M) (hx : s.sup U ≤ x)
    (hf0 : f ⊥ = ⊥)
    (hsup : ∀ a b, a ≤ x → b ≤ x → f (a ⊔ b) = f a ⊔ f b)
    (hinf : ∀ a b, a ≤ x → b ≤ x → f (a ⊓ b) = f a ⊓ f b) :
    s.SupIndep (fun i => f (U i)) := by
  intro t ht i hi hn
  have ht' := (sup_mono ht).trans hx
  rw [← map_sup_below U f hf0 hsup ht', disjoint_iff,
    ← hinf _ _ ((le_sup hi).trans hx) ht', (h ht hi hn).eq_bot, hf0]
end PortAuxPortNeutralUnitary.Finset
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C D : Sheet} {ι : Type*} [Fintype ι]

structure Direct (X : C.Ob) (U : ι → C.Cut) : Prop where
  indep : Finset.univ.SupIndep U
  sup_eq : Finset.univ.sup U = X.full
namespace Direct
variable {X : C.Ob} {U : ι → C.Cut}

lemma le (h : Direct X U) (i : ι) : U i ≤ X.full :=
  (Finset.le_sup (Finset.mem_univ i)).trans_eq h.sup_eq

lemma reindex {κ : Type*} [Fintype κ] (h : Direct X U) (e : κ ≃ ι) :
    Direct X (fun i => U (e i)) := by
  constructor
  · apply (Finset.supIndep_map (f := U) (g := e.toEmbedding)).mp
    rw [Finset.map_univ_equiv]
    exact h.indep
  · change Finset.univ.sup (U ∘ ⇑e.toEmbedding) = _
    rw [← Finset.sup_map, Finset.map_univ_equiv, h.sup_eq]

lemma transport (h : Direct X U) {Y : D.Ob} (f : C.Cut → D.Cut)
    (hf0 : f ⊥ = ⊥) (hf : f X.full = Y.full)
    (hsup : ∀ a b, a ≤ X.full → b ≤ X.full → f (a ⊔ b) = f a ⊔ f b)
    (hinf : ∀ a b, a ≤ X.full → b ≤ X.full → f (a ⊓ b) = f a ⊓ f b) :
    Direct Y (fun i => f (U i)) :=
  ⟨h.indep.map_below f h.sup_eq.le hf0 hsup hinf, by
    rw [← Finset.map_sup_below U f hf0 hsup h.sup_eq.le, h.sup_eq, hf]⟩
variable {A B : ι → C.Cut}

theorem indep_sub (h : Direct X U) (ha : ∀ i, A i ≤ U i) :
    Finset.univ.SupIndep A :=
  h.indep.mono fun i _ => ha i

theorem sup_inf_sup (h : Direct X U) (ha : ∀ i, A i ≤ U i) (hb : ∀ i, B i ≤ U i) :
    Finset.univ.sup A ⊓ Finset.univ.sup B = Finset.univ.sup (fun i => A i ⊓ B i) :=
  h.indep.sup_inf_sup (fun i _ => ha i) (fun i _ => hb i)

theorem sup_inf (h : Direct X U) (ha : ∀ i, A i ≤ U i) (i : ι) :
    Finset.univ.sup A ⊓ U i = A i :=
  h.indep.sup_inf_component (fun j _ => ha j) (Finset.mem_univ i)

theorem sup_le_iff (h : Direct X U) (ha : ∀ i, A i ≤ U i) (hb : ∀ i, B i ≤ U i) :
    Finset.univ.sup A ≤ Finset.univ.sup B ↔ ∀ i, A i ≤ B i := by
  simp only [h.indep.sup_le_sup_iff (fun i _ => ha i) (fun i _ => hb i),
    Finset.mem_univ, forall_const]
end Direct
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.Stack.Transport.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Stack
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical
open Ob Arr Cut
namespace Stack
variable [Finite ι] (s t : C.Stack ι)
section
variable (Y : C.Ob) (e : C.Arr) (he : (Sheet.Arr.On e s.total Y)) (hi : e.Iso)

def push (s : C.Stack ι) (Y : C.Ob) (e : C.Arr)
    (he : (Sheet.Arr.On e s.total Y)) (hi : e.Iso) : C.Stack ι :=
  let := Fintype.ofFinite ι
  ofElem s.part Y (fun i => (Sheet.Arr.comp e (s.inc i))) (fun i => (Sheet.Arr.comp (s.pr i) e.inv))
    (fun _ => by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp e (s.inc x)) (src_inc s x), Eq.trans (tgt_comp e (s.inc x)) (on_iff.mp he).right⟩))
    (fun _ => by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp (s.pr x) e.inv) (Eq.trans (src_inv e) (on_iff.mp he).right), Eq.trans (tgt_comp (s.pr x) e.inv) (tgt_pr s x)⟩))
    (fun i j x => by simp [hi.inv_comp_apply, he.src, pr_inc_apply])
    (fun x => by
      simp only [comp_apply]
      rw [← map_sum, sum_inc_pr_apply, apply_id he.src, hi.comp_inv_apply, he.tgt])

@[simp] theorem push_total : (s.push Y e he hi).total = Y := rfl

@[simp] theorem push_part : (s.push Y e he hi).part = s.part := rfl

theorem push_part_apply (i : ι) : (s.push Y e he hi).part i = s.part i := rfl

@[simp] theorem push_inc (i : ι) : (s.push Y e he hi).inc i = (Sheet.Arr.comp e (s.inc i)) := rfl

@[simp] theorem push_pr (i : ι) : (s.push Y e he hi).pr i = (Sheet.Arr.comp (s.pr i) e.inv) := rfl

theorem compare_push : s.compare (s.push Y e he hi) = e :=
  s.inc_ext (by exact on_iff.mpr ⟨src_compare s (push s Y e he hi), Eq.trans (tgt_compare s (push s Y e he hi)) (push_total s Y e he hi)⟩) he fun i => s.compare_inc (s.push Y e he hi) rfl i

theorem push_compare : (s.push Y e he hi).compare s = e.inv :=
  s.pr_ext (X := Y) (by exact on_iff.mpr ⟨Eq.trans (src_compare (push s Y e he hi) s) (push_total s Y e he hi), tgt_compare (push s Y e he hi) s⟩) (by exact on_iff.mpr ⟨Eq.trans (src_inv e) (on_iff.mp he).right, Eq.trans (tgt_inv e) (on_iff.mp he).left⟩) fun i => (s.push Y e he hi).pr_compare s rfl i

theorem push_pack (x : ι → C.El) : (s.push Y e he hi).pack x = e (s.pack x) := by
  simpa only [compare_push] using (s.compare_pack (s.push Y e he hi) rfl x).symm

theorem push_box (U : ι → C.Cut) : (s.push Y e he hi).box U = e.map (s.box U) := by
  simpa only [compare_push] using (s.map_compare_box (s.push Y e he hi) rfl U).symm

theorem push_lift (X : C.Ob) (f : ι → C.Arr) :
    (s.push Y e he hi).lift X f = (Sheet.Arr.comp e (s.lift X f)) := by
  rw [lift, lift, comp_sumAll _ he]
  rfl

theorem push_desc (X : C.Ob) (f : ι → C.Arr) :
    (s.push Y e he hi).desc X f = (Sheet.Arr.comp (s.desc X f) e.inv) := by
  rw [desc, desc, sumAll_comp _ (show (Sheet.Arr.On e.inv Y s.total) by exact on_iff.mpr ⟨Eq.trans (src_inv e) (on_iff.mp he).right, Eq.trans (tgt_inv e) (on_iff.mp he).left⟩)]
  rfl

theorem push_diag (t : C.Stack ι) (f : ι → C.Arr) :
    (s.push Y e he hi).diag t f = (Sheet.Arr.comp (s.diag t f) e.inv) := by
  rw [diag_eq_desc, push_desc]; rfl

theorem diag_push (t : C.Stack ι) (f : ι → C.Arr) :
    t.diag (s.push Y e he hi) f = (Sheet.Arr.comp e (t.diag s f)) := by
  rw [diag_eq_lift, push_lift]; rfl
end
section
variable (p : ι → C.Ob) (e : ι → C.Arr)
  (he : ∀ i, (Sheet.Arr.On (e i) (p i) (s.part i))) (hi : ∀ i, (e i).Iso)

def repart (s : C.Stack ι) (p : ι → C.Ob) (e : ι → C.Arr)
    (he : ∀ i, (Sheet.Arr.On (e i) (p i) (s.part i))) (hi : ∀ i, (e i).Iso) : C.Stack ι :=
  let := Fintype.ofFinite ι
  ofElem p s.total (fun i => (Sheet.Arr.comp (s.inc i) (e i))) (fun i => (Sheet.Arr.comp ((e i).inv) (s.pr i)))
    (fun _ => by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp (s.inc x) (e x)) ((fun i => (on_iff.mp (he i)).left) x), Eq.trans (tgt_comp (s.inc x) (e x)) (tgt_inc s x)⟩))
    (fun _ => by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp (e x).inv (s.pr x)) (src_pr s x), Eq.trans (tgt_comp (e x).inv (s.pr x)) (Eq.trans (tgt_inv (e x)) ((fun i => (on_iff.mp (he i)).left) x))⟩))
    (fun i j x => by
      rw [comp_apply, comp_apply, pr_inc_apply]
      split
      · subst j
        rw [id_apply_apply (he i).tgt, (hi i).inv_comp_apply, (he i).src]
      · rw [map_zero])
    (fun x => by
      rw [← s.sum_inc_pr_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [comp_apply, comp_apply, (hi i).comp_inv_apply, (he i).tgt,
          apply_id (s.src_inc i)])

@[simp] theorem repart_total : (s.repart p e he hi).total = s.total := rfl

@[simp] theorem repart_part : (s.repart p e he hi).part = p := rfl

theorem repart_part_apply (i : ι) : (s.repart p e he hi).part i = p i := rfl

@[simp] theorem repart_inc (i : ι) : (s.repart p e he hi).inc i = (Sheet.Arr.comp (s.inc i) (e i)) := rfl

@[simp] theorem repart_pr (i : ι) :
    (s.repart p e he hi).pr i = (Sheet.Arr.comp ((e i).inv) (s.pr i)) := rfl

theorem repart_pack (x : ι → C.El) :
    (s.repart p e he hi).pack x = s.pack fun i => e i (x i) := rfl

theorem repart_box (U : ι → C.Cut) :
    (s.repart p e he hi).box U = s.box fun i => (e i).map (U i) :=
  eq_of_forall_ge_iff fun W => by simp only [box_le_iff, repart_inc, map_comp]

theorem repart_lift (X : C.Ob) (f : ι → C.Arr) :
    (s.repart p e he hi).lift X f = s.lift X fun i => (Sheet.Arr.comp (e i) (f i)) := rfl

theorem repart_desc (X : C.Ob) (f : ι → C.Arr) :
    (s.repart p e he hi).desc X f = s.desc X fun i => (Sheet.Arr.comp (f i) ((e i).inv)) := rfl

theorem repart_diag (t : C.Stack ι) (f : ι → C.Arr) :
    (s.repart p e he hi).diag t f = s.diag t fun i => (Sheet.Arr.comp (f i) ((e i).inv)) := rfl

theorem diag_repart (t : C.Stack ι) (f : ι → C.Arr) :
    t.diag (s.repart p e he hi) f = t.diag s fun i => (Sheet.Arr.comp (e i) (f i)) := rfl
end
section
variable (p : ι → C.Ob) (Y : C.Ob) (f : ι → C.Arr)

def ofInc (hi : ((stack p).desc Y f).Iso) : C.Stack ι :=
  (stack p).push Y ((stack p).desc Y f) (by exact on_iff.mpr ⟨src_desc (stack p) Y f, tgt_desc (stack p) Y f⟩) hi

def ofPr (hi : ((stack p).lift Y f).Iso) : C.Stack ι :=
  (stack p).push Y ((stack p).lift Y f).inv (by exact on_iff.mpr ⟨Eq.trans (src_inv ((stack p).lift Y f)) (tgt_lift (stack p) Y f), Eq.trans (tgt_inv ((stack p).lift Y f)) (src_lift (stack p) Y f)⟩) hi.inv
section
variable (hi : ((stack p).desc Y f).Iso)

@[simp] theorem ofInc_total : (ofInc p Y f hi).total = Y := rfl

@[simp] theorem ofInc_part : (ofInc p Y f hi).part = p := rfl

theorem ofInc_part_apply (i : ι) : (ofInc p Y f hi).part i = p i := rfl

theorem ofInc_inc (hf : ∀ i, (Sheet.Arr.On (f i) (p i) Y)) :
    (ofInc p Y f hi).inc = f :=
  funext fun i => (stack p).desc_inc hf i
end
section
variable (hi : ((stack p).lift Y f).Iso)

@[simp] theorem ofPr_total : (ofPr p Y f hi).total = Y := rfl

@[simp] theorem ofPr_part : (ofPr p Y f hi).part = p := rfl

theorem ofPr_part_apply (i : ι) : (ofPr p Y f hi).part i = p i := rfl

theorem ofPr_pr (hf : ∀ i, (Sheet.Arr.On (f i) Y (p i))) :
    (ofPr p Y f hi).pr = f := by
  funext i
  rw [ofPr, push_pr, hi.inv_inv]
  exact (stack p).pr_lift hf i
end
end
end Stack
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Direct.Stack.lean
section
section
noncomputable section
section
open Sheet
open Conjectures.Bsd.SeedC03.Sheet
open Finset
open Ob Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
variable {C : Sheet} {X Y : C.Ob} {f : C.Arr} {ι : Type*}
lemma PortAuxPortNeutralUnitary.Finset.SupIndep.map_mono {s : Finset ι} {U : ι → C.Cut}
    (h : s.SupIndep U) (hf : f.Mono) :
    s.SupIndep (fun i => f.map (U i)) :=
  h.map_below f.map le_rfl f.map_bot
    (fun _ _ _ _ => f.map_sup ..) (fun _ _ _ _ => hf.map_inf ..)

lemma PortAuxPortNeutralUnitary.Finset.SupIndep.zero_of_sum {s : Finset ι} {U : ι → C.Cut} (h : s.SupIndep U)
    {x : ι → C.El} (hx : ∀ i ∈ s, x i ∈ U i)
    (hz : ∑ i ∈ s, x i = 0) (i : ι) (hi : i ∈ s) : x i = 0 := by
  classical
  have e : -(∑ j ∈ s.erase i, x j) = x i := by
    apply neg_eq_of_add_eq_zero_left
    rwa [← Finset.sum_insert (Finset.notMem_erase _ _), Finset.insert_erase hi]
  apply Cut.mem_bot.mp
  rw [← (h (Finset.erase_subset i s) hi (Finset.notMem_erase _ _)).eq_bot,
    Cut.mem_inf]
  refine ⟨hx i hi, ?_⟩
  rw [← e]
  exact Cut.neg_mem _ (Cut.sum_mem _ fun j hj =>
    (Finset.le_sup (f:=U) hj) (hx j (Finset.mem_of_mem_erase hj)))
end
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Finset Conjectures.Bsd.SeedC03.Sheet.Stack
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Finset
open Ob Arr
variable {C : Sheet} {X Y : C.Ob} {f : C.Arr} {ι : Type*}

lemma Direct.map [Fintype ι] {U : ι → C.Cut} (h : Direct X U)
    (hf : (Sheet.Arr.On f X Y)) (hi : f.Iso) :
    Direct Y (fun i => f.map (U i)) :=
  h.transport f.map f.map_bot
    ((map_full hf.src).trans (hi.epi.trans (congrArg Ob.full hf.tgt)))
    (fun _ _ _ _ => f.map_sup ..) (fun _ _ _ _ => hi.mono.map_inf ..)

namespace Stack
variable [Fintype ι] (s : C.Stack ι)

lemma direct : Direct s.total (fun i => (s.inc i).im) where
  indep := by
    intro t _ i _ hi
    rw [disjoint_iff]
    apply bot_unique
    intro x hx
    obtain ⟨hx,hx'⟩ := Cut.mem_inf.mp hx
    have hk : (t.sup fun j => (s.inc j).im) ≤ (s.pr i).ker := by
      apply Finset.sup_le
      intro j hj y hy
      obtain ⟨z,_,rfl⟩ := mem_im.mp hy
      rw [mem_ker, s.src_pr]
      exact ⟨s.inc_mem j _, s.pr_inc_apply_ne (fun h : i = j => hi (h ▸ hj)) _⟩
    have hx0 := (mem_ker.mp (hk hx')).2
    obtain ⟨y,hy,rfl⟩ := mem_im.mp hx
    rw [s.src_inc] at hy
    rw [s.pr_inc_same, Ob.id_apply hy] at hx0
    rw [Cut.mem_bot, hx0, map_zero]
  sup_eq := by
    simpa using (s.im_desc s.inc_on).symm

lemma mono_desc_iff {g : ι → C.Arr} (hg : ∀ i, (Sheet.Arr.On (g i) (s.part i) X)) :
    (s.desc X g).Mono ↔
      (∀ i, (g i).Mono) ∧ univ.SupIndep (fun i => (g i).im) := by
  constructor
  · intro hm
    constructor
    · intro i
      rw [← s.desc_inc hg]
      exact hm.comp (s.mono_inc i) (by simp)
    · have e := s.direct.indep.map_mono hm
      simp_rw [← im_comp, s.desc_inc hg] at e
      exact e
  · rintro ⟨hm,h⟩
    apply mono_iff.mpr
    intro x hx he
    rw [s.desc_apply hg] at he
    have hz := h.zero_of_sum (hz := he) (fun i _ => apply_mem_im ..)
    apply s.el_ext hx (Cut.zero_mem _)
    intro i
    rw [map_zero]
    refine mono_iff.mp (hm i) ?_ (hz i (Finset.mem_univ _))
    rw [(hg i).src]
    exact s.pr_mem i x

lemma epi_desc_iff {g : ι → C.Arr} (hg : ∀ i, (Sheet.Arr.On (g i) (s.part i) X)) :
    (s.desc X g).Epi ↔ (univ.sup fun i => (g i).im) = X.full := by
  rw [Epi, s.im_desc hg]
  rfl

lemma iso_desc_iff {g : ι → C.Arr} (hg : ∀ i, (Sheet.Arr.On (g i) (s.part i) X)) :
    (s.desc X g).Iso ↔ (∀ i, (g i).Mono) ∧ Direct X (fun i => (g i).im) := by
  rw [Iso, s.mono_desc_iff hg, s.epi_desc_iff hg]
  constructor
  · rintro ⟨⟨hm,hi⟩,hs⟩
    exact ⟨hm,hi,hs⟩
  · rintro ⟨hm,hi,hs⟩
    exact ⟨⟨hm,hi⟩,hs⟩
end Stack
namespace Direct
variable [Fintype ι] [C.Reg] {U : ι → C.Cut}

def stack (h : Direct X U) : C.Stack ι :=
  Stack.ofInc (fun i => X.sub (U i)) X (fun i => X.incl (U i))
    (by
      apply (Stack.iso_desc_iff _ (by intro; (expose_names; exact on_iff.mpr ⟨Eq.trans (src_incl X (U i)) (Eq.symm (Stack.stack_part_apply (fun i => X.sub (U i)) i)), tgt_incl X (U i)⟩))).mpr
      refine ⟨fun i => by exact mono_incl X (U i), ?_⟩
      simpa only [Ob.im_incl (h.le _)] using h)

@[simp] lemma stack_total (h : Direct X U) : h.stack.total = X := rfl

@[simp] lemma stack_part (h : Direct X U) (i : ι) :
    h.stack.part i = X.sub (U i) := rfl

lemma stack_inc (h : Direct X U) (i : ι) :
    h.stack.inc i = X.incl (U i) := by
  unfold stack
  rw [Stack.ofInc_inc]
  intro; (expose_names; exact on_iff.mpr ⟨src_incl X (U i_1), tgt_incl X (U i_1)⟩)

@[simp] lemma stack_inc_im (h : Direct X U) (i : ι) :
    (h.stack.inc i).im = U i := by
  rw [stack_inc, Ob.im_incl (h.le i)]
end Direct
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Direct.Length.lean
section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Finset
section
open Finset
namespace PortAuxPortNeutralUnitary.Finset
open Finset
variable {ι L : Type*} [Lattice L] [OrderBot L]
variable {s : Finset ι} {U : ι → L}

lemma SupIndep.val_below (h : s.SupIndep U) {x : L}
    (v : L → ℝ) (hx : s.sup U ≤ x) (h0 : v ⊥ = 0)
    (hval : ∀ a b, a ≤ x → b ≤ x → v (a ⊓ b) + v (a ⊔ b) = v a + v b) :
    v (s.sup U) = ∑ i ∈ s, v (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert i s hi ih =>
    rw [sup_insert, Base.sup_le_iff] at hx
    rw [sup_insert, sum_insert hi, ← ih (h.subset (subset_insert ..)) hx.2,
      ← hval _ _ hx.1 hx.2, (h (subset_insert ..) (mem_insert_self ..) hi).eq_bot,
      h0, zero_add]

lemma val_sup_le_below {x : L}
    (v : L → ℝ) (hx : s.sup U ≤ x) (h0 : v ⊥ = 0)
    (hval : ∀ a b, a ≤ x → b ≤ x → v (a ⊓ b) + v (a ⊔ b) = v a + v b)
    (hnn : ∀ a, a ≤ x → 0 ≤ v a) :
    v (s.sup U) ≤ ∑ i ∈ s, v (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert i s hi ih =>
    rw [sup_insert, Base.sup_le_iff] at hx
    rw [sup_insert, sum_insert hi]
    refine (le_add_of_nonneg_left (hnn (_ ⊓ s.sup U) (inf_le_left.trans hx.1))).trans ?_
    rw [hval _ _ hx.1 hx.2]
    gcongr
    exact ih hx.2

lemma supIndep_of_val_le_below {x : L}
    (v : L → ℝ) (hx : s.sup U ≤ x) (h0 : v ⊥ = 0)
    (hval : ∀ a b, a ≤ x → b ≤ x → v (a ⊓ b) + v (a ⊔ b) = v a + v b)
    (hpos : ∀ a, a ≤ x → a ≠ ⊥ → 0 < v a)
    (h : ∑ i ∈ s, v (U i) ≤ v (s.sup U)) :
    s.SupIndep U := by
  classical
  apply supIndep_iff_disjoint_erase.mpr
  intro i hi
  rw [← insert_erase hi, sup_insert, Base.sup_le_iff] at hx
  rw [← insert_erase hi, sum_insert (notMem_erase _ _), sup_insert] at h
  rw [disjoint_iff]
  by_contra hn
  have hnn a (ha : a ≤ x) : 0 ≤ v a := by
    by_cases ha0 : a = ⊥
    · rw [ha0, h0]
    · exact (hpos _ ha ha0).le
  have k := hpos _ (inf_le_left.trans hx.1) hn
  have z := val_sup_le_below v hx.2 h0 hval hnn
  have bad := add_lt_add_left k (v (U i ⊔ (s.erase i).sup U))
  rw [zero_add, hval _ _ hx.1 hx.2] at bad
  exact (h.trans_lt bad).not_ge (add_le_add_right z _)
end PortAuxPortNeutralUnitary.Finset
open Finset
namespace PortAuxPortNeutralUnitary.Finset
open Finset
variable {ι L : Type*} [ValLat L] [OrderBot L] {s : Finset ι} {U : ι → L}

lemma SupIndep.len_sup_of_bot (h : s.SupIndep U) (h0 : len (⊥ : L) = 0) :
    len (s.sup U) = ∑ i ∈ s, len (U i) :=
  h.val_below len le_rfl h0 (fun _ _ _ _ => len_val ..)

lemma len_sup_le_of_bot (h0 : len (⊥ : L) = 0) (s : Finset ι) (U : ι → L) :
    len (s.sup U) ≤ ∑ i ∈ s, len (U i) :=
  val_sup_le_below len le_rfl h0 (fun _ _ _ _ => len_val ..)
    (fun _ _ => h0.ge.trans (len_mono bot_le))

lemma supIndep_of_len_le_of_bot [Strict L] (h0 : len (⊥ : L) = 0)
    (h : ∑ i ∈ s, len (U i) ≤ len (s.sup U)) : s.SupIndep U :=
  supIndep_of_val_le_below len le_rfl h0 (fun _ _ _ _ => len_val ..)
    (fun _ _ ha => h0.ge.trans_lt (strictMono_len (bot_lt_iff_ne_bot.mpr ha))) h
end PortAuxPortNeutralUnitary.Finset
open Sheet
open Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι : Type*} {s : Finset ι} {U A B : ι → C.Cut}

lemma PortAuxPortNeutralUnitary.Finset.SupIndep.charge_sup (h : s.SupIndep U) (q : C.Charge) :
    q (s.sup U) = ∑ i ∈ s, q (U i) :=
  h.val_below q le_rfl q.zero (fun _ _ _ _ => q.val ..)
variable [C.Length]

lemma PortAuxPortNeutralUnitary.Finset.SupIndep.len_sup (h : s.SupIndep U) :
    len (s.sup U) = ∑ i ∈ s, len (U i) :=
  h.charge_sup (Length.charge C)

lemma PortAuxPortNeutralUnitary.Finset.SupIndep.gap_sup (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    gap (s.sup A) (s.sup B) = ∑ i ∈ s, gap (A i) (B i) := by
  have hab : s.SupIndep (fun i => A i ⊓ B i) :=
    h.mono (fun i hi => inf_le_left.trans (ha i hi))
  unfold gap
  rw [h.sup_inf_sup ha hb, (h.mono ha).len_sup, hab.len_sup, Finset.sum_sub_distrib]

lemma PortAuxPortNeutralUnitary.Finset.SupIndep.d1_sup (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    d1 (s.sup A) (s.sup B) = ∑ i ∈ s, d1 (A i) (B i) := by
  unfold d1
  rw [h.gap_sup ha hb, h.gap_sup hb ha, Finset.sum_add_distrib]

lemma PortAuxPortNeutralUnitary.Finset.len_sup_le (s : Finset ι) (U : ι → C.Cut) :
    len (s.sup U) ≤ ∑ i ∈ s, len (U i) :=
  Finset.len_sup_le_of_bot (Length.charge C).zero s U

lemma PortAuxPortNeutralUnitary.Finset.supIndep_of_len_le [C.Ranked]
    (h : ∑ i ∈ s, len (U i) ≤ len (s.sup U)) : s.SupIndep U :=
  Finset.supIndep_of_len_le_of_bot (Length.charge C).zero h

lemma PortAuxPortNeutralUnitary.Finset.supIndep_iff_len_sup [C.Ranked] :
    s.SupIndep U ↔ len (s.sup U) = ∑ i ∈ s, len (U i) :=
  ⟨fun h => h.len_sup, fun h => Finset.supIndep_of_len_le h.ge⟩
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
namespace Direct
variable [Fintype ι] {X : C.Ob}

lemma rk_eq (h : Direct X U) : X.rk = ∑ i, len (U i) := by
  rw [← h.indep.len_sup, h.sup_eq]
  rfl

lemma len_sup (h : Direct X U) (ha : ∀ i, A i ≤ U i) :
    len (univ.sup A) = ∑ i, len (A i) :=
  (h.indep_sub ha).len_sup

lemma gap_sup (h : Direct X U)
    (ha : ∀ i, A i ≤ U i) (hb : ∀ i, B i ≤ U i) :
    gap (univ.sup A) (univ.sup B) = ∑ i, gap (A i) (B i) :=
  h.indep.gap_sup (fun i _ => ha i) (fun i _ => hb i)

lemma d1_sup (h : Direct X U)
    (ha : ∀ i, A i ≤ U i) (hb : ∀ i, B i ≤ U i) :
    d1 (univ.sup A) (univ.sup B) = ∑ i, d1 (A i) (B i) :=
  h.indep.d1_sup (fun i _ => ha i) (fun i _ => hb i)
variable [C.Ranked]

lemma of_sup (hs : univ.sup U = X.full) (hl : ∑ i, len (U i) ≤ X.rk) :
    Direct X U :=
  ⟨Finset.supIndep_of_len_le (by rw [hs]; exact hl), hs⟩

lemma of_indep (hi : univ.SupIndep U) (ht : ∀ i, U i ≤ X.full)
    (hl : X.rk ≤ ∑ i, len (U i)) : Direct X U := by
  refine ⟨hi, ?_⟩
  rw [← hi.len_sup] at hl
  by_contra ne
  exact (strictMono_len ((Finset.sup_le (fun i _ => ht i)).lt_of_ne ne)).not_ge hl
end Direct
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.Stack.Length.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Stack
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical
namespace Stack
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [Fintype ι] (s t : C.Stack ι) (q : C.Charge) {U V : ι → C.Cut}

theorem charge_box (h : ∀ i, U i ≤ (s.part i).full) : q (s.box U) = ∑ i, q (U i) := by
  have ind := s.direct.indep_sub (fun i => (s.inc i).map_le_im (U i))
  rw [box_eq, ind.charge_sup]
  exact Finset.sum_congr rfl fun i _ => q.map_mono_arr (s.mono_inc i) (by simpa using h i)

theorem charge_gap_box (h : ∀ i, U i ≤ (s.part i).full) (V : ι → C.Cut) :
    q.gap (s.box U) (s.box V) = ∑ i, q.gap (U i) (V i) := by
  unfold Charge.gap
  rw [s.charge_box q h, ← box_inf,
    s.charge_box q (U := fun i => U i ⊓ V i) (fun i => inf_le_left.trans (h i)),
    Finset.sum_sub_distrib]

theorem charge_total : q.obj s.total = ∑ i, q.obj (s.part i) := by
  unfold Charge.obj
  rw [← box_full, s.charge_box q (fun _ => le_rfl)]

theorem charge_diag {f : ι → C.Arr} (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) :
    q.arr (s.diag t f) = ∑ i, q.arr (f i) := by
  unfold Charge.arr
  rw [s.im_diag t hf, t.charge_box q]
  exact fun i => (hf i).tgt ▸ (f i).im_le_full
variable [C.Length]

theorem len_box (h : ∀ i, U i ≤ (s.part i).full) :
    len (s.box U) = ∑ i, len (U i) :=
  s.charge_box (Length.charge C) h

theorem gap_box (h : ∀ i, U i ≤ (s.part i).full) (V : ι → C.Cut) :
    gap (s.box U) (s.box V) = ∑ i, gap (U i) (V i) :=
  s.charge_gap_box (Length.charge C) h V

theorem rk_total : s.total.rk = ∑ i, (s.part i).rk :=
  s.charge_total (Length.charge C)

theorem len_diag {f : ι → C.Arr} (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) :
    len (s.diag t f) = ∑ i, len (f i) :=
  s.charge_diag t (Length.charge C) hf

theorem d1_box (hu : ∀ i, U i ≤ (s.part i).full) (hv : ∀ i, V i ≤ (s.part i).full) :
    d1 (s.box U) (s.box V) = ∑ i, d1 (U i) (V i) := by
  unfold d1
  rw [s.gap_box hu, s.gap_box hv, Finset.sum_add_distrib]

theorem dist_box (hu : ∀ i, U i ≤ (s.part i).full) (hv : ∀ i, V i ≤ (s.part i).full) :
    dist (s.box U) (s.box V) = ∑ i, dist (U i) (V i) :=
  s.d1_box hu hv

theorem len_box_le (U : ι → C.Cut) : len (s.box U) ≤ ∑ i, len (U i) := by
  rw [← box_inf_full, len_box]
  · exact Finset.sum_le_sum fun i _ => len_mono inf_le_left
  · exact fun _ => inf_le_right

theorem gap_box_le (U V : ι → C.Cut) :
    gap (s.box U) (s.box V) ≤ ∑ i, gap (U i) (V i) := by
  rw [← box_inf_full, gap_box]
  · exact Finset.sum_le_sum fun i _ => gap_mono_left inf_le_left _
  · exact fun _ => inf_le_right

theorem dist_box_le (U V : ι → C.Cut) :
    dist (s.box U) (s.box V) ≤ ∑ i, dist (U i) (V i) := by
  simp only [Cut.dist_eq, d1, Finset.sum_add_distrib]
  exact add_le_add (s.gap_box_le U V) (s.gap_box_le V U)

theorem len_le_sum_len_pr {W : C.Cut} (h : W ≤ s.total.full) :
    len W ≤ ∑ i, len ((s.pr i).map W) :=
  (len_mono ((s.le_box_iff (U := fun i => (s.pr i).map W) h).mpr
    (fun _ => le_rfl))).trans (s.len_box_le _)

theorem gap_box_right_le {W : C.Cut} (h : W ≤ s.total.full) (U : ι → C.Cut) :
    gap W (s.box U) ≤ ∑ i, gap ((s.pr i).map W) (U i) :=
  (gap_mono_left ((s.le_box_iff (U := fun i => (s.pr i).map W) h).mpr
    (fun _ => le_rfl)) _).trans (s.gap_box_le _ _)

theorem gap_box_left_le (U : ι → C.Cut) (W : C.Cut) :
    gap (s.box U) W ≤ ∑ i, gap (U i) ((s.inc i).comap W) := by
  have h : s.box (fun i => (s.inc i).comap W) ≤ W := by
    rw [box_le_iff_comap]
    · exact fun _ => le_rfl
    · exact fun i => (s.src_inc i) ▸ (s.inc i).comap_le_full W
  exact (gap_anti_right _ h).trans (s.gap_box_le _ _)
end Stack

theorem Stack.rk_part_le [Finite ι] [C.Length] (s : C.Stack ι) (i : ι) : (s.part i).rk ≤ s.total.rk := by
  simpa only [s.src_inc, s.tgt_inc] using (s.mono_inc i).rk_le
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Stack.ColsLength.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}
open scoped Classical
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Ob.charge_cols (X : C.Ob) (ι : Type*) [Finite ι] (q : C.Charge) :
    q.obj (X.cols ι) = Nat.card ι * q.obj X := by
  let := Fintype.ofFinite ι
  simpa only [Ob.colsStack_total,Ob.colsStack_part,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Nat.card_eq_fintype_card] using (X.colsStack ι).charge_total q

theorem Arr.charge_cols (f : C.Arr) (ι : Type*) [Finite ι] (q : C.Charge) :
    q.arr (f.cols ι) = Nat.card ι * q.arr f := by
  let := Fintype.ofFinite ι
  unfold cols Ob.colsMap
  rw [Stack.charge_diag, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Nat.card_eq_fintype_card]
  exact fun _ => ⟨rfl,rfl⟩
variable [C.Length]

theorem Ob.rk_cols (X : C.Ob) (ι : Type*) [Finite ι] :
    (X.cols ι).rk = Nat.card ι * X.rk :=
  X.charge_cols ι (Length.charge C)

theorem Arr.len_cols (f : C.Arr) (ι : Type*) [Finite ι] :
    len (f.cols ι) = Nat.card ι * len f :=
  f.charge_cols ι (Length.charge C)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C08.Approx.Codes.lean
section
noncomputable section
open Finset Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
namespace Codes
open Finset
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}

private abbrev Mat (I : Type) := Matrix I I ℚ

private def cell (i : I) : Mat I := Matrix.single i i 1

private lemma cells_meas : CompleteOrthogonalIdempotents (cell (I := I)) :=
  ⟨⟨fun i => show cell i * cell i = cell i by
      rw [cell, Matrix.single_mul_single_same, one_mul],
      fun _ _ h => Matrix.single_mul_single_of_ne _ _ _ _ h _⟩,
    Matrix.sum_single_one⟩

private def block (s : Finset I) := ∑ i ∈ s, cell i

private lemma block_mul (s : Finset I) (M : Mat I) (i j) :
    (block s * M) i j = if i ∈ s then M i j else 0 := by
  rw [block, sum_mul, Matrix.sum_apply]
  have h (k) : (cell k * M) i j = if k = i then M i j else 0 := by
    by_cases e : k = i <;> simp [cell,Matrix.mul_apply,Matrix.single,e]
  simp_rw [h]
  simp

private def pick (e : Fin b ↪ I) : Matrix (Fin b) I ℚ :=
  Matrix.of (fun k i => if e k = i then 1 else 0)

private lemma pick_mul (e : Fin b ↪ I) {J : Type} (M : Matrix I J ℚ) (k j) :
    (pick e * M) k j = M (e k) j := by
  simp [pick, Matrix.mul_apply]

private lemma decode (x : I ↪ ℚ) (s : Finset I) (card : s.card = b) :
    let V : Matrix I (Fin b) ℚ := Matrix.of fun i j => x i ^ j.val
    ∃ Q : Matrix (Fin b) I ℚ, Q * V = 1 ∧
      let c := V * Q
      c * block s = c ∧ block s * c = block s := by
  intro V
  let p := Fintype.equivFinOfCardEq (α := ↥s) (by simpa using card)
  let e := p.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let M := pick e * V
  have mv : M = Matrix.vandermonde (x ∘ e) := by
    ext k j; exact pick_mul e V k j
  have unit : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (mv.symm ▸ Matrix.det_vandermonde_ne_zero_iff.mpr
      (x.injective.comp e.injective))
  have pick_one (k j) : (1 : Mat I) (e k) j = pick e k j := by
    rw [Matrix.one_apply]; rfl
  have bs (i j) : block s i j = if i ∈ s then (1 : Mat I) i j else 0 := by
    simpa using block_mul s 1 i j
  have support : pick e * block s = pick e := by
    ext k j
    rw [pick_mul, bs, ite_eq_left (show e k ∈ s from (p.symm k).2), pick_one]
  refine ⟨M⁻¹ * pick e, by rw [Matrix.mul_assoc]; exact Matrix.nonsing_inv_mul M unit,
    by rw [Matrix.mul_assoc, Matrix.mul_assoc _ _ (block s), support], ?_⟩
  have k : pick e * (V * (M⁻¹ * pick e)) = pick e := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M unit, Matrix.one_mul]
  ext i j
  rw [block_mul, bs]
  split
  · rename_i h
    obtain ⟨t,ht⟩ := p.symm.surjective ⟨i,h⟩
    rw [← show e t = i from congrArg Subtype.val ht, ← pick_mul e (V * (M⁻¹ * pick e)), k, pick_one]
  · rfl
variable {R : Type*} [Ring R] [Lab R] (p : Mat I →+* R)

private lemma rank_block (s : Finset I) :
    rk (p (block s)) = ∑ i ∈ s, rk (p (cell i)) := by
  rw [block, map_sum]
  simpa using rk_sum_blocks s (cells_meas.map p).toOrthogonalIdempotents
    (fun _ => 1) (fun _ => Commute.one_right _)

private lemma rank_cell (i) : rk (p (cell i)) = (Fintype.card I : ℝ)⁻¹ := by
  have le (j k) : rk (p (cell j)) ≤ rk (p (cell k)) := by
    have e : cell j = Matrix.single j k 1 * cell k * Matrix.single k j 1 := by
      simp [cell, Matrix.single_mul_single_same]
    rw [e, map_mul, map_mul]
    exact (Lab.mul_le_l ..).trans (Lab.mul_le_r ..)
  have t := rank_block p univ
  rw [block, cells_meas.complete, map_one, Lab.rk_one,
    sum_congr rfl (fun j _ => le_antisymm (le j i) (le i j)),
    sum_const, card_univ, nsmul_eq_mul] at t
  exact eq_inv_of_mul_eq_one_right t.symm

private def cells (k : ℕ) (h : ∀ m, On {k} (p m)) : Cells R I k :=
  ⟨_, cells_meas.map p, fun _ => h _, rank_cell p⟩

private lemma code {t : ℕ} (p : Mat (Fin t) →+* R) (k : ℕ)
    (h : ∀ m, On {k} (p m)) (le : b ≤ t) : Nonempty (Code R t b k) := by
  let x : Fin t ↪ ℚ := ⟨fun i => i.val, fun _ _ e => Fin.ext (Nat.cast_injective e)⟩
  obtain ⟨s, -, card⟩ := exists_subset_card_eq (by simpa using le : b ≤ (univ : Finset (Fin t)).card)
  let V : Matrix (Fin t) (Fin b) ℚ := Matrix.of fun i j => x i ^ j.val
  obtain ⟨Q, q, cp, pc⟩ := decode x s card
  let C := V * Q
  change C * _ = C at cp
  change _ * C = _ at pc
  change Q * V = 1 at q
  refine ⟨cells p k h, p C, h C, IsIdempotentElem.map ?_ p, ?_, ?_⟩
  · unfold IsIdempotentElem C
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, q, Matrix.one_mul]
  · trans rk (p (block s))
    · apply le_antisymm
      · rw [← cp, map_mul]; exact Lab.mul_le_r ..
      · rw [← pc, map_mul]; exact Lab.mul_le_r ..
    rw [rank_block]
    simp [rank_cell,card,div_eq_mul_inv]
  · intro u hu f cf hf
    obtain ⟨w, sub, cw⟩ := exists_subset_card_eq hu
    obtain ⟨P, r, dp, -⟩ := decode x w cw
    change P * V = 1 at r
    let D := V * P
    change D * _ = D at dp
    have dc : D * C = C := by
      unfold D C
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, r, Matrix.one_mul]
    have df : p D * f = f := by
      calc
        _ = p D * (p C * f) := by rw [cf]
        _ = _ := by rw [← mul_assoc, ← map_mul, dc, cf]
    have z : p (block w) * f = 0 := by
      rw [block, map_sum, sum_mul]
      exact sum_eq_zero fun j hj => hf j (sub hj)
    rw [← df, ← dp, map_mul, mul_assoc, z, mul_zero]
end Codes
open Split Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]

private def stackRing (X : C.Ob) (I : Type) [Fintype I] [DecidableEq I] :
    Matrix I I X.End →+* (X.cols I).End where
  toFun M := ⟨X.opMat M, X.opMat_on _⟩
  map_one' := Hom.ext (X.opMat_one)
  map_mul' M N := Hom.ext (X.opMat_mul M N)
  map_zero' := Hom.ext (Stack.opMat_zero ..)
  map_add' _ _ := Hom.ext (Stack.opMat_add ..)
variable [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]

private lemma matrix (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (i : ℕ) :
    ∃ p : Matrix I I ℚ →+* Cyl C, ∀ m, Lab.On {i} (p m) := by
  let X := (1 : C.Ob)
  obtain ⟨h⟩ := (Ready.rational (C := C))
  have pos : 0 < (X.cols I).rk := by
    rw [rk_cols, rk_one, mul_one]
    exact Nat.cast_pos.mpr Nat.card_pos
  let v := Word.single (C := C) ⟨i, 0, X.cols I, pos⟩
  exact ⟨v.cyl.comp ((stackRing X I).comp h.mapMatrix),
    fun _ => v.on_cyl (by simp [v, Word.colors]) _⟩

instance : HasCodes (Cyl C) where
  cells I _ _ i := by
    obtain ⟨p,h⟩ := matrix (C := C) I i
    exact ⟨Codes.cells p i h⟩
  code {t _} i pos le := by
    let : NeZero t := ⟨pos.ne'⟩
    obtain ⟨p,h⟩ := matrix (C := C) (Fin t) i
    exact Codes.code p i h le
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end

-- C08.Approx.Comm.lean
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx

theorem comm : CommTask := by
  constructor
  intro C _ _ _ _ _ _ _ _ scale rat split K _ _ _ left right ε he _
  let : Ready C := ⟨split, scale, ⟨rat⟩⟩
  let : Bi K := ⟨left,right⟩
  obtain ⟨g,rfl⟩ := Grid.exists_grid (K := K) he
  refine ⟨g.δ, g.hδ, ?_⟩
  intro L _ _
  obtain ⟨t⟩ : Nonempty (Tune g L) := Tune.exists_tune
  refine ⟨t.α,t.hα,?_⟩
  intro X p k pos meas flat
  refine ⟨g.Tuple, inferInstance, g.inhabited_tuple, g.code, g.value, ?_⟩
  intro η hη
  obtain ⟨r,hr,rfl⟩ : ∃ r : ℝ, 0 < r ∧ η = 25*r :=
    ⟨η / 25, div_pos hη (by norm_num), (mul_div_cancel₀ _ (by norm_num)).symm⟩
  let M : Contest C t := ⟨X,pos,p,k,meas,flat⟩
  obtain ⟨I,_,G,W,S⟩ := M.input.solve hr
  obtain ⟨s⟩ := S
  obtain ⟨P⟩ := s.stock
  obtain ⟨T⟩ := Template.exists_template s
  exact ⟨T.spectator,T.H,T.test, T.rankSpectator,T.rankAux,
    T.reads P,T.low P hr.le,T.low_rev P hr.le⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
