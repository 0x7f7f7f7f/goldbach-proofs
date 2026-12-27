import Conjectures.Bsd.PortNeutralUnitary.A54

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.BSD.RADCOM.Split
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Stack.Tensor.lean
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
variable [C.Tensor]
namespace Ob
variable {X Y V W : C.Ob} {d : Finset ι} {f : ι → C.Arr} {g : C.Arr}

theorem sum_mul_arr (hf : ∀ i ∈ d, (Sheet.Arr.On (f i) X Y)) (hg : (Sheet.Arr.On g V W)) :
    (X.sum Y d f) * g = (X * V).sum (Y * W) d fun i => f i * g := by
  induction d using Finset.induction_on with
  | empty => simp [hg.src, hg.tgt]
  | insert i d hn ih =>
    have hi := hf i (Finset.mem_insert_self ..)
    rw [sum_insert hn hi, add_mul_arr (by exact par_iff.mpr ⟨Eq.trans (on_iff.mp hi).left (Eq.symm (src_sum X Y d f)), Eq.trans (on_iff.mp hi).right (Eq.symm (tgt_sum X Y d f))⟩), ih,
      sum_insert (f := fun i => f i * g) hn (hi.mul hg)]
    exact fun j hj => hf j (Finset.mem_insert_of_mem hj)

theorem mul_sum_arr (hg : (Sheet.Arr.On g V W)) (hf : ∀ i ∈ d, (Sheet.Arr.On (f i) X Y)) :
    g * (X.sum Y d f) = (V * X).sum (W * Y) d fun i => g * f i := by
  induction d using Finset.induction_on with
  | empty => simp [hg.src, hg.tgt]
  | insert i d hn ih =>
    have hi := hf i (Finset.mem_insert_self ..)
    rw [sum_insert hn hi, mul_add_arr _ (by exact par_iff.mpr ⟨Eq.trans (on_iff.mp hi).left (Eq.symm (src_sum X Y d f)), Eq.trans (on_iff.mp hi).right (Eq.symm (tgt_sum X Y d f))⟩), ih,
      sum_insert (f := fun i => g * f i) hn (hg.mul hi)]
    exact fun j hj => hf j (Finset.mem_insert_of_mem hj)
variable [Finite ι]

theorem sumAll_mul (hf : ∀ i, (Sheet.Arr.On (f i) X Y)) (hg : (Sheet.Arr.On g V W)) :
    (X.sumAll Y f) * g = (X * V).sumAll (Y * W) fun i => f i * g :=
  sum_mul_arr (fun i _ => hf i) hg

theorem mul_sumAll (hg : (Sheet.Arr.On g V W)) (hf : ∀ i, (Sheet.Arr.On (f i) X Y)) :
    g * (X.sumAll Y f) = (V * X).sumAll (W * Y) fun i => g * f i :=
  mul_sum_arr hg fun i _ => hf i
end Ob
namespace Stack
variable [Finite ι] [Finite κ]
variable (s s' : C.Stack ι) (t t' : C.Stack κ)
  (X : C.Ob) {Y V W : C.Ob}

def tensorRight : C.Stack ι where
  total := s.total * X
  part i := s.part i * X
  inc i := s.inc i * X.id
  pr i := s.pr i * X.id
  inc_on i := by exact on_iff.mpr ⟨Eq.trans (src_mul (s.inc i) X.id) (Eq.trans (congrArg (fun x => x * X.id.src) (src_inc s i)) (congrArg (fun x => s.part i * x) (src_id X))), Eq.trans (tgt_mul (s.inc i) X.id) (Eq.trans (congrArg (fun x => x * X.id.tgt) (tgt_inc s i)) (congrArg (fun x => s.total * x) (tgt_id X)))⟩
  pr_on i := by exact on_iff.mpr ⟨Eq.trans (src_mul (s.pr i) X.id) (Eq.trans (congrArg (fun x => x * X.id.src) (src_pr s i)) (congrArg (fun x => s.total * x) (src_id X))), Eq.trans (tgt_mul (s.pr i) X.id) (Eq.trans (congrArg (fun x => x * X.id.tgt) (tgt_pr s i)) (congrArg (fun x => s.part i * x) (tgt_id X)))⟩
  pr_inc i := by (focus (rewrite [← comp_mul_id, pr_inc, id_mul]; rotate_left; exact Eq.trans (tgt_inc s i) (Eq.symm (src_pr s i)); try with_reducible rfl))
  pr_inc_ne h := by
    (focus (rewrite [← comp_mul_id, pr_inc_ne _ h, zero_mul_arr, src_id, tgt_id]; rotate_left; (expose_names; exact Eq.trans (tgt_inc s j) (Eq.symm (src_pr s i))); try with_reducible rfl))
  sum_inc_pr := by
    have h : ∀ i, (Sheet.Arr.On ((Sheet.Arr.comp (s.inc i) (s.pr i))) s.total s.total) := fun _ => by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp (s.inc x) (s.pr x)) (src_pr s x), Eq.trans (tgt_comp (s.inc x) (s.pr x)) (tgt_inc s x)⟩)
    rw [id_mul, ← s.sum_inc_pr,
        sumAll_mul h (on_self X.id)]
    exact sumAll_congr _ _ fun i => by (focus (rewrite [← comp_mul_id]; rotate_left; exact Eq.trans (tgt_pr s i) (Eq.symm (src_inc s i)); try with_reducible rfl))

@[simp] theorem tensorRight_total : (s.tensorRight X).total = s.total * X := rfl

@[simp] theorem tensorRight_part (i : ι) : (s.tensorRight X).part i = s.part i * X := rfl

@[simp] theorem tensorRight_inc (i : ι) : (s.tensorRight X).inc i = s.inc i * X.id := rfl

@[simp] theorem tensorRight_pr (i : ι) : (s.tensorRight X).pr i = s.pr i * X.id := rfl

theorem tensorRight_lift {f : ι → C.Arr} {g : C.Arr}
    (hf : ∀ i, (Sheet.Arr.On (f i) Y (s.part i))) (hg : (Sheet.Arr.On g V W)) :
    ((s.tensorRight W).lift (Y * V) fun i => f i * g) = s.lift Y f * g := by
  refine (s.tensorRight W).pr_ext (lift_on ..) (by exact on_iff.mpr ⟨Eq.trans (src_mul (s.lift Y f) g) (Eq.trans (congrArg (fun x => x * g.src) (src_lift s Y f)) (congrArg (fun x => Y * x) (on_iff.mp hg).left)), Eq.trans (Eq.trans (tgt_mul (s.lift Y f) g) (Eq.trans (congrArg (fun x => x * g.tgt) (tgt_lift s Y f)) (congrArg (fun x => s.total * x) (on_iff.mp hg).right))) (Eq.symm (tensorRight_total s W))⟩) fun i => ?_
  rw [pr_lift]
  · (focus (rewrite [tensorRight_pr, ← comp_mul_comp, pr_lift s hf, id_comp hg.tgt]; rotate_left; exact Eq.trans (tgt_lift s Y f) (Eq.symm (src_pr s i)); exact Eq.trans (on_iff.mp hg).right (Eq.symm (src_id W)); try with_reducible rfl))
  · exact fun j => by exact on_iff.mpr ⟨Eq.trans (src_mul (f j) g) (Eq.trans (congrArg (fun x => x * g.src) ((fun i => (on_iff.mp (hf i)).left) j)) (congrArg (fun x => Y * x) (on_iff.mp hg).left)), Eq.trans (Eq.trans (tgt_mul (f j) g) (Eq.trans (congrArg (fun x => x * g.tgt) ((fun i => (on_iff.mp (hf i)).right) j)) (congrArg (fun x => s.part j * x) (on_iff.mp hg).right))) (Eq.symm (tensorRight_part s W j))⟩

theorem tensorRight_desc {f : ι → C.Arr} {g : C.Arr}
    (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) Y)) (hg : (Sheet.Arr.On g V W)) :
    ((s.tensorRight V).desc (Y * W) fun i => f i * g) = s.desc Y f * g := by
  refine (s.tensorRight V).inc_ext (desc_on ..) (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (s.desc Y f) g) (Eq.trans (congrArg (fun x => x * g.src) (src_desc s Y f)) (congrArg (fun x => s.total * x) (on_iff.mp hg).left))) (Eq.symm (tensorRight_total s V)), Eq.trans (tgt_mul (s.desc Y f) g) (Eq.trans (congrArg (fun x => x * g.tgt) (tgt_desc s Y f)) (congrArg (fun x => Y * x) (on_iff.mp hg).right))⟩) fun i => ?_
  rw [desc_inc]
  · (focus (rewrite [tensorRight_inc, ← comp_mul_comp, desc_inc s hf, comp_id hg.src]; rotate_left; exact Eq.trans (tgt_inc s i) (Eq.symm (src_desc s Y f)); exact Eq.trans (tgt_id V) (Eq.symm (on_iff.mp hg).left); try with_reducible rfl))
  · exact fun j => by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (f j) g) (Eq.trans (congrArg (fun x => x * g.src) ((fun i => (on_iff.mp (hf i)).left) j)) (congrArg (fun x => s.part j * x) (on_iff.mp hg).left))) (Eq.symm (tensorRight_part s V j)), Eq.trans (tgt_mul (f j) g) (Eq.trans (congrArg (fun x => x * g.tgt) ((fun i => (on_iff.mp (hf i)).right) j)) (congrArg (fun x => Y * x) (on_iff.mp hg).right))⟩

theorem tensorRight_diag {f : ι → C.Arr} {g : C.Arr}
    (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (s'.part i))) (hg : (Sheet.Arr.On g V W)) :
    ((s.tensorRight V).diag (s'.tensorRight W) fun i => f i * g) = s.diag s' f * g := by
  refine (s.tensorRight V).inc_ext (diag_on ..) (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (s.diag s' f) g) (Eq.trans (congrArg (fun x => x * g.src) (src_diag s s' f)) (congrArg (fun x => s.total * x) (on_iff.mp hg).left))) (Eq.symm (tensorRight_total s V)), Eq.trans (Eq.trans (tgt_mul (s.diag s' f) g) (Eq.trans (congrArg (fun x => x * g.tgt) (tgt_diag s s' f)) (congrArg (fun x => s'.total * x) (on_iff.mp hg).right))) (Eq.symm (tensorRight_total s' W))⟩) fun i => ?_
  rw [diag_inc]
  · (focus (rewrite [tensorRight_inc, tensorRight_inc, ← comp_mul_comp, ← comp_mul_comp, diag_inc s s' hf, comp_id hg.src, id_comp hg.tgt]; rotate_left; exact Eq.trans (tgt_inc s i) (Eq.symm (src_diag s s' f)); exact Eq.trans (tgt_id V) (Eq.symm (on_iff.mp hg).left); exact Eq.trans ((fun i => (on_iff.mp (hf i)).right) i) (Eq.symm (src_inc s' i)); exact Eq.trans (on_iff.mp hg).right (Eq.symm (src_id W)); try with_reducible rfl))
  · exact fun j => by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (f j) g) (Eq.trans (congrArg (fun x => x * g.src) ((fun i => (on_iff.mp (hf i)).left) j)) (congrArg (fun x => s.part j * x) (on_iff.mp hg).left))) (Eq.symm (tensorRight_part s V j)), Eq.trans (Eq.trans (tgt_mul (f j) g) (Eq.trans (congrArg (fun x => x * g.tgt) ((fun i => (on_iff.mp (hf i)).right) j)) (congrArg (fun x => s'.part j * x) (on_iff.mp hg).right))) (Eq.symm (tensorRight_part s' W j))⟩

theorem tensorRight_box [C.Rectangle] {U : ι → C.Cut} {T : C.Cut}
    (hu : ∀ i, U i ≤ (s.part i).full) (ht : T ≤ X.full) :
    ((s.tensorRight X).box fun i => U i * T) = s.box U * T := by
  let := Fintype.ofFinite ι
  rw [box_eq, box_eq, finset_sup_mul]
  refine congrArg (Finset.sup Finset.univ) (funext fun i => ?_)
  rw [tensorRight_inc]
  exact map_mul_id (by exact le_trans (hu i) (Eq.mpr (congrArg (fun x => (s.part i).full ≤ x.full) (src_inc s i)) (le_refl (s.part i).full))) ht

def tensorLeft : C.Stack ι where
  total := X * s.total
  part i := X * s.part i
  inc i := X.id * s.inc i
  pr i := X.id * s.pr i
  inc_on i := by exact on_iff.mpr ⟨Eq.trans (src_mul X.id (s.inc i)) (Eq.trans (congrArg (fun x => x * (s.inc i).src) (src_id X)) (congrArg (fun x => X * x) (src_inc s i))), Eq.trans (tgt_mul X.id (s.inc i)) (Eq.trans (congrArg (fun x => x * (s.inc i).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_inc s i)))⟩
  pr_on i := by exact on_iff.mpr ⟨Eq.trans (src_mul X.id (s.pr i)) (Eq.trans (congrArg (fun x => x * (s.pr i).src) (src_id X)) (congrArg (fun x => X * x) (src_pr s i))), Eq.trans (tgt_mul X.id (s.pr i)) (Eq.trans (congrArg (fun x => x * (s.pr i).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_pr s i)))⟩
  pr_inc i := by (focus (rewrite [← id_mul_comp, pr_inc, id_mul]; rotate_left; exact Eq.trans (tgt_inc s i) (Eq.symm (src_pr s i)); try with_reducible rfl))
  pr_inc_ne h := by
    (focus (rewrite [← id_mul_comp, pr_inc_ne _ h, mul_zero_arr, src_id, tgt_id]; rotate_left; (expose_names; exact Eq.trans (tgt_inc s j) (Eq.symm (src_pr s i))); try with_reducible rfl))
  sum_inc_pr := by
    have h : ∀ i, (Sheet.Arr.On ((Sheet.Arr.comp (s.inc i) (s.pr i))) s.total s.total) := fun _ => by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp (s.inc x) (s.pr x)) (src_pr s x), Eq.trans (tgt_comp (s.inc x) (s.pr x)) (tgt_inc s x)⟩)
    rw [id_mul, ← s.sum_inc_pr,
        mul_sumAll (on_self X.id) h]
    exact sumAll_congr _ _ fun i => by (focus (rewrite [← id_mul_comp]; rotate_left; exact Eq.trans (tgt_pr s i) (Eq.symm (src_inc s i)); try with_reducible rfl))

@[simp] theorem tensorLeft_total : (s.tensorLeft X).total = X * s.total := rfl

@[simp] theorem tensorLeft_part (i : ι) : (s.tensorLeft X).part i = X * s.part i := rfl

@[simp] theorem tensorLeft_inc (i : ι) : (s.tensorLeft X).inc i = X.id * s.inc i := rfl

@[simp] theorem tensorLeft_pr (i : ι) : (s.tensorLeft X).pr i = X.id * s.pr i := rfl

theorem tensorLeft_lift {f : ι → C.Arr} {g : C.Arr}
    (hf : ∀ i, (Sheet.Arr.On (f i) Y (s.part i))) (hg : (Sheet.Arr.On g V W)) :
    ((s.tensorLeft W).lift (V * Y) fun i => g * f i) = g * s.lift Y f := by
  refine (s.tensorLeft W).pr_ext (lift_on ..) (by exact on_iff.mpr ⟨Eq.trans (src_mul g (s.lift Y f)) (Eq.trans (congrArg (fun x => x * (s.lift Y f).src) (on_iff.mp hg).left) (congrArg (fun x => V * x) (src_lift s Y f))), Eq.trans (Eq.trans (tgt_mul g (s.lift Y f)) (Eq.trans (congrArg (fun x => x * (s.lift Y f).tgt) (on_iff.mp hg).right) (congrArg (fun x => W * x) (tgt_lift s Y f)))) (Eq.symm (tensorLeft_total s W))⟩) fun i => ?_
  rw [pr_lift]
  · (focus (rewrite [tensorLeft_pr, ← comp_mul_comp, pr_lift s hf, id_comp hg.tgt]; rotate_left; exact Eq.trans (on_iff.mp hg).right (Eq.symm (src_id W)); exact Eq.trans (tgt_lift s Y f) (Eq.symm (src_pr s i)); try with_reducible rfl))
  · exact fun j => by exact on_iff.mpr ⟨Eq.trans (src_mul g (f j)) (Eq.trans (congrArg (fun x => x * (f j).src) (on_iff.mp hg).left) (congrArg (fun x => V * x) ((fun i => (on_iff.mp (hf i)).left) j))), Eq.trans (Eq.trans (tgt_mul g (f j)) (Eq.trans (congrArg (fun x => x * (f j).tgt) (on_iff.mp hg).right) (congrArg (fun x => W * x) ((fun i => (on_iff.mp (hf i)).right) j)))) (Eq.symm (tensorLeft_part s W j))⟩

theorem tensorLeft_desc {f : ι → C.Arr} {g : C.Arr}
    (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) Y)) (hg : (Sheet.Arr.On g V W)) :
    ((s.tensorLeft V).desc (W * Y) fun i => g * f i) = g * s.desc Y f := by
  refine (s.tensorLeft V).inc_ext (desc_on ..) (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul g (s.desc Y f)) (Eq.trans (congrArg (fun x => x * (s.desc Y f).src) (on_iff.mp hg).left) (congrArg (fun x => V * x) (src_desc s Y f)))) (Eq.symm (tensorLeft_total s V)), Eq.trans (tgt_mul g (s.desc Y f)) (Eq.trans (congrArg (fun x => x * (s.desc Y f).tgt) (on_iff.mp hg).right) (congrArg (fun x => W * x) (tgt_desc s Y f)))⟩) fun i => ?_
  rw [desc_inc]
  · (focus (rewrite [tensorLeft_inc, ← comp_mul_comp, desc_inc s hf, comp_id hg.src]; rotate_left; exact Eq.trans (tgt_id V) (Eq.symm (on_iff.mp hg).left); exact Eq.trans (tgt_inc s i) (Eq.symm (src_desc s Y f)); try with_reducible rfl))
  · exact fun j => by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul g (f j)) (Eq.trans (congrArg (fun x => x * (f j).src) (on_iff.mp hg).left) (congrArg (fun x => V * x) ((fun i => (on_iff.mp (hf i)).left) j)))) (Eq.symm (tensorLeft_part s V j)), Eq.trans (tgt_mul g (f j)) (Eq.trans (congrArg (fun x => x * (f j).tgt) (on_iff.mp hg).right) (congrArg (fun x => W * x) ((fun i => (on_iff.mp (hf i)).right) j)))⟩

theorem tensorLeft_diag {f : ι → C.Arr} {g : C.Arr}
    (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (s'.part i))) (hg : (Sheet.Arr.On g V W)) :
    ((s.tensorLeft V).diag (s'.tensorLeft W) fun i => g * f i) = g * s.diag s' f := by
  refine (s.tensorLeft V).inc_ext (diag_on ..) (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul g (s.diag s' f)) (Eq.trans (congrArg (fun x => x * (s.diag s' f).src) (on_iff.mp hg).left) (congrArg (fun x => V * x) (src_diag s s' f)))) (Eq.symm (tensorLeft_total s V)), Eq.trans (Eq.trans (tgt_mul g (s.diag s' f)) (Eq.trans (congrArg (fun x => x * (s.diag s' f).tgt) (on_iff.mp hg).right) (congrArg (fun x => W * x) (tgt_diag s s' f)))) (Eq.symm (tensorLeft_total s' W))⟩) fun i => ?_
  rw [diag_inc]
  · (focus (rewrite [tensorLeft_inc, tensorLeft_inc, ← comp_mul_comp, ← comp_mul_comp, diag_inc s s' hf, comp_id hg.src, id_comp hg.tgt]; rotate_left; exact Eq.trans (tgt_id V) (Eq.symm (on_iff.mp hg).left); exact Eq.trans (tgt_inc s i) (Eq.symm (src_diag s s' f)); exact Eq.trans (on_iff.mp hg).right (Eq.symm (src_id W)); exact Eq.trans ((fun i => (on_iff.mp (hf i)).right) i) (Eq.symm (src_inc s' i)); try with_reducible rfl))
  · exact fun j => by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul g (f j)) (Eq.trans (congrArg (fun x => x * (f j).src) (on_iff.mp hg).left) (congrArg (fun x => V * x) ((fun i => (on_iff.mp (hf i)).left) j)))) (Eq.symm (tensorLeft_part s V j)), Eq.trans (Eq.trans (tgt_mul g (f j)) (Eq.trans (congrArg (fun x => x * (f j).tgt) (on_iff.mp hg).right) (congrArg (fun x => W * x) ((fun i => (on_iff.mp (hf i)).right) j)))) (Eq.symm (tensorLeft_part s' W j))⟩

theorem tensorLeft_box [C.Rectangle] {U : ι → C.Cut} {T : C.Cut}
    (hu : ∀ i, U i ≤ (s.part i).full) (ht : T ≤ X.full) :
    ((s.tensorLeft X).box fun i => T * U i) = T * s.box U := by
  let := Fintype.ofFinite ι
  rw [box_eq, box_eq, mul_finset_sup]
  refine congrArg (Finset.sup Finset.univ) (funext fun i => ?_)
  rw [tensorLeft_inc]
  exact map_id_mul ht (by exact le_trans (hu i) (Eq.mpr (congrArg (fun x => (s.part i).full ≤ x.full) (src_inc s i)) (le_refl (s.part i).full)))

def copyMaps (s : C.Stack ι) (inc pr : ι → C.Arr)
    (hi : s.inc = inc) (hp : s.pr = pr) : C.Stack ι where
  part := s.part
  total := s.total
  inc := inc
  pr := pr
  inc_on := hi ▸ s.inc_on
  pr_on := hp ▸ s.pr_on
  pr_inc := hi ▸ hp ▸ s.pr_inc
  pr_inc_ne h := hi ▸ hp ▸ s.pr_inc_ne h
  sum_inc_pr := hi ▸ hp ▸ s.sum_inc_pr

def tensor : C.Stack (ι × κ) :=
  copyMaps
    ((s.tensorRight t.total).prod (fun i => t.tensorLeft (s.part i)) (fun _ => rfl))
    (fun p => s.inc p.1 * t.inc p.2)
    (fun p => s.pr p.1 * t.pr p.2)
    (funext fun p => by
      (focus (rewrite (config := { transparency := .default }) [prod_inc, tensorRight_inc, tensorLeft_inc, ← comp_mul_comp, comp_id, id_comp]; rotate_left; exact tgt_inc t p.2; exact src_inc s p.1; exact Eq.trans (tgt_id (s.part p.1)) (Eq.symm (src_inc s p.1)); exact Eq.trans (tgt_inc t p.2) (Eq.symm (src_id t.total)); try with_reducible rfl)))
    (funext fun p => by
      (focus (rewrite (config := { transparency := .default }) [prod_pr, tensorLeft_pr, tensorRight_pr, ← comp_mul_comp, id_comp, comp_id]; rotate_left; exact src_pr t p.2; exact tgt_pr s p.1; exact Eq.trans (tgt_pr s p.1) (Eq.symm (src_id (s.part p.1))); exact Eq.trans (tgt_id t.total) (Eq.symm (src_pr t p.2)); try with_reducible rfl)))

@[simp] theorem tensor_total : (s.tensor t).total = s.total * t.total := rfl

@[simp] theorem tensor_part (p : ι × κ) :
    (s.tensor t).part p = s.part p.1 * t.part p.2 := rfl

@[simp] theorem tensor_inc (p : ι × κ) :
    (s.tensor t).inc p = s.inc p.1 * t.inc p.2 := rfl

@[simp] theorem tensor_pr (p : ι × κ) :
    (s.tensor t).pr p = s.pr p.1 * t.pr p.2 := rfl

theorem tensor_eq_prod :
    s.tensor t = (s.tensorRight t.total).prod (fun i => t.tensorLeft (s.part i)) (fun _ => rfl) := by
  refine ext_inc _ _ rfl rfl (funext fun p => ?_)
  (focus (rewrite (config := { transparency := .default }) [tensor_inc, prod_inc, tensorRight_inc, tensorLeft_inc, ← comp_mul_comp, comp_id, id_comp]; rotate_left; exact tgt_inc t p.2; exact src_inc s p.1; exact Eq.trans (tgt_id (s.part p.1)) (Eq.symm (src_inc s p.1)); exact Eq.trans (tgt_inc t p.2) (Eq.symm (src_id t.total)); try with_reducible rfl))

theorem tensor_reindex_comm_eq_prod :
    (s.tensor t).reindex (Equiv.prodComm _ _) =
      (t.tensorLeft s.total).prod (fun j => s.tensorRight (t.part j)) (fun _ => rfl) := by
  refine ext_inc _ _ rfl rfl (funext fun p => ?_)
  simp only [reindex_inc, tensor_inc, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  (focus (rewrite (config := { transparency := .default }) [prod_inc, tensorLeft_inc, tensorRight_inc, ← comp_mul_comp, id_comp, comp_id]; rotate_left; exact src_inc t p.1; exact tgt_inc s p.2; exact Eq.trans (tgt_inc s p.2) (Eq.symm (src_id s.total)); exact Eq.trans (tgt_id (t.part p.1)) (Eq.symm (src_inc t p.1)); try with_reducible rfl))
variable {f : ι → C.Arr} {g : κ → C.Arr}

theorem tensor_lift
    (hf : ∀ i, (Sheet.Arr.On (f i) Y (s.part i))) (hg : ∀ j, (Sheet.Arr.On (g j) V (t.part j))) :
    ((s.tensor t).lift (Y * V) fun p => f p.1 * g p.2) = s.lift Y f * t.lift V g := by
  refine (s.tensor t).pr_ext (lift_on ..) (by exact on_iff.mpr ⟨Eq.trans (src_mul (s.lift Y f) (t.lift V g)) (Eq.trans (congrArg (fun x => x * (t.lift V g).src) (src_lift s Y f)) (congrArg (fun x => Y * x) (src_lift t V g))), Eq.trans (Eq.trans (tgt_mul (s.lift Y f) (t.lift V g)) (Eq.trans (congrArg (fun x => x * (t.lift V g).tgt) (tgt_lift s Y f)) (congrArg (fun x => s.total * x) (tgt_lift t V g)))) (Eq.symm (tensor_total s t))⟩) fun p => ?_
  rw [pr_lift]
  · (focus (rewrite [tensor_pr, ← comp_mul_comp, pr_lift s hf, pr_lift t hg]; rotate_left; exact Eq.trans (tgt_lift s Y f) (Eq.symm (src_pr s p.1)); exact Eq.trans (tgt_lift t V g) (Eq.symm (src_pr t p.2)); try with_reducible rfl))
  · exact fun q => by exact on_iff.mpr ⟨Eq.trans (src_mul (f q.1) (g q.2)) (Eq.trans (congrArg (fun x => x * (g q.2).src) ((fun i => (on_iff.mp (hf i)).left) q.1)) (congrArg (fun x => Y * x) ((fun j => (on_iff.mp (hg j)).left) q.2))), Eq.trans (Eq.trans (tgt_mul (f q.1) (g q.2)) (Eq.trans (congrArg (fun x => x * (g q.2).tgt) ((fun i => (on_iff.mp (hf i)).right) q.1)) (congrArg (fun x => s.part q.1 * x) ((fun j => (on_iff.mp (hg j)).right) q.2)))) (Eq.symm (tensor_part s t q))⟩

theorem tensor_desc
    (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) Y)) (hg : ∀ j, (Sheet.Arr.On (g j) (t.part j) V)) :
    ((s.tensor t).desc (Y * V) fun p => f p.1 * g p.2) = s.desc Y f * t.desc V g := by
  refine (s.tensor t).inc_ext (desc_on ..) (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (s.desc Y f) (t.desc V g)) (Eq.trans (congrArg (fun x => x * (t.desc V g).src) (src_desc s Y f)) (congrArg (fun x => s.total * x) (src_desc t V g)))) (Eq.symm (tensor_total s t)), Eq.trans (tgt_mul (s.desc Y f) (t.desc V g)) (Eq.trans (congrArg (fun x => x * (t.desc V g).tgt) (tgt_desc s Y f)) (congrArg (fun x => Y * x) (tgt_desc t V g)))⟩) fun p => ?_
  rw [desc_inc]
  · (focus (rewrite [tensor_inc, ← comp_mul_comp, desc_inc s hf, desc_inc t hg]; rotate_left; exact Eq.trans (tgt_inc s p.1) (Eq.symm (src_desc s Y f)); exact Eq.trans (tgt_inc t p.2) (Eq.symm (src_desc t V g)); try with_reducible rfl))
  · exact fun q => by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (f q.1) (g q.2)) (Eq.trans (congrArg (fun x => x * (g q.2).src) ((fun i => (on_iff.mp (hf i)).left) q.1)) (congrArg (fun x => s.part q.1 * x) ((fun j => (on_iff.mp (hg j)).left) q.2)))) (Eq.symm (tensor_part s t q)), Eq.trans (tgt_mul (f q.1) (g q.2)) (Eq.trans (congrArg (fun x => x * (g q.2).tgt) ((fun i => (on_iff.mp (hf i)).right) q.1)) (congrArg (fun x => Y * x) ((fun j => (on_iff.mp (hg j)).right) q.2)))⟩

theorem tensor_diag
    (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (s'.part i))) (hg : ∀ j, (Sheet.Arr.On (g j) (t.part j) (t'.part j))) :
    ((s.tensor t).diag (s'.tensor t') fun p => f p.1 * g p.2) = s.diag s' f * t.diag t' g := by
  refine (s.tensor t).inc_ext (diag_on ..) (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (s.diag s' f) (t.diag t' g)) (Eq.trans (congrArg (fun x => x * (t.diag t' g).src) (src_diag s s' f)) (congrArg (fun x => s.total * x) (src_diag t t' g)))) (Eq.symm (tensor_total s t)), Eq.trans (Eq.trans (tgt_mul (s.diag s' f) (t.diag t' g)) (Eq.trans (congrArg (fun x => x * (t.diag t' g).tgt) (tgt_diag s s' f)) (congrArg (fun x => s'.total * x) (tgt_diag t t' g)))) (Eq.symm (tensor_total s' t'))⟩) fun p => ?_
  rw [diag_inc]
  · (focus (rewrite [tensor_inc, tensor_inc, ← comp_mul_comp, ← comp_mul_comp, diag_inc s s' hf, diag_inc t t' hg]; rotate_left; exact Eq.trans (tgt_inc s p.1) (Eq.symm (src_diag s s' f)); exact Eq.trans (tgt_inc t p.2) (Eq.symm (src_diag t t' g)); exact Eq.trans ((fun i => (on_iff.mp (hf i)).right) p.1) (Eq.symm (src_inc s' p.1)); exact Eq.trans ((fun j => (on_iff.mp (hg j)).right) p.2) (Eq.symm (src_inc t' p.2)); try with_reducible rfl))
  · exact fun q => by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (f q.1) (g q.2)) (Eq.trans (congrArg (fun x => x * (g q.2).src) ((fun i => (on_iff.mp (hf i)).left) q.1)) (congrArg (fun x => s.part q.1 * x) ((fun j => (on_iff.mp (hg j)).left) q.2)))) (Eq.symm (tensor_part s t q)), Eq.trans (Eq.trans (tgt_mul (f q.1) (g q.2)) (Eq.trans (congrArg (fun x => x * (g q.2).tgt) ((fun i => (on_iff.mp (hf i)).right) q.1)) (congrArg (fun x => s'.part q.1 * x) ((fun j => (on_iff.mp (hg j)).right) q.2)))) (Eq.symm (tensor_part s' t' q))⟩

theorem tensor_box [C.Rectangle] {U : ι → C.Cut} {T : κ → C.Cut}
    (hu : ∀ i, U i ≤ (s.part i).full) (ht : ∀ j, T j ≤ (t.part j).full) :
    ((s.tensor t).box fun p => U p.1 * T p.2) = s.box U * t.box T := by
  erw [tensor_eq_prod, prod_box, ← tensorRight_box s _ hu (t.box_le_full T)]
  apply congrArg (s.tensorRight t.total).box
  funext i
  exact t.tensorLeft_box (s.part i) (U := T) (T := U i) ht (hu i)

theorem tensorRight_mul (Y : C.Ob) :
    s.tensorRight (X * Y) = (s.tensorRight X).tensorRight Y := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [id_mul, mul_assoc]

theorem tensorLeft_mul (Y : C.Ob) :
    s.tensorLeft (X * Y) = (s.tensorLeft Y).tensorLeft X := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [id_mul, mul_assoc]

theorem tensorRight_one : s.tensorRight 1 = s := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [id_one]

theorem tensorLeft_one : s.tensorLeft 1 = s := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [id_one]

theorem tensorLeft_tensorRight (Y : C.Ob) :
    (s.tensorLeft X).tensorRight Y = (s.tensorRight Y).tensorLeft X := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [mul_assoc]

theorem tensor_tensorRight :
    (s.tensor t).tensorRight X = s.tensor (t.tensorRight X) := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [mul_assoc]

theorem tensor_tensorLeft :
    (s.tensor t).tensorLeft X = (s.tensorLeft X).tensor t := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [mul_assoc]

theorem tensorRight_tensor :
    (s.tensorRight X).tensor t = s.tensor (t.tensorLeft X) := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [mul_assoc]

theorem tensor_assoc {α : Type*} [Finite α] (u : C.Stack α) :
    (s.tensor t).tensor u = (s.tensor (t.tensor u)).reindex (Equiv.prodAssoc _ _ _) := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [mul_assoc]

theorem diag_swap_right :
    ((s.tensorRight X).diag (s.tensorLeft X) fun i => (s.part i).swap X) =
      s.total.swap X := by
  refine (s.tensorRight X).inc_ext (diag_on ..) (by exact on_iff.mpr ⟨Eq.trans (src_swap s.total X) (Eq.symm (tensorRight_total s X)), Eq.trans (tgt_swap s.total X) (Eq.symm (tensorLeft_total s X))⟩) fun i => ?_
  rw [diag_inc]
  · exact (Ob.swap_nat_on (s.inc_on i) (on_self X.id)).symm
  · exact fun j => by exact on_iff.mpr ⟨Eq.trans (src_swap (s.part j) X) (Eq.symm (tensorRight_part s X j)), Eq.trans (tgt_swap (s.part j) X) (Eq.symm (tensorLeft_part s X j))⟩

theorem diag_swap_left :
    ((s.tensorLeft X).diag (s.tensorRight X) fun i => X.swap (s.part i)) =
      X.swap s.total := by
  refine (s.tensorLeft X).inc_ext (diag_on ..) (by exact on_iff.mpr ⟨Eq.trans (src_swap X s.total) (Eq.symm (tensorLeft_total s X)), Eq.trans (tgt_swap X s.total) (Eq.symm (tensorRight_total s X))⟩) fun i => ?_
  rw [diag_inc]
  · exact (Ob.swap_nat_on (on_self X.id) (s.inc_on i)).symm
  · exact fun j => by exact on_iff.mpr ⟨Eq.trans (src_swap X (s.part j)) (Eq.symm (tensorLeft_part s X j)), Eq.trans (tgt_swap X (s.part j)) (Eq.symm (tensorRight_part s X j))⟩

theorem diag_swap :
    ((s.tensor t).diag ((t.tensor s).reindex (Equiv.prodComm _ _))
      fun p => (s.part p.1).swap (t.part p.2)) = s.total.swap t.total := by
  refine (s.tensor t).inc_ext (diag_on ..) (by simp) fun p => ?_
  rw [diag_inc]
  · simp only [reindex_inc, tensor_inc, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    exact (Ob.swap_nat_on (s.inc_on p.1) (t.inc_on p.2)).symm
  · simp
end Stack
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C09.Chart.Box.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr.On
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet.Arr Sheet.Ob
variable {G : Sheet} [G.Tensor] [G.Rectangle]
  {f g : G.Arr}
namespace Sheet.Arr.On

theorem graph_mul_id {X Y : G.Ob} (h : (Sheet.Arr.On f X Y)) (Z : G.Ob) :
    (f * Z.id).graph = (X.plusMul Y Z).map (f.graph * Z.full) := by
  (focus (rewrite [graph, graph, ← im_id Z, ← im_mul, ← im_comp, plusMul_pair, src_mul, src_id, Tensor.id_mul]; rotate_left; exact Eq.trans (tgt_id f.src) (on_iff.mp h).left; exact (on_iff.mp h).right; exact tgt_id Z; exact Eq.trans (Eq.trans (src_id f.src) (on_iff.mp h).left) (Eq.symm (on_iff.mp h).left); try with_reducible rfl))

theorem graph_id_mul {X Y : G.Ob} (h : (Sheet.Arr.On f X Y)) (Z : G.Ob) :
    (Z.id * f).graph = (Z.mulPlus X Y).map (Z.full * f.graph) := by
  (focus (rewrite [graph, graph, ← im_id Z, ← im_mul, ← im_comp, mulPlus_pair, src_mul, src_id, Tensor.id_mul]; rotate_left; exact Eq.trans (tgt_id f.src) (on_iff.mp h).left; exact (on_iff.mp h).right; exact tgt_id Z; exact Eq.trans (Eq.trans (src_id f.src) (on_iff.mp h).left) (Eq.symm (on_iff.mp h).left); try with_reducible rfl))
end Sheet.Arr.On
namespace Chart.Boxed
variable [G.Length] {S T R : Shell G} {c : Chart S ℝ} {d : Chart T ℝ} {e : Chart R ℝ}
  {P : S.Box T R}
  (hb : c.Boxed d e P) (hc : c.Law) (hd : d.Law)
  {A A' : S.F} {B B' : T.F}
include hb hc hd

theorem d_box (a : S.Ok A) (b : T.Ok B) :
    e.d (P.box A B) = c.d A * (T.η B).rk + (S.η A).rk * d.d B := by
  rw [Chart.d, P.eta_box, full_mul, hb.deg_mul (hc.full a) (hd.full b)]
  rfl

theorem pole_mul_id (hf : c.Rational A A' f) (b : T.Ok B) :
    e.pole (P.box A B) (P.box A' B) (f * (T.η B).id) =
      c.pole A A' f * (T.η B).rk := by
  rw [pole, hb.d_box hc hd hf.ok_src b, hf.on.graph_mul_id,
    (hb.plusMul hf.ok_src hf.ok_tgt b).eq (hb.reg_mul hf.reg (hd.full b)),
    hb.deg_mul hf.reg (hd.full b), len_graph, hf.on.src, c.deg_graph]
  unfold Chart.d Ob.rk
  ring

theorem pole_id_mul (a : S.Ok A) (hg : d.Rational B B' g) :
    e.pole (P.box A B) (P.box A B') ((S.η A).id * g) =
      (S.η A).rk * d.pole B B' g := by
  rw [pole, hb.d_box hc hd a hg.ok_src, hg.on.graph_id_mul,
    (hb.mulPlus a hg.ok_src hg.ok_tgt).eq (hb.reg_mul (hc.full a) hg.reg),
    hb.deg_mul (hc.full a) hg.reg, len_graph, hg.on.src, d.deg_graph]
  unfold Chart.d Ob.rk
  ring
variable (he : e.Law)
include he

omit hc in
private theorem rational_mul_id (hf : c.Rational A A' f) (b : T.Ok B) :
    e.Rational (P.box A B) (P.box A' B) (f * (T.η B).id) := by
  have := hf.on
  refine ⟨P.ok hf.ok_src b, P.ok hf.ok_tgt b, by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul f (T.η B).id) (Eq.trans (congrArg (fun x => x * (T.η B).id.src) (on_iff.mp this).left) (congrArg (fun x => S.η A * x) (src_id (T.η B))))) (Eq.symm (P.eta_box A B)), Eq.trans (Eq.trans (tgt_mul f (T.η B).id) (Eq.trans (congrArg (fun x => x * (T.η B).id.tgt) (on_iff.mp this).right) (congrArg (fun x => S.η A' * x) (tgt_id (T.η B))))) (Eq.symm (P.eta_box A' B))⟩, ?_⟩
  rw [hf.on.graph_mul_id]
  exact (hb.plusMul hf.ok_src hf.ok_tgt b).map he (hb.reg_mul hf.reg (hd.full b))

omit hd in
private theorem rational_id_mul (a : S.Ok A) (hg : d.Rational B B' g) :
    e.Rational (P.box A B) (P.box A B') ((S.η A).id * g) := by
  have := hg.on
  refine ⟨P.ok a hg.ok_src, P.ok a hg.ok_tgt, by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (S.η A).id g) (Eq.trans (congrArg (fun x => x * g.src) (src_id (S.η A))) (congrArg (fun x => S.η A * x) (on_iff.mp this).left))) (Eq.symm (P.eta_box A B)), Eq.trans (Eq.trans (tgt_mul (S.η A).id g) (Eq.trans (congrArg (fun x => x * g.tgt) (tgt_id (S.η A))) (congrArg (fun x => S.η A * x) (on_iff.mp this).right))) (Eq.symm (P.eta_box A B'))⟩, ?_⟩
  rw [hg.on.graph_id_mul]
  exact (hb.mulPlus a hg.ok_src hg.ok_tgt).map he (hb.reg_mul (hc.full a) hg.reg)

theorem rational (hf : c.Rational A A' f) (hg : d.Rational B B' g) :
    e.Rational (P.box A B) (P.box A' B') (f * g) := by
  have := hf.on
  have := hg.on
  have h := (hb.rational_id_mul hc he hf.ok_tgt hg).comp he
    (hb.rational_mul_id hd he hf hg.ok_src)
  (focus (rewrite [← comp_mul_comp, id_comp, comp_id] at h; rotate_left; exact (on_iff.mp this).left; (expose_names; exact (on_iff.mp this_1).right); (expose_names; exact Eq.trans (on_iff.mp this_1).right (Eq.symm (src_id (S.η A')))); exact Eq.trans (tgt_id (T.η B)) (Eq.symm (on_iff.mp this).left); try with_reducible rfl))
  exact h

theorem pole_le (hf : c.Rational A A' f) (hg : d.Rational B B' g) :
    e.pole (P.box A B) (P.box A' B') (f * g) ≤
      c.pole A A' f * (T.η B).rk + (S.η A').rk * d.pole B B' g := by
  have := hf.on
  have := hg.on
  have h := (hb.rational_id_mul hc he hf.ok_tgt hg).pole_comp he
    (hb.rational_mul_id hd he hf hg.ok_src)
  (focus (rewrite [← comp_mul_comp, id_comp, comp_id, hb.pole_mul_id hc hd hf hg.ok_src, hb.pole_id_mul hc hd hf.ok_tgt hg] at h; rotate_left; exact (on_iff.mp this).left; (expose_names; exact (on_iff.mp this_1).right); (expose_names; exact Eq.trans (on_iff.mp this_1).right (Eq.symm (src_id (S.η A')))); exact Eq.trans (tgt_id (T.η B)) (Eq.symm (on_iff.mp this).left); try with_reducible rfl))
  exact h

theorem integral (hf : c.Integral A A' f) (hg : d.Integral B B' g) :
    e.Integral (P.box A B) (P.box A' B') (f * g) := by
  apply (hb.rational hc hd he hf.toRational hg.toRational).integral_of_nonpos he
  simpa only [hf.pole_eq, hg.pole_eq, zero_mul, mul_zero, add_zero] using
    hb.pole_le hc hd he hf.toRational hg.toRational

theorem isom (hf : c.Isom A A' f) (hg : d.Isom B B' g) :
    e.Isom (P.box A B) (P.box A' B') (f * g) := by
  apply (hb.integral hc hd he hf.toIntegral hg.toIntegral).isom_of_inv he (hf.iso.mul hg.iso)
  rw [hf.iso.inv_mul hg.iso]
  exact hb.integral hc hd he (hf.inv hc).toIntegral (hg.inv hd).toIntegral

theorem change {X Y : G.Ob} (ha : c.Isom A A' X.id) (hb' : d.Isom B B' Y.id) :
    e.Isom (P.box A B) (P.box A' B') (X * Y).id := by
  rw [Tensor.id_mul]
  exact hb.isom hc hd he ha hb'

theorem isom_plusMul (a : S.Ok A) (a' : S.Ok A') (b : T.Ok B) :
    e.Isom (P.box (S.plus A A') B) (R.plus (P.box A B) (P.box A' B))
      ((S.η A).plusMul (S.η A') (T.η B)) :=
  let j := hd.integral_id b
  let m := hb.plusMul a a' b
  ((hb.integral hc hd he (hc.integral_fst a a') j).pair he
      (hb.integral hc hd he (hc.integral_snd a a') j)).isom he m.iso (m.d_eq he).le

theorem isom_mulPlus (a : S.Ok A) (b : T.Ok B) (b' : T.Ok B') :
    e.Isom (P.box A (T.plus B B')) (R.plus (P.box A B) (P.box A B'))
      ((S.η A).mulPlus (T.η B) (T.η B')) :=
  let i := hc.integral_id a
  let m := hb.mulPlus a b b'
  ((hb.integral hc hd he i (hd.integral_fst b b')).pair he
      (hb.integral hc hd he i (hd.integral_snd b b'))).isom he m.iso (m.d_eq he).le

omit hc hd he in
theorem cell {X X₀ Y Y₀ : G.Cut}
    (x₀ : c.Reg A X₀) (x : c.Reg A X) (lx : X₀ ≤ X)
    (y₀ : d.Reg B Y₀) (y : d.Reg B Y) (ly : Y₀ ≤ Y) :
    e.deg (P.box A B) (X * Y) - e.deg (P.box A B) (X₀ * Y ⊔ X * Y₀) =
      (c.deg A X - c.deg A X₀) * (len Y - len Y₀) +
      (len X - len X₀) * (d.deg B Y - d.deg B Y₀) := by
  have h := hb.strips x₀ x lx y₀ y ly
  rw [hb.deg_mul x₀ y₀, hb.deg_mul x₀ y, hb.deg_mul x y₀] at h
  rw [hb.deg_mul x y]
  linear_combination -h
section Stable
variable {ι κ : Type*} [Finite ι] [Finite κ]
  {s : G.Stack ι} {t : G.Stack κ} {a : ι → S.F} {b : κ → T.F}

theorem stable (ha : c.Stable s a A) (ht : d.Stable t b B) :
    e.Stable (s.tensor t) (fun p => P.box (a p.1) (b p.2)) (P.box A B) where
  ok := P.ok ha.ok ht.ok
  total := by simp [ha.total, ht.total, P.eta_box]
  inc p := hb.integral hc hd he (ha.inc p.1) (ht.inc p.2)
  pr p := hb.integral hc hd he (ha.pr p.1) (ht.pr p.2)

theorem stable_tensorRight (ha : c.Stable s a A) (ob : T.Ok B) :
    e.Stable (s.tensorRight (T.η B)) (fun i => P.box (a i) B) (P.box A B) where
  ok := P.ok ha.ok ob
  total := by simp [ha.total, P.eta_box]
  inc i := hb.integral hc hd he (ha.inc i) (hd.integral_id ob)
  pr i := hb.integral hc hd he (ha.pr i) (hd.integral_id ob)

theorem stable_tensorLeft (oa : S.Ok A) (ht : d.Stable t b B) :
    e.Stable (t.tensorLeft (S.η A)) (fun i => P.box A (b i)) (P.box A B) where
  ok := P.ok oa ht.ok
  total := by simp [ht.total, P.eta_box]
  inc i := hb.integral hc hd he (hc.integral_id oa) (ht.inc i)
  pr i := hb.integral hc hd he (hc.integral_id oa) (ht.pr i)
end Stable
variable [G.Reg] [G.Biexact]

omit he in
theorem defect (hf : c.Rational A A' f) (hg : d.Rational B B' g) :
    e.deg (P.box A B) (f*g).ker + e.deg (P.box A' B') (f*g).im - e.d (P.box A B) =
      (c.deg A f.ker + c.deg A' f.im - c.d A) * len g +
      len f * (d.deg B g.ker + d.deg B' g.im - d.d B) := by
  have h := hb.cell (hf.ker hc) (hc.full hf.ok_src) (hc.le (hf.ker hc))
      (hg.ker hd) (hd.full hg.ok_src) (hd.le (hg.ker hd))
  have fLen : len (S.η A).full - len f.ker = len f := sub_eq_of_eq_add
    (hf.on.src ▸ f.len_add_ker.symm)
  have gLen : len (T.η B).full - len g.ker = len g := sub_eq_of_eq_add
    (hg.on.src ▸ g.len_add_ker.symm)
  rw [fLen, gLen] at h
  unfold Chart.d
  rw [ker_mul, hf.on.src, hg.on.src, Ob.cross, P.eta_box, full_mul,
    im_mul, hb.deg_mul (hf.im hc) (hg.im hd), len_im, len_im]
  linear_combination -h

theorem tight (hf : c.Tight A A' f) (hg : d.Tight B B' g) :
    e.Tight (P.box A B) (P.box A' B') (f*g) := by
  refine ⟨hb.integral hc hd he hf.toIntegral hg.toIntegral, ?_⟩
  rw [← Base.sub_eq_zero, hb.defect hc hd hf.toRational hg.toRational,
    hf.deg_ker_im, hg.deg_ker_im, sub_self, sub_self, zero_mul, mul_zero, zero_add]

theorem sliced {s t} (hs : c.Sliced A s A') (ht : d.Sliced B t B') :
    e.Sliced (P.box A B) (s*t) (P.box A' B') :=
  let ⟨_, hi, hp⟩ := hs.tight
  let ⟨_, hj, hq⟩ := ht.tight
  ⟨hs.valid.mul ht.valid, _, hb.tight hc hd he hi hj, hb.tight hc hd he hp hq⟩

omit hc hd in
theorem sliceOK {s t} (hs : c.SliceOK A s) (ht : d.SliceOK B t) :
    e.SliceOK (P.box A B) (s*t) where
  valid := hs.valid.mul ht.valid
  host := by simp [hs.host, ht.host, P.eta_box]
  lo := by
    rw [hs.valid.lo_mul ht.valid]
    exact he.sup (hb.reg_mul hs.lo ht.hi) (hb.reg_mul hs.hi ht.lo)
  hi := by
    rw [Slice.hi_mul]
    exact hb.reg_mul hs.hi ht.hi
end Chart.Boxed
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- Cat.Pullback.Defs.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}

structure IsPullback (f g h k : C.Arr) : Prop where
  left : f.src = g.src
  right : h.tgt = k.tgt
  top : f.tgt = h.src
  bot : g.tgt = k.src
  mono : (f.pair g).Mono
  exact : Exact (f.pair g) ((-h).copair k)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.Pullback.Basic.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.IsPullback
open Arr Ob
variable {C : Sheet} {f g h k : C.Arr} {x y z : C.El}

theorem comm_apply (p : IsPullback f g h k) (x : C.El) : h (f x) = k (g x) := by
  have := congrArg (fun a : C.Arr => a x) p.exact.comp
  (focus (rewrite [comp_apply, pair_apply, copair_zip, neg_apply, zero_apply] at this; rotate_left; exact Eq.trans (src_neg h) (Eq.symm p.top); exact Eq.symm p.bot; exact Eq.trans (tgt_neg h) p.right; exact p.left; try with_reducible rfl))
  exact neg_add_eq_zero.mp this

theorem comm (p : IsPullback f g h k) : (Sheet.Arr.comp h f) = (Sheet.Arr.comp k g) :=
  Arr.ext (by exact Eq.trans (Eq.trans (src_comp h f) p.left) (Eq.symm (src_comp k g))) (by exact Eq.trans (Eq.trans (tgt_comp h f) p.right) (Eq.symm (tgt_comp k g))) (comm_apply p)

theorem lift_el (p : IsPullback f g h k)
    (hx : x ∈ h.src.full) (hy : y ∈ k.src.full) (e : h x = k y) :
    ∃ z ∈ f.src.full, f z = x ∧ g z = y := by
  have : h.src.zip k.src x y ∈ (f.pair g).im := by
    rw [p.exact.eq]
    exact mem_ker.mpr ⟨by exact Cut.wt_mem (zip_memP h.src k.src x y) (Eq.mpr (congrArg (fun x => (HasPlus.plus h.src k.src).full ≤ x.full) (Eq.trans (src_copairP (-h) k) (congrArg (fun x => HasPlus.plus x k.src) (src_neg h)))) (le_refl (HasPlus.plus h.src k.src).full)), by (focus (rewrite [copair_zip, neg_apply, e, neg_add_cancel]; rotate_left; exact Eq.refl (-h).src; exact Eq.refl k.src; exact Eq.trans (tgt_neg h) p.right; try with_reducible rfl))⟩
  obtain ⟨z, hz, hz'⟩ := mem_im.mp this
  (focus (rewrite [pair_apply, p.top, p.bot, zip_eq_iff] at hz'; rotate_left; exact Cut.wt_mem (apply_mem f z) (Eq.mpr (congrArg (fun x => x.full ≤ h.src.full) p.top) (le_refl h.src.full)); exact Cut.wt_mem (apply_mem g z) (Eq.mpr (congrArg (fun x => x.full ≤ k.src.full) p.bot) (le_refl k.src.full)); exact hx; exact hy; exact p.left; try with_reducible rfl))
  exact ⟨z, hz, hz'⟩

theorem inj (p : IsPullback f g h k) (hx : x ∈ f.src.full) (hy : y ∈ f.src.full)
    (m : f x = f y) (n : g x = g y) : x = y :=
  p.mono.inj hx hy (by (focus (rewrite [pair_apply, pair_apply, m, n]; rotate_left; exact p.left; exact p.left; try with_reducible rfl)))

theorem im_pair_le
    (t : f.tgt = h.src) (b : g.tgt = k.src)
    (comm : (Sheet.Arr.comp h f) = (Sheet.Arr.comp k g)) :
    (f.pair g).im ≤ ((-h).copair k).ker := by
  have l : f.src = g.src := by simpa only [src_comp, tgt_comp] using congrArg Arr.src comm
  have r : h.tgt = k.tgt := by simpa only [src_comp, tgt_comp] using congrArg Arr.tgt comm
  rintro _ ⟨z, _, rfl⟩
  have e : h (f z) = k (g z) := congrArg (fun a : C.Arr => a z) comm
  exact mem_ker.mpr ⟨by exact Cut.wt_mem (apply_mem (f.pair g) z) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ ((-h).copair k).src.full) (Eq.trans (tgt_pairP f g) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) t) (congrArg (fun x => HasPlus.plus h.src x) b)))) (congrArg (fun x => (HasPlus.plus h.src k.src).full ≤ x.full) (Eq.trans (src_copairP (-h) k) (congrArg (fun x => HasPlus.plus x k.src) (src_neg h))))) (le_refl (HasPlus.plus h.src k.src).full)), by (focus (rewrite [pair_apply, copair_zip, neg_apply, e, neg_add_cancel]; rotate_left; exact Eq.trans (src_neg h) (Eq.symm t); exact Eq.symm b; exact Eq.trans (tgt_neg h) r; exact l; try with_reducible rfl))⟩

theorem of_lift_el
    (t : f.tgt = h.src) (b : g.tgt = k.src)
    (comm : (Sheet.Arr.comp h f) = (Sheet.Arr.comp k g))
    (mono : (f.pair g).Mono)
    (lift : ∀ ⦃x y : C.El⦄, x ∈ h.src.full → y ∈ k.src.full → h x = k y →
      ∃ z ∈ f.src.full, f z = x ∧ g z = y) :
    IsPullback f g h k := by
  have l : f.src = g.src := by simpa only [src_comp, tgt_comp] using congrArg Arr.src comm
  have r : h.tgt = k.tgt := by simpa only [src_comp, tgt_comp] using congrArg Arr.tgt comm
  refine ⟨l, r, t, b, mono, by exact Eq.trans (Eq.trans (tgt_pairP f g) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) t) (congrArg (fun x => HasPlus.plus h.src x) b))) (Eq.symm (Eq.trans (src_copairP (-h) k) (congrArg (fun x => HasPlus.plus x k.src) (src_neg h)))), le_antisymm (im_pair_le t b comm) ?_⟩
  intro z hz
  obtain ⟨hz, e⟩ := mem_ker.mp hz
  change z ∈ ((Sheet.HasPlus.plus h.src k.src)).full at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip hz
  (focus (rewrite [copair_zip, neg_apply, neg_add_eq_zero] at e; rotate_left; exact Eq.refl (-h).src; exact Eq.refl k.src; exact Eq.trans (tgt_neg h) r; try with_reducible rfl))
  obtain ⟨w, hw, ex, ey⟩ := lift hx hy e
  exact mem_im.mpr ⟨w, hw, by (focus (rewrite [pair_apply, ex, ey, t, b]; rotate_left; exact l; try with_reducible rfl))⟩

theorem ker (p : IsPullback f g h k) : f.ker ⊓ g.ker = ⊥ := by
  rw [← ker_pair p.left]
  exact p.mono

theorem flip (p : IsPullback f g h k) : IsPullback g f k h := by
  apply of_lift_el p.bot p.top p.comm.symm
  · rw [Mono, ker_pair p.left.symm, inf_comm, p.ker]
  · intro x y hx hy e
    obtain ⟨z, hz, ez⟩ := p.lift_el hy hx e.symm
    exact ⟨z, p.left ▸ hz, ez.symm⟩

theorem base_change (p : IsPullback f g h k) (U : C.Cut) :
    h.comap (k.map U) = f.map (g.comap U) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, yu, e⟩ := mem_map'.mp hx.2
    obtain ⟨z, hz, ex, ey⟩ := p.lift_el hx.1 hy e.symm
    exact mem_map.mpr ⟨z, mem_comap.mpr ⟨p.left ▸ hz, ey.symm ▸ yu⟩, ex⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_comap.mpr ⟨by exact Cut.wt_mem (apply_mem f z) (Eq.mpr (congrArg (fun x => x.full ≤ h.src.full) p.top) (le_refl h.src.full)), mem_map.mpr ⟨_, hz.2, (p.comm_apply z).symm⟩⟩

theorem comap_im (p : IsPullback f g h k) : h.comap k.im = f.im := by
  (focus (rewrite [← map_full (f := k) rfl, p.base_change, comap_full, map_full]; rotate_left; exact p.left; exact p.bot; try with_reducible rfl))

theorem map_ker (p : IsPullback f g h k) : f.map g.ker = h.ker := by
  simpa using (p.base_change ⊥).symm

theorem inf_im (p : IsPullback f g h k) : h.im ⊓ k.im = ((Sheet.Arr.comp h f)).im := by
  rw [im_comp, ← p.comap_im, map_comap]

theorem epi (p : IsPullback f g h k) (e : k.Epi) : f.Epi := by
  (focus (rewrite [Epi, ← p.comap_im, e.im, comap_full, p.top]; rotate_left; exact p.right; try with_reducible rfl))

theorem mono_iff (p : IsPullback f g h k) : f.Mono ↔ k.Mono := by
  (focus (rewrite [Mono, Mono, ← p.flip.map_ker, map_eq_bot_iff]; rotate_left; exact le_trans (ker_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ g.src.full) p.left) (le_refl g.src.full)); try with_reducible rfl))
  exact ⟨fun e => by rw [e]; exact bot_le, fun e => (inf_eq_left.mpr e).symm.trans p.ker⟩
variable {a b : C.Arr}

theorem cancel (p : IsPullback f g h k)
    (ta : a.tgt = f.src) (tb : b.tgt = f.src)
    (e : (Sheet.Arr.comp f a) = (Sheet.Arr.comp f b)) (e' : (Sheet.Arr.comp g a) = (Sheet.Arr.comp g b)) : a = b :=
  p.mono.cancel ta tb (by (focus (rewrite [pair_comp, pair_comp, e, e']; rotate_left; exact p.left; exact p.left; try with_reducible rfl)))

theorem lift (p : IsPullback f g h k)
    (t : a.tgt = h.src) (u : b.tgt = k.src)
    (comm : (Sheet.Arr.comp h a) = (Sheet.Arr.comp k b)) :
    ∃ c, ((Sheet.Arr.On c a.src f.src)) ∧ (Sheet.Arr.comp f c) = a ∧ (Sheet.Arr.comp g c) = b := by
  have e : (a.pair b).im ≤ (f.pair g).im := by
    rw [p.exact.eq]
    exact im_pair_le t u comm
  obtain ⟨c, tc, ec⟩ := (exists_comp_eq_iff p.mono (by exact Eq.trans (Eq.trans (tgt_pairP a b) (Eq.trans (congrArg (fun x => HasPlus.plus x b.tgt) t) (congrArg (fun x => HasPlus.plus h.src x) u))) (Eq.symm (Eq.trans (tgt_pairP f g) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) p.top) (congrArg (fun x => HasPlus.plus h.src x) p.bot)))))).mpr e
  have : a.src = b.src := by simpa only [src_comp] using congrArg Arr.src comm
  refine ⟨c, tc, ?_, ?_⟩
  · (focus (rewrite [← fst_comp_pairP t u, ← ec, ← comp_assoc, fst_comp_pairP]; rotate_left; exact p.top; exact p.bot; try with_reducible rfl))
  · (focus (rewrite [← snd_comp_pair t u, ← ec, ← comp_assoc, snd_comp_pair]; rotate_left; exact p.top; exact p.bot; exact p.left; exact this; try with_reducible rfl))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.IsPullback
end
end

-- C03.Envelope.Frame.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope
open Sheet Sheet.Arr Sheet.Ob
variable {G : Sheet} {S : Shell G}

structure FrameModel [G.Tensor] (c : Chart S ℝ) (P : S.Box S S) (I : S.F)
    {B : Sheet} [B.Tensor] (Q : B.Map G) where
  frame : B.Ob → S.F
  ok (X) : S.Ok (frame X)
  onto {A} : S.Ok A → ∃ X, frame X = A
  eta (X) : S.η (frame X) = Q.ob X
  plus (X Y) : frame ((Sheet.HasPlus.plus X Y)) = S.plus (frame X) (frame Y)
  one : frame 1 = I
  mul (X Y) : c.Isom (P.box (frame X) (frame Y)) (frame (X * Y)) (Q.ob (X * Y)).id
  integral (f : B.Arr) : c.Integral (frame f.src) (frame f.tgt) (Q.arr f)
  lift {X Y g} : c.Integral (frame X) (frame Y) g → ∃ f, ((Sheet.Arr.On f X Y)) ∧ Q.arr f = g
  epi {f : B.Arr} : c.Tight (frame f.src) (frame f.tgt) (Q.arr f) →
    (Q.arr f).Epi → f.Epi
  cover {f : B.Arr} : f.Epi → c.Tight (frame f.src) (frame f.tgt) (Q.arr f)
  exact {i f : B.Arr} : c.Tight (frame i.src) (frame i.tgt) (Q.arr i) → (Q.arr i).Mono →
    i.tgt = f.src → Exact (Q.arr i) (Q.arr f) → Exact i f
namespace FrameModel
variable {c : Chart S ℝ}
section Covers
variable [G.Ab] {q : S.Shapes} (hc : c.Law) (fq : c.Full q)
  {A B C : S.F} {f e : G.Arr}
include hc fq

private theorem kernel (a : c.Integral A B f) :
    ∃ K i, c.Tight K A i ∧ i.Mono ∧ Exact i f :=
  ⟨_, _, fq.incl (a.ker hc), mono_incl ..,
    (tgt_incl ..).trans a.on.src.symm, im_incl (hc.le (a.ker hc))⟩

private theorem factor (a : c.Integral A B f) :
    ∃ D p i, c.Tight A D p ∧ p.Epi ∧ c.Integral D B i ∧ i.Mono ∧ (Sheet.Arr.comp i p) = f := by
  let p := (S.η A).proj f.ker
  have k : p.ker = f.ker := ker_proj (hc.le (a.ker hc))
  have b := fq.proj (a.ker hc)
  have v : p.Epi := epi_proj ..
  have s : f.src = p.src := a.on.src.trans b.on.src.symm
  have r := outOf_comp v s k.le
  refine ⟨_, p, _, b, v, ?_, mono_outOf v s k.symm, r⟩
  exact (b.integral_pre hc v ((src_outOf ..).trans b.on.tgt)).mp (r.symm ▸ a)

private theorem base_change (b : c.Tight A B e) (v : e.Epi) (a : c.Integral C B f) :
    ∃ D p r, c.Tight D C p ∧ p.Epi ∧ c.Integral D A r ∧ (Sheet.Arr.comp f p) = (Sheet.Arr.comp e r) := by
  have fa := a.on
  have eb := b.on
  let d := (-f).copair e
  have g : c.Integral (S.plus C A) B d := (a.neg hc).copair hc b.toIntegral
  have w : d.Epi := v.copair_right (by exact Eq.trans (Eq.trans (tgt_neg f) (on_iff.mp fa).right) (Eq.symm (on_iff.mp eb).right))
  obtain ⟨D,i,h,m,x⟩ := kernel hc fq g
  have it : i.tgt = (Sheet.HasPlus.plus (S.η C) (S.η A)) := h.on.tgt.trans (S.eta_plus ..)
  let p := (Sheet.Arr.comp ((S.η C).fst (S.η A)) i)
  let r := (Sheet.Arr.comp ((S.η C).snd (S.η A)) i)
  have u : IsPullback p r f e := by
    unfold p r
    refine ⟨by exact Eq.trans (src_comp ((S.η C).fst (S.η A)) i) (Eq.symm (src_comp ((S.η C).snd (S.η A)) i)), by exact Eq.trans (on_iff.mp fa).right (Eq.symm (on_iff.mp eb).right), by exact Eq.trans (Eq.trans (tgt_comp ((S.η C).fst (S.η A)) i) (tgt_fst (S.η C) (S.η A))) (Eq.symm (on_iff.mp fa).left), by exact Eq.trans (Eq.trans (tgt_comp ((S.η C).snd (S.η A)) i) (tgt_snd (S.η C) (S.η A))) (Eq.symm (on_iff.mp eb).left), ?_, ?_⟩
    · rwa [pair_eta it]
    · rwa [pair_eta it]
  have cp : c.Integral D C p := (hc.integral_fst a.ok_src b.ok_src).comp hc h.toIntegral
  have cr : c.Integral D A r := (hc.integral_snd a.ok_src b.ok_src).comp hc h.toIntegral
  refine ⟨D,p,r,cp.tight_epi hc (u.epi v) ?_, u.epi v, cr, u.comm⟩
  have h₁ : c.d C + c.d A ≤ c.d D + c.d B := by
    have z := g.deg_ker_im_ge hc
    rwa [hc.d_plus a.ok_src b.ok_src, ← x.eq, h.deg_im_mono hc m, w.im, g.on.tgt] at z
  have h₂ := cr.deg_map hc (cp.ker hc)
  rw [u.ker, hc.deg_bot h.ok_src, zero_add, u.flip.map_ker, b.deg_ker_epi v] at h₂
  linarith only [h₁, h₂]

private theorem has_zero (a : S.Ok A) : ∃ B, S.Ok B ∧ (S.η B).full = ⊥ := by
  have h := fq.incl (hc.bot a)
  refine ⟨_, h.ok_src, ?_⟩
  rw [← h.on.src, src_incl]
  exact (full_sub_eq_bot bot_le).mpr rfl
end Covers
variable [G.Tensor] {P : S.Box S S} {I : S.F}

private abbrev Words (S : Shell G) := FreeMonoid {A // S.Ok A}

private def ev (P : S.Box S S) (I : S.F) (l : List {A // S.Ok A}) : S.F :=
  match l with
  | [] => I
  | a :: t => t.foldr (fun b f x => P.box x.1 (f b)) (fun x : {A // S.Ok A} => x.1) a

variable [G.Length] [G.Rectangle]
  (hc : c.Law) (m : c.Monoidal P I)
include m

private theorem ok_ev (l) : S.Ok ((ev P I) l) := by
  induction l with
  | nil => exact m.ok
  | cons a t ih =>
    cases t with
    | nil => exact a.2
    | cons => exact P.ok a.2 ih

include hc in
private theorem ev_append (l r) :
    c.Isom (P.box ((ev P I) l) ((ev P I) r)) ((ev P I) (l ++ r)) (S.η ((ev P I) (l ++ r))).id := by
  induction l with
  | nil => exact m.left (ok_ev m r)
  | cons a t ih =>
    cases t with
    | nil =>
      cases r with
      | nil => exact m.right a.2
      | cons => exact hc.isom_id (P.ok (ok_ev m [a]) (ok_ev m _))
    | cons b s =>
      have h := m.change hc hc hc (hc.isom_id a.2) ih
      have g := m.assoc a.2 (ok_ev m (b :: s)) (ok_ev m r)
      change c.Isom _ _ (S.η (P.box a.1 ((ev P I) (b :: s ++ r)))).id
      rw [P.eta_box]
      exact h.change_src hc (g.symm hc)

private abbrev letter {A : S.F} (a : S.Ok A) : Words S := FreeMonoid.ofList [⟨A,a⟩]
variable [G.Ab] {q : S.Shapes} (fq : c.Full q)
include hc fq

private abbrev livery (hc : c.Law) (m : c.Monoidal P I) (fq : c.Full q) : Livery G where
  Obj := Words S
  η l := S.η ((ev P I) (FreeMonoid.toList l))
  plus l r := letter (S.ok_plus (ok_ev m (FreeMonoid.toList l)) (ok_ev m (FreeMonoid.toList r)))
  Adm l r := c.Integral ((ev P I) (FreeMonoid.toList l)) ((ev P I) (FreeMonoid.toList r))
  Tight l r := c.Tight ((ev P I) (FreeMonoid.toList l)) ((ev P I) (FreeMonoid.toList r))
  eta_plus l r := S.eta_plus ((ev P I) (FreeMonoid.toList l)) ((ev P I) (FreeMonoid.toList r))
  has_zero := by
    obtain ⟨A,a,z⟩ := has_zero hc fq m.ok
    exact ⟨letter a, z⟩
  on h := h.on
  id l := hc.integral_id (ok_ev m (FreeMonoid.toList l))
  comp h k := h.comp hc k
  zero l r := hc.integral_zero (ok_ev m (FreeMonoid.toList l)) (ok_ev m (FreeMonoid.toList r))
  neg h := h.neg hc
  add h k := h.add hc k
  inl l r := hc.integral_inl (ok_ev m (FreeMonoid.toList l)) (ok_ev m (FreeMonoid.toList r))
  inr l r := hc.integral_inr (ok_ev m (FreeMonoid.toList l)) (ok_ev m (FreeMonoid.toList r))
  fst l r := hc.integral_fst (ok_ev m (FreeMonoid.toList l)) (ok_ev m (FreeMonoid.toList r))
  snd l r := hc.integral_snd (ok_ev m (FreeMonoid.toList l)) (ok_ev m (FreeMonoid.toList r))
  adm h := h.toIntegral
  drop_mono h u t := (h.integral_post hc u t.tgt).mp
  drop_epi h v t := (h.integral_pre hc v t.src).mp
  kernel a := by
    obtain ⟨_, i, h, u⟩ := kernel hc fq a
    exact ⟨letter h.ok_src, i, h, u⟩
  factor a := by
    obtain ⟨_, p, i, h, u⟩ := factor hc fq a
    exact ⟨letter h.ok_tgt, p, i, h, u⟩
  base_change b v a := by
    obtain ⟨_, p, r, h, u⟩ := base_change hc fq b v a
    exact ⟨letter h.ok_src, p, r, h, u⟩
  comp_cover h _ b i k := (b.isom_of_inv hc i k).comp_mono hc i.mono h
variable [G.Biexact]

private theorem weft : (livery hc m fq).Weft where
  one := m.eta
  mul l r := by
    have e := (ev_append hc m (FreeMonoid.toList l) (FreeMonoid.toList r)).on.src
    rw [src_id, P.eta_box] at e
    exact e
  adm {l l' r r' _ _} a b :=
    ((m.integral hc hc hc a b).change_src hc (ev_append hc m (FreeMonoid.toList l) (FreeMonoid.toList r))).change_tgt hc
      (ev_append hc m (FreeMonoid.toList l') (FreeMonoid.toList r'))
  swap l r :=
    (((m.swap (ok_ev m (FreeMonoid.toList l)) (ok_ev m (FreeMonoid.toList r))).change_src hc
      (ev_append hc m (FreeMonoid.toList l) (FreeMonoid.toList r))).change_tgt hc (ev_append hc m (FreeMonoid.toList r) (FreeMonoid.toList l))).toIntegral
  tight {l l' _} a r :=
    ((m.tight hc hc hc a (hc.isom_id (ok_ev m (FreeMonoid.toList r))).toTight).change_src hc
      (ev_append hc m (FreeMonoid.toList l) (FreeMonoid.toList r))).change_tgt hc (ev_append hc m (FreeMonoid.toList l') (FreeMonoid.toList r))

theorem exists_model [G.StrictZero] :
    ∃ (B : Sheet) (_ : B.Reg) (_ : B.Tensor) (_ : B.Biexact)
      (Q : B.Map G) (_ : Q.PP) (_ : Q.Sym) (_ : Q.Total) (_ : Q.Faithful)
      (_ : Q.StrictAdd) (_ : Q.StrictMul),
      Nonempty (FrameModel c P I Q) := by
  obtain ⟨B, _, _, Q, _, _, k, _, _, _, _, _, s⟩ := (livery hc m fq).realize (weft hc m fq)
  refine ⟨B, inferInstance, inferInstance, inferInstance, Q, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ⟨{
      frame X := (ev P I) (FreeMonoid.toList (k.label X))
      ok X := ok_ev m _
      onto a := by
        obtain ⟨X,e⟩ := k.label.surjective (letter a)
        exact ⟨X, by rw [e]; rfl⟩
      eta := k.eta
      plus X Y := by rw [k.plus]; rfl
      one := by rw [s.one]; rfl
      mul X Y := by
        rw [← k.eta, s.mul]
        exact ev_append hc m (FreeMonoid.toList (k.label X)) (FreeMonoid.toList (k.label Y))
      integral := k.adm
      lift := k.lift
      epi := k.epi
      cover v := (k.cover v).1
      exact := k.exact
    }⟩⟩
end FrameModel
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope
end
end
end

-- C03.Envelope.Port.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope
open Sheet Sheet.Ob Sheet.Arr
variable {B G : Sheet}
section

def SesLaw (d : B.Ob → ℝ) : Prop :=
  ∀ ⦃i p⦄, ShortExact i p → d i.tgt = d i.src + d p.tgt

structure Seaworthy [B.Tensor] [G.Length] (Q : B.Map G) (d : B.Ob → ℝ) : Prop where
  add : SesLaw d
  mul (X Y) : d (X * Y) = (Q.ob X).rk * d Y + d X * (Q.ob Y).rk
  gap {f : B.Arr} : (Q.arr f).Iso → d f.tgt ≤ d f.src → f.Epi
  quot (f : B.Arr) : ∃ p : B.Arr, f.tgt = p.src ∧ p.Epi ∧ Exact (Q.arr f) (Q.arr p)

structure Port (W : Coh) [B.Tensor] (Q : B.Map W.G) [Q.Sym] (d : B.Ob → ℝ) where
  j : B.Map W.C
  [total : j.Total]
  [pp : j.PP]
  [sym : j.Sym]
  [emb : j.Embeds]
  eta (X) : W.η.ob (j.ob X) = Q.ob X
  shadow (f) : W.η.arr (j.arr f) = Q.arr f
  unit : (Sheet.Arr.comp W.η.unit (W.η.arr j.unit)) = Q.unit
  split (X Y) : (Sheet.Arr.comp (W.η.split (j.ob X) (j.ob Y)) (W.η.arr (j.split X Y))) = Q.split X Y
  degree (X) : W.d (j.ob X) = d X
  bundle (X) : W.Bundle (j.ob X)
  spans {A} : W.Bundle A → ∃ X f, ((Sheet.Arr.On f (j.ob X) A)) ∧ f.Iso
instance instPorttotalPort {W : Coh} [B.Tensor] {Q : B.Map W.G} [Q.Sym] {d : B.Ob → ℝ} (z : Port W Q d) : z.j.Total := z.total
instance instPortppPort {W : Coh} [B.Tensor] {Q : B.Map W.G} [Q.Sym] {d : B.Ob → ℝ} (z : Port W Q d) : z.j.PP := z.pp
instance instPortsymPort {W : Coh} [B.Tensor] {Q : B.Map W.G} [Q.Sym] {d : B.Ob → ℝ} (z : Port W Q d) : z.j.Sym := z.sym
instance instPortembPort {W : Coh} [B.Tensor] {Q : B.Map W.G} [Q.Sym] {d : B.Ob → ℝ} (z : Port W Q d) : z.j.Embeds := z.emb
end
namespace SesLaw
variable [B.Reg] {d : B.Ob → ℝ} (h : SesLaw d)
include h

theorem d_zero : d 0 = 0 := by
  have s : ShortExact (0 : B.Ob).id (0 : B.Ob).id :=
    ⟨⟨rfl, by simp⟩, mono_id _, epi_id _⟩
  simpa using (h s).symm

theorem iso (f : B.Arr) (i : f.Iso) :
    d f.src = d f.tgt := by
  have s : ShortExact f (f.tgt.zero 0) :=
    ⟨⟨rfl, by simpa using i.epi.im⟩, i.mono, by simp [Epi]⟩
  simpa [h.d_zero] using (h s).symm

theorem map (f : B.Arr) (U : B.Cut) :
    d (f.tgt.sub (f.map U)) + d (f.src.sub (U ⊓ f.ker)) = d (f.src.sub U) := by
  have le : f.src.id.map (U ⊓ f.ker) ≤ U := by
    rw [map_id]
    exact inf_le_left.trans inf_le_left
  have ses : ShortExact (f.src.id.subMap (U ⊓ f.ker) U) (f.subMap U (f.map U)) := by
    refine ⟨⟨by simp, ?_⟩, f.src.mono_id.subMap le, epi_subMap rfl⟩
    rw [im_subMap le, ker_subMap le_rfl, map_id]
    rw [inf_right_comm, ← im_incl_inf, comap_inf, tgt_id, comap_im]
    exact inf_of_le_right (comap_le_full ..)
  rw [add_comm]; simpa using (h ses).symm

theorem bot (X : B.Ob) : d (X.sub ⊥) = 0 := by
  simpa using h.map X.id ⊥

theorem exact {i p : B.Arr} (s : Exact i p) (m : i.Mono) (W : B.Cut) :
    d (p.tgt.sub (p.map W)) + d (i.src.sub (i.comap W)) =
      d (p.src.sub W) := by
  rw [← h.map i (i.comap W), map_comap, m.ker, inf_bot_eq, h.bot, add_zero,
    s.eq, inf_comm _ W, s.mid, h.map]

theorem valuation (X : B.Ob) (U V : B.Cut) (u : U ≤ X.full) (v : V ≤ X.full) :
    d (X.sub (U ⊓ V)) + d (X.sub (U ⊔ V)) = d (X.sub U) + d (X.sub V) := by
  have s : Exact (X.id.pair X.id) (X.id.copair (-X.id)) := ⟨rfl, X.id.graph_eq_ker⟩
  have m : (X.id.pair X.id).Mono := by simp [Mono, ker_pair]
  have e := h.exact s m (X.box X U V)
  have x := X.shortExact_inr_fstP X
  have f := h.exact x.toExact x.mono (X.box X U V)
  (focus (rewrite [map_copair_box, comap_pair_box, map_neg_arr, map_id, map_id, comap_id, comap_id, inf_eq_left.mpr u, inf_eq_left.mpr v] at e; rotate_left; exact tgt_id X; exact tgt_id X; exact Eq.refl X.id.src; exact src_id X; exact Eq.trans (src_neg X.id) (src_id X); exact Eq.refl X.id.tgt; try with_reducible rfl))
  rw [map_fst_box, comap_inr_box, inf_eq_left.mpr u, inf_eq_left.mpr v] at f
  rw [add_comm]
  exact e.trans f.symm

theorem charge : ∃ q : B.Charge, ∀ X, q.obj X = d X := by
  refine ⟨Charge.ofFiber (fun X U => d (X.sub U)) h.valuation (fun f U _ => h.map f U),
    fun X => ?_⟩
  rw [Charge.ofFiber_obj]
  simpa only [src_incl, tgt_incl] using h.iso _ X.iso_incl_full
end SesLaw
variable {D : Sheet}
section Generators
variable [B.Reg] (j : B.Map D) [j.Total] [j.PP]

theorem lift_cut [j.CutSurj] {X U} (u : U ≤ (j.ob X).full) :
    ∃ f : B.Arr, f.tgt = X ∧ f.Mono ∧ (j.arr f).im = U := by
  obtain ⟨V,v,rfl⟩ := j.cut_surjT u
  exact ⟨X.incl V, by exact tgt_incl X V, by exact mono_incl X V, by rw [← j.cut_imT, im_incl v]⟩

theorem cover [j.CutSurj] [j.Spans] (A) :
    ∃ X p, ((Sheet.Arr.On p (j.ob X) A)) ∧ p.Epi := by
  obtain ⟨Y,_,P,i,p,hi,m,hp,e⟩ := j.presents A
  obtain ⟨f,t,n,x⟩ := lift_cut j (show i.im ≤ (j.ob Y).full by exact le_trans (im_le_full i) (Eq.mpr (congrArg (fun x => x.full ≤ (j.ob Y).full) (on_iff.mp hi).right) (le_refl (j.ob Y).full)))
  exact ⟨f.src, (Sheet.Arr.comp p ((j.arr f).into i)), by exact on_iff.mpr ⟨Eq.trans (src_comp p ((j.arr f).into i)) (Eq.trans (src_into (j.arr f) i) (j.src_arr f)), Eq.trans (tgt_comp p ((j.arr f).into i)) (on_iff.mp hp).right⟩, e.comp (epi_into m (by exact Eq.trans (Eq.trans (j.tgt_arr f) (congrArg (fun x => j.5 x) t)) (Eq.symm (on_iff.mp hi).right)) x) (by exact Eq.trans (Eq.trans (tgt_into (j.arr f) i) (on_iff.mp hi).left) (Eq.symm (on_iff.mp hp).left))⟩

theorem present [j.CutSurj] [j.Spans] (A) :
    ∃ (f : B.Arr) (p : D.Arr), ((Sheet.Arr.On p (j.ob f.tgt) A)) ∧ ShortExact (j.arr f) p := by
  obtain ⟨X,p,hp,e⟩ := cover j A
  obtain ⟨f,rfl,m,k⟩ := lift_cut j (show p.ker ≤ (j.ob X).full by exact le_trans (ker_le_full p) (Eq.mpr (congrArg (fun x => x.full ≤ (j.ob X).full) (on_iff.mp hp).left) (le_refl (j.ob X).full)))
  exact ⟨_, _, hp, ⟨by exact Eq.trans (j.tgt_arr f) (Eq.symm (on_iff.mp hp).left), k⟩, j.mono_arrT m, e⟩
end Generators
variable [B.Tensor]
  [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero] [G.Tag]
  [G.Length] [G.Ranked] [G.ProductLength]

structure Launch (Q : B.Map G) [Q.Sym] (d : B.Ob → ℝ)
    (D : Sheet) [D.Tensor] where
  ready : Seaworthy Q d
  j : B.Map D
  [jt : j.Total]
  [jp : j.PP]
  [js : j.Sym]
  [je : j.Embeds]
  [jc : j.Spans]
  [jf : j.FlatImage]
  η : D.Map G
  [et : η.Total]
  [ep : η.PP]
  [es : η.Sym]
  ob (X) : η.ob (j.ob X) = Q.ob X
  arr (f) : η.arr (j.arr f) = Q.arr f
  sym : η.ExtendsSymAlong j Q
  q : D.Charge
  charge (X) : q.obj (j.ob X) = d X
namespace Launch
variable [B.Reg] {Q : B.Map G} [Q.Total] [Q.PP] [Q.Faithful] [Q.Sym]
  {d : B.Ob → ℝ} [D.Ab] [D.Tensor] [D.RightExact] [D.Rectangle]
  (l : Launch Q d D)
local instance : l.j.Total := l.jt
local instance : l.j.PP := l.jp
local instance : l.j.Sym := l.js
local instance : l.j.Embeds := l.je
local instance : l.j.Spans := l.jc
local instance : l.j.FlatImage := l.jf
local instance : l.η.Total := l.et
local instance : l.η.PP := l.ep
local instance : l.η.Sym := l.es

def Bundle (A : D.Ob) : Prop := ∃ X i, ((Sheet.Arr.On i (l.j.ob X) A)) ∧ i.Iso

theorem generated (X) : l.Bundle (l.j.ob X) :=
  ⟨X, (l.j.ob X).id, by exact on_iff.mpr ⟨src_id (l.j.ob X), tgt_id (l.j.ob X)⟩, by exact iso_id (l.j.ob X)⟩

theorem detects {X U} (u : U ≤ (l.j.ob X).full) (e : l.η.cut U = ⊥) : U = ⊥ := by
  obtain ⟨f,_,_,rfl⟩ := lift_cut l.j u
  have z : f = f.src.zero f.tgt := by
    (focus (rewrite [← Q.arr_injT, Q.arr_zeroT, eq_zero_iff_im]; rotate_left; (expose_names; exact on_iff.mpr ⟨Q.src_arr f, Eq.trans (Eq.trans (Q.tgt_arr f) (congrArg (fun x => Q.5 x) left)) (Eq.symm (congrArg (fun x => Q.5 x) left))⟩); (expose_names; exact par_iff.mpr ⟨Eq.symm (src_zero f.src f.tgt), Eq.trans left (Eq.symm (Eq.trans (tgt_zero f.src f.tgt) left))⟩); try with_reducible rfl))
    rwa [← l.arr, ← l.η.cut_imT]
  rw [z, l.j.arr_zeroT, im_zero]

theorem no_torsion {A U} (a : l.Bundle A) (u : U ≤ A.full) (e : l.η.cut U = ⊥) :
    U = ⊥ := by
  obtain ⟨X,i,hi,s⟩ := a
  have z : i.inv.map U = ⊥ := by
    apply l.detects (X := X) (by exact le_trans (map_le_full i.inv U) (Eq.mpr (congrArg (fun x => x.full ≤ (l.j.ob X).full) (Eq.trans (tgt_inv i) (on_iff.mp hi).left)) (le_refl (l.j.ob X).full)))
    (focus (rewrite [l.η.cut_mapT, e, map_bot]; rotate_left; exact le_trans u (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Eq.trans (src_inv i) (on_iff.mp hi).right)) (le_refl A.full)); try with_reducible rfl))
  rw [← s.inv.mono.comap_map (show U ≤ _ by exact le_trans u (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Eq.trans (src_inv i) (on_iff.mp hi).right)) (le_refl A.full))), z, comap_bot, s.inv.mono.ker]

theorem positive (A) (r : (l.η.ob A).rk = 0) (n : A.full ≠ ⊥) :
    0 < l.q.obj A := by
  obtain ⟨f,p,h,s⟩ := present l.j A
  have add := l.q.shortExact s
  rw [l.j.src_arr, l.j.tgt_arr, h.tgt, l.charge, l.charge] at add
  have g := l.η.shortExact_arrT s
  rw [l.arr] at g
  have e := g.rk_eq
  rw [l.η.tgt_arr, h.tgt, r, add_zero] at e
  by_contra! z
  have v := l.j.epi_arrT (l.ready.gap (g.mono.iso_of_le e.le)
    (by rw [add]; exact add_le_of_nonpos_right z))
  apply n
  rw [← h.tgt, ← s.epi.im, im, ← s.mid, ← v.im, s.eq, map_ker]

theorem torsion_free_quotient (A : D.Ob) :
    ∃ X i, ((Sheet.Arr.On i A (l.j.ob X))) ∧ i.Epi ∧ l.η.cut i.ker = ⊥ := by
  obtain ⟨f,p,h,s⟩ := present l.j A
  obtain ⟨g,t,v,e⟩ := l.ready.quot f
  have z : (Sheet.Arr.comp g f) = f.src.zero g.tgt := by
    (focus (rewrite [← Q.arr_injT, Q.arr_compT, Q.arr_zeroT, e.comp, Q.src_arr, Q.tgt_arr]; rotate_left; exact t; exact par_iff.mpr ⟨Eq.trans (src_comp g f) (Eq.symm (src_zero f.src g.tgt)), Eq.trans (tgt_comp g f) (Eq.symm (tgt_zero f.src g.tgt))⟩; try with_reducible rfl))
  have k : p.ker ≤ (l.j.arr g).ker := by
    (focus (rewrite [← s.eq, ← comp_eq_zero_iff, ← l.j.arr_compT, z, l.j.arr_zeroT, l.j.src_arr, l.j.tgt_arr]; rotate_left; exact t; exact Eq.trans (Eq.trans (l.j.tgt_arr f) (congrArg (fun x => l.j.5 x) t)) (Eq.symm (l.j.src_arr g)); try with_reducible rfl))
  obtain ⟨i, hi, c⟩ := (exists_eq_comp_iff s.epi (by exact Eq.trans (l.j.src_arr g) (Eq.symm (Eq.trans (on_iff.mp h).left (congrArg (fun x => l.j.5 x) t))))).mpr k
  refine ⟨g.tgt, i, by exact on_iff.mpr ⟨Eq.trans (on_iff.mp hi).left (on_iff.mp h).right, Eq.trans (on_iff.mp hi).right (l.j.tgt_arr g)⟩, Epi.of_comp (c.symm ▸ l.j.epi_arrT v), ?_⟩
  have x : (l.η.arr p).comap (l.η.arr i).ker = (l.η.arr p).ker := by
    (focus (rewrite [← ker_comp, ← l.η.arr_compT, c, l.arr, ← e.eq, ← l.arr f]; rotate_left; exact Eq.trans (on_iff.mp h).right (Eq.symm (Eq.trans (on_iff.mp hi).left (on_iff.mp h).right)); exact Eq.trans (Eq.trans (l.η.tgt_arr p) (congrArg (fun x => l.η.5 x) (on_iff.mp h).right)) (Eq.symm (Eq.trans (l.η.src_arr i) (congrArg (fun x => l.η.5 x) (Eq.trans (on_iff.mp hi).left (on_iff.mp h).right)))); try with_reducible rfl))
    exact (l.η.shortExact_arrT s).eq
  rw [l.η.cut_kerT, ← (l.η.epi_arrT s.epi).map_comap (show (l.η.arr i).ker ≤ _ by exact le_trans (ker_le_full (l.η.arr i)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (l.η.arr p).tgt.full) (Eq.trans (l.η.src_arr i) (congrArg (fun x => l.η.5 x) (Eq.trans (on_iff.mp hi).left (on_iff.mp h).right)))) (congrArg (fun x => (l.η.5 A).full ≤ x.full) (Eq.trans (l.η.tgt_arr p) (congrArg (fun x => l.η.5 x) (on_iff.mp h).right)))) (le_refl (l.η.5 A).full))), x, map_ker]

theorem bundle_iff (A) : l.Bundle A ↔ ∀ ⦃U⦄, U ≤ A.full → l.η.cut U = ⊥ → U = ⊥ := by
  refine ⟨fun a _ => l.no_torsion a, fun h => ?_⟩
  obtain ⟨X, i, _, e, z⟩ := l.torsion_free_quotient A
  have s : i.Iso := ⟨h (by (expose_names; exact le_trans (ker_le_full i) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (on_iff.mp left).left) (le_refl A.full)))) z, e⟩
  exact ⟨X, i.inv, by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_inv i) (on_iff.mp left).right, Eq.trans (tgt_inv i) (on_iff.mp left).left⟩), s.inv⟩

theorem torsion (A : D.Ob) :
    ∃ U, U ≤ A.full ∧ l.η.cut U = ⊥ ∧ l.Bundle (A.quot U) := by
  obtain ⟨X, i, _, e, z⟩ := l.torsion_free_quotient A
  exact ⟨i.ker, by (expose_names; exact le_trans (ker_le_full i) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (on_iff.mp left).left) (le_refl A.full))), z, X, (A.proj i.ker).outOf i, by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_outOf (A.proj i.ker) i) (on_iff.mp left).right, Eq.trans (tgt_outOf (A.proj i.ker) i) (tgt_proj A i.ker)⟩),
    iso_outOf (by exact epi_proj A i.ker) e (by (expose_names; exact Eq.trans (src_proj A i.ker) (Eq.symm (on_iff.mp left).left))) (ker_proj (by (expose_names; exact le_trans (ker_le_full i) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (on_iff.mp left).left) (le_refl A.full)))))⟩

theorem bundle_mul {A A'} (a : l.Bundle A) (b : l.Bundle A') :
    l.Bundle (A * A') := by
  obtain ⟨X,i,_,s⟩ := a
  obtain ⟨Y,k,_,t⟩ := b
  exact ⟨X * Y, (Sheet.Arr.comp (i * k) (l.j.split X Y)), by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp (i * k) (l.j.split X Y)) (Map.src_split l.j X Y), Eq.trans (tgt_comp (i * k) (l.j.split X Y)) (Eq.trans (tgt_mul i k) (Eq.trans (congrArg (fun x => x * k.tgt) (on_iff.mp left).right) (congrArg (fun x => A * x) (on_iff.mp left_1).right)))⟩), by (expose_names; exact Iso.comp (Iso.mul s t) (Map.iso_split l.j (Map.dom_all l.j X) (Map.dom_all l.j Y)) (Eq.trans (Map.tgt_split l.j X Y) (Eq.symm (Eq.trans (src_mul i k) (Eq.trans (congrArg (fun x => x * k.src) (on_iff.mp left).left) (congrArg (fun x => l.j.ob X * x) (on_iff.mp left_1).left))))))⟩

theorem flat {A} (a : l.Bundle A) : A.Flat := by
  obtain ⟨X,i,_,s⟩ := a
  exact Map.FlatImage.flat_sub (j := l.j) (l.j.dom_all X) (by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_inv i) (on_iff.mp left).right, Eq.trans (tgt_inv i) (on_iff.mp left).left⟩)) s.inv.mono

theorem mul_gen {A} (a : l.Bundle A) (Y) :
    l.q.obj (A * l.j.ob Y) =
      (l.η.ob A).rk * l.q.obj (l.j.ob Y) + l.q.obj A * (l.η.ob (l.j.ob Y)).rk := by
  obtain ⟨X,i,h,s⟩ := a
  let m := (Sheet.Arr.comp (i * (l.j.ob Y).id) (l.j.split X Y))
  have k : (Sheet.Arr.On m (l.j.ob (X * Y)) (A * l.j.ob Y)) := by unfold m; exact on_iff.mpr ⟨Eq.trans (src_comp (i * (l.j.ob Y).id) (l.j.split X Y)) (Map.src_split l.j X Y), Eq.trans (tgt_comp (i * (l.j.ob Y).id) (l.j.split X Y)) (Eq.trans (tgt_mul i (l.j.ob Y).id) (Eq.trans (congrArg (fun x => x * (l.j.ob Y).id.tgt) (on_iff.mp h).right) (congrArg (fun x => A * x) (tgt_id (l.j.ob Y)))))⟩
  have t : m.Iso := by unfold m; exact Iso.comp (Iso.mul s (iso_id (l.j.ob Y))) (Map.iso_split l.j (Map.dom_all l.j X) (Map.dom_all l.j Y)) (Eq.trans (Map.tgt_split l.j X Y) (Eq.symm (Eq.trans (src_mul i (l.j.ob Y).id) (Eq.trans (congrArg (fun x => x * (l.j.ob Y).id.src) (on_iff.mp h).left) (congrArg (fun x => l.j.ob X * x) (src_id (l.j.ob Y)))))))
  have d1 := l.q.obj_iso s
  have d2 := l.q.obj_iso t
  have r := (l.η.iso_arrT s).rk_eq
  rw [h.src, h.tgt] at d1
  rw [k.src, k.tgt] at d2
  rw [l.η.src_arr, l.η.tgt_arr, h.src, h.tgt] at r
  rw [← d1, ← d2, ← r, l.ob, l.ob, l.charge, l.charge, l.charge]
  exact l.ready.mul X Y

theorem mul {A} (a : l.Bundle A) (Z) :
    l.q.obj (A * Z) = (l.η.ob A).rk * l.q.obj Z + l.q.obj A * (l.η.ob Z).rk := by
  obtain ⟨f,p,h,s⟩ := present l.j Z
  have e := l.q.shortExact s
  have r := (l.η.shortExact_arrT s).rk_eq
  have q := l.q.shortExact ((l.flat a).shortExact_id_mul s)
  rw [l.j.tgt_arr, l.j.src_arr, h.tgt] at e
  rw [l.η.tgt_arr, l.η.src_arr, l.η.tgt_arr, l.j.tgt_arr, l.j.src_arr, h.tgt] at r
  rw [tgt_mul, src_mul, tgt_mul, src_id, tgt_id, l.j.tgt_arr, l.j.src_arr, h.tgt,
    l.mul_gen a, l.mul_gen a, e, r, mul_add, mul_add, add_add_add_comm] at q
  exact add_left_cancel q.symm

def passesOver : Coh.Over G where
  C := D
  η := l.η
  charge := l.q
  Bundle := l.Bundle
  bundle_iff := l.bundle_iff
  pos := l.positive
  torsion := l.torsion
  cover A := by
    obtain ⟨X,p,h,e⟩ := cover l.j A
    exact ⟨p, h.tgt, h.src.symm ▸ l.generated X, e⟩
  one := ⟨1, l.j.unit, by exact on_iff.mpr ⟨Map.src_unit l.j, Map.tgt_unit l.j⟩, by exact Map.iso_unit l.j⟩
  mul := l.bundle_mul
  flat := l.flat
  d_mul := l.mul

def port : Port l.passesOver.coh Q d where
  j := l.j
  total := l.jt
  pp := l.jp
  sym := l.js
  emb := l.je
  eta := l.ob
  shadow := l.arr
  unit := l.sym.unit
  split X Y := l.sym.split X Y (l.j.dom_all _) (l.j.dom_all _)
  degree := l.charge
  bundle := l.generated
  spans b := b
end Launch

def replace {W : Coh} {Q : B.Map W.G} [Q.Sym] {d : B.Ob → ℝ}
    (p : Port W Q d) (r : W.Replacement) : Port r.o.coh Q d where
  j := r.c.comp p.j
  eta X := (r.eta_ob _).trans (p.eta X)
  shadow f := (r.eta_arr _).trans (p.shadow f)
  unit := by
    (focus (rewrite [Map.unit_eq_one, ← id_one, id_comp, Map.comp_unit, Map.arr_compT, r.eta_unit, r.eta_arr, p.unit]; rotate_left; exact Eq.trans (Eq.trans (r.c.tgt_arr p.j.unit) (congrArg (fun x => r.c.5 x) (Map.tgt_unit p.j))) (Eq.symm (Map.src_unit r.c)); exact Eq.trans (r.o.coh.η.tgt_arr (Map.comp r.c p.j).unit) (Eq.trans (congrArg (fun x => r.o.coh.η.5 x) (Map.tgt_unit (Map.comp r.c p.j))) (Map.ob_one r.o.coh.η)); try with_reducible rfl))
  split X Y := by
    (focus (rewrite [Map.split_idT, id_comp, Map.comp_split, Map.arr_compT, r.eta_split, r.eta_arr, p.split]; rotate_left; exact Eq.trans (Eq.trans (r.c.tgt_arr (p.j.split X Y)) (congrArg (fun x => r.c.5 x) (Map.tgt_split p.j X Y))) (Eq.symm (Map.src_split r.c (p.j.ob X) (p.j.ob Y))); exact Eq.trans (Eq.trans (r.o.coh.η.tgt_arr ((Map.comp r.c p.j).split X Y)) (Eq.trans (congrArg (fun x => r.o.coh.η.5 x) (Eq.trans (Map.tgt_split (Map.comp r.c p.j) X Y) (Eq.trans (congrArg (fun x => x * (Map.comp r.c p.j).ob Y) (Map.comp_ob r.c p.j X)) (congrArg (fun x => r.c.ob (p.j.ob X) * x) (Map.comp_ob r.c p.j Y))))) (Map.ob_mul r.o.coh.η (Map.dom_all r.o.coh.η (r.c.ob (p.j.ob X))) (Map.dom_all r.o.coh.η (r.c.ob (p.j.ob Y)))))) (Eq.symm (Eq.trans (congrArg (fun x => r.o.coh.η.5 x * r.o.coh.η.ob ((Map.comp r.c p.j).ob Y)) (Map.comp_ob r.c p.j X)) (congrArg (fun x => r.o.coh.η.5 (r.c.ob (p.j.ob X)) * r.o.coh.η.5 x) (Map.comp_ob r.c p.j Y)))); try with_reducible rfl))
  degree X := (r.d _).trans (p.degree X)
  bundle X := (r.bundle _).mpr (p.bundle X)
  spans {A} b := by
    obtain ⟨l,rfl⟩ := Map.EssSurj.ess_surj (F := r.c) A
    obtain ⟨X,i,h,s⟩ := p.spans ((r.bundle _).mp (b.of_mono l.iso_on l.isIso.mono))
    exact ⟨X, (Sheet.Arr.comp l.iso (r.c.arr i)), by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp l.iso (r.c.arr i)) (Eq.trans (r.c.src_arr i) (congrArg (fun x => r.c.5 x) (on_iff.mp h).left))) (Eq.symm (Map.comp_ob r.c p.j X)), Eq.trans (tgt_comp l.iso (r.c.arr i)) (Map.Link.tgt_iso l)⟩, by exact Iso.comp l.isIso (Map.iso_arr r.c s (Map.dom_all r.c i.src)) (Eq.trans (Eq.trans (r.c.tgt_arr i) (congrArg (fun x => r.c.5 x) (on_iff.mp h).right)) (Eq.symm (Map.Link.src_iso l)))⟩

theorem Seaworthy.port
    [B.Reg] [B.Biexact]
    {Q : B.Map G} [Q.Total] [Q.PP] [Q.Sym] [Q.Faithful]
    {d : B.Ob → ℝ} (h : Seaworthy Q d)
    [AbelTheory] [Coh.Strictifier] :
    ∃ (O : Coh.Over G) (_ : O.coh.Strict), Nonempty (Port O.coh Q d) := by
  let := regRectangle B
  obtain ⟨D, _, _, _, _, j, _, _, _, _, _, _, _, _, _, inj, -⟩ :=
    AbelTheory.tensor B
  obtain ⟨η, _, _, e⟩ := AbelTheory.extend j Q inj.injOn (by intros; (expose_names; exact Map.dom_all Q X))
  obtain ⟨_, s⟩ := AbelTheory.extend_sym e
  obtain ⟨q, qd⟩ := h.add.charge
  obtain ⟨w,v,-⟩ := AbelTheory.charge j q
  let l : Launch Q d D := {
    ready := h
    j := j
    η := η
    ob X := e.ob X (by exact Map.dom_all j X)
    arr f := e.arr f (by exact Map.dom_all j f.src) (by exact Map.dom_all j f.tgt)
    sym := s
    q := w
    charge X := by
      rw [← qd, Charge.obj, ← j.cut_fullT]
      exact v (j.dom_all X) le_rfl
  }
  obtain ⟨r⟩ := Coh.Strictifier.present l.passesOver.coh
  exact ⟨r.o, r.strict, ⟨replace l.port r⟩⟩
section
namespace Port
variable {W : Coh} [W.Strict] {Q : B.Map W.G} [Q.Total] [Q.Sym] {d : B.Ob → ℝ}
  (p : Port W Q d)

theorem one [Q.StrictMul] : p.j.ob 1 = 1 := by
  have e := p.unit
  (focus (rewrite [Q.unit_eq_one, W.η.unit_eq_one, ← id_one, id_comp] at e; rotate_left; exact Eq.trans (W.η.tgt_arr p.j.unit) (Eq.trans (congrArg (fun x => W.η.5 x) (Map.tgt_unit p.j)) (Map.ob_one W.η)); try with_reducible rfl))
  exact (W.isom (p.bundle _) (by exact on_iff.mpr ⟨Map.src_unit p.j, Map.tgt_unit p.j⟩) p.j.iso_unit
    (by rw [p.eta, Q.ob_one]; exact e)).eq

theorem mul [Q.StrictMul] (X Y) :
    p.j.ob (X * Y) = p.j.ob X * p.j.ob Y := by
  have e := p.split X Y
  (focus (rewrite [Q.split_idT, W.η.split_idT, id_comp] at e; rotate_left; exact Eq.trans (W.η.tgt_arr (p.j.split X Y)) (Eq.trans (congrArg (fun x => W.η.5 x) (Map.tgt_split p.j X Y)) (Map.ob_mul W.η (Map.dom_all W.η (p.j.ob X)) (Map.dom_all W.η (p.j.ob Y)))); try with_reducible rfl))
  exact (W.isom (p.bundle _) (by exact on_iff.mpr ⟨Map.src_split p.j X Y, Map.tgt_split p.j X Y⟩) (p.j.iso_splitT X Y)
    (by rw [p.eta, Q.ob_mulT]; exact e)).eq

theorem plus [Q.StrictAdd] (X Y) :
    p.j.ob ((Sheet.HasPlus.plus X Y)) = (Sheet.HasPlus.plus (p.j.ob X) (p.j.ob Y)) := by
  apply Coh.Isom.eq
  apply W.isom (p.bundle _) (by exact on_iff.mpr ⟨Map.src_addator p.j X Y, Map.tgt_addator p.j X Y⟩) (p.j.iso_addatorT X Y)
  (focus (rewrite [Map.addator, W.η.arr_pairT, p.shadow, p.shadow, p.eta, Q.ob_plusT]; rotate_left; exact Eq.trans (Eq.trans (p.j.src_arr (X.fst Y)) (congrArg (fun x => p.j.5 x) (src_fstP X Y))) (Eq.symm (Eq.trans (p.j.src_arr (X.snd Y)) (congrArg (fun x => p.j.5 x) (src_sndP X Y)))); try with_reducible rfl))
  exact Q.addator_eq_idT X Y
end Port
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope
end
end

-- C03.Envelope.Exists.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope
open Sheet Sheet.Ob Sheet.Arr
variable {G B : Sheet} [B.Reg] [B.Tensor]
namespace FrameModel
variable [G.Ab] [G.Tensor] [G.Rectangle] [G.Length]
  {S : Shell G} {c : Chart S ℝ} {P : S.Box S S} {I : S.F} {q : S.Shapes}
  {Q : B.Map G} [Q.Total] [Q.PP] [Q.Faithful]
  (k : FrameModel c P I Q)

private theorem mono {f : B.Arr} (m : (Q.arr f).Mono) : f.Mono := by
  let i := f.src.incl f.ker
  have h : i.im = f.ker := im_incl f.ker_le_full
  have z : i = i.src.zero i.tgt := by
    (focus (rewrite [← Q.arr_injT, Q.arr_zeroT, eq_zero_iff_im, ← Q.cut_imT, h, Q.cut_kerT, m.ker]; rotate_left; exact on_iff.mpr ⟨Eq.trans (Eq.trans (Q.src_arr i) (congrArg (fun x => Q.5 x) (src_incl f.src f.ker))) (Eq.symm (congrArg (fun x => Q.5 x) (src_incl f.src f.ker))), Eq.trans (Eq.trans (Q.tgt_arr i) (congrArg (fun x => Q.5 x) (tgt_incl f.src f.ker))) (Eq.symm (congrArg (fun x => Q.5 x) (tgt_incl f.src f.ker)))⟩; exact par_iff.mpr ⟨Eq.trans (src_incl f.src f.ker) (Eq.symm (Eq.trans (src_zero i.src i.tgt) (src_incl f.src f.ker))), Eq.trans (tgt_incl f.src f.ker) (Eq.symm (Eq.trans (tgt_zero i.src i.tgt) (tgt_incl f.src f.ker)))⟩; try with_reducible rfl))
  rw [Mono, ← h, z, im_zero]

abbrev Tight (f : B.Arr) := c.Tight (k.frame f.src) (k.frame f.tgt) (Q.arr f)

abbrev d (X) := c.d (k.frame X)

theorem tightLift {X Y g} (h : c.Tight (k.frame X) (k.frame Y) g) :
    ∃ f, ((Sheet.Arr.On f X Y)) ∧ Q.arr f = g ∧ k.Tight f := by
  obtain ⟨f,hf,rfl⟩ := k.lift h.toIntegral
  exact ⟨f,hf,rfl,by rwa [Tight, hf.src, hf.tgt]⟩

theorem exact' {i f : B.Arr} (h : k.Tight i) (m : i.Mono) (t : i.tgt = f.src)
    (x : (Q.arr i).im = (Q.arr f).ker) : Exact i f :=
  k.exact h (Q.mono_arrT m) t ⟨by exact Eq.trans (Eq.trans (Q.tgt_arr i) (congrArg (fun x => Q.5 x) t)) (Eq.symm (Q.src_arr f)),x⟩
variable (hc : c.Law)
include hc

theorem iso {f : B.Arr} (s : f.Iso) : k.d f.tgt = k.d f.src :=
  (Chart.Isom.mk (k.cover s.epi) (Q.iso_arrT s)).d_eq hc
variable (fq : c.Full q) {X : B.Ob} {U : G.Cut}
include fq

theorem prefix_cut (r : c.Reg (k.frame X) U) :
    ∃ i : B.Arr, i.tgt = X ∧ i.Mono ∧ k.Tight i ∧
      (Q.arr i).im = U ∧ c.deg (k.frame X) U = k.d i.src := by
  have h := fq.incl r
  obtain ⟨Y,e⟩ := k.onto h.ok_src
  rw [← e] at h
  obtain ⟨i,hi,g,t⟩ := k.tightLift h
  have m : (Q.arr i).Mono := by rw [g]; exact mono_incl ..
  have u : (Q.arr i).im = U := by rw [g]; exact im_incl (hc.le r)
  exact ⟨i,hi.tgt,mono m,t,u,by rw [← u, ← hi.tgt]; exact t.deg_im_mono hc m⟩

theorem suffix_cut (r : c.Reg (k.frame X) U) :
    ∃ p : B.Arr, p.src = X ∧ p.Epi ∧ (Q.arr p).ker = U := by
  have h := fq.proj r
  obtain ⟨Y,e⟩ := k.onto h.ok_tgt
  rw [← e] at h
  obtain ⟨p,hp,g,t⟩ := k.tightLift h
  exact ⟨p,hp.src,k.epi t (by rw [g]; exact epi_proj ..),by rw [g]; exact ker_proj (hc.le r)⟩

theorem seaworthy (m : c.Monoidal P I) : Seaworthy Q k.d where
  add := by
    intro i p s
    have h := k.cover s.epi
    obtain ⟨j,t,n,a,u,d⟩ := k.prefix_cut hc fq (h.ker hc)
    have w := k.iso hc (iso_into s.mono n (s.mid.trans t.symm)
      (s.eq.trans (k.exact' a n t u).eq.symm))
    rw [tgt_into, src_into] at w
    rw [s.mid, ← w, ← d, h.deg_ker_epi (Q.epi_arrT s.epi)]
    exact (sub_add_cancel _ _).symm
  mul X Y := by
    rw [add_comm, d, (k.mul X Y).d_eq hc, m.d_box hc hc (k.ok X) (k.ok Y),
      k.eta, k.eta]
  gap {f} s h := k.epi ((k.integral f).isom hc s h).toTight s.epi
  quot f := by
    obtain ⟨p,t,v,u⟩ := k.suffix_cut hc fq ((k.integral f).im hc)
    exact ⟨p,t.symm,v,by exact Eq.trans (Q.tgt_arr f) (Eq.symm (Eq.trans (Q.src_arr p) (congrArg (fun x => Q.5 x) t))),u.symm⟩
end FrameModel
namespace Port
variable {W : Coh} [W.Strict] {Q : B.Map W.G} [Q.Total] [Q.PP] [Q.Faithful]
    [Q.Sym] [Q.StrictAdd] [Q.StrictMul]
    {S : Shell W.G} {c : Chart S ℝ} {P : S.Box S S} {I : S.F} {q : S.Shapes}
    {k : FrameModel c P I Q} (p : Port W Q k.d)

theorem isom {X Y g} (h : c.Isom (k.frame X) (k.frame Y) g) :
    W.Isom (p.j.ob X) (p.j.ob Y) g := by
  obtain ⟨f,hf,rfl,t⟩ := k.tightLift h.toTight
  have s : f.Iso := ⟨FrameModel.mono h.iso.mono, k.epi t h.iso.epi⟩
  exact W.isom (p.bundle _) (by exact on_iff.mpr ⟨Eq.trans (p.j.src_arr f) (congrArg (fun x => p.j.5 x) (on_iff.mp hf).left), Eq.trans (p.j.tgt_arr f) (congrArg (fun x => p.j.5 x) (on_iff.mp hf).right)⟩) (p.j.iso_arrT s) (p.shadow f)

theorem eq {X Y} {Z : W.G.Ob} (h : c.Isom (k.frame X) (k.frame Y) Z.id) :
    p.j.ob X = p.j.ob Y := by
  have e := p.isom h
  have z := (src_id _).symm.trans e.on.src
  rw [z] at e
  exact e.eq
variable (hc : c.Law) (fq : c.Full q) {X : B.Ob} {U : W.G.Cut}
include hc

theorem back (r : W.Reg (p.j.ob X) U) :
    c.Reg (k.frame X) U := by
  obtain ⟨V,v,rfl⟩ := r.lift
  obtain ⟨i,rfl,_,rfl⟩ := lift_cut p.j v
  rw [W.η.cut_imT, p.shadow]
  exact (k.integral i).im hc
include fq

theorem reg (r : c.Reg (k.frame X) U) :
    W.Reg (p.j.ob X) U ∧ W.deg (p.j.ob X) U = c.deg (k.frame X) U := by
  obtain ⟨f,rfl,_,v⟩ := k.suffix_cut hc fq r
  obtain ⟨i,t,m,a,u,d⟩ := k.prefix_cut hc fq r
  have h := p.j.exact_arrT (k.exact' a m t (u.trans v.symm))
  have sat : W.Saturated (p.j.ob f.src) (p.j.arr i).im := by
    rw [h.eq]
    exact (p.bundle f.tgt).saturated_ker (by exact on_iff.mpr ⟨p.j.src_arr f, p.j.tgt_arr f⟩)
  have e : W.η.cut (p.j.arr i).im = U := by rw [W.η.cut_imT, p.shadow, u]
  constructor
  · exact ⟨⟨p.bundle _, by rw [p.eta, ← k.eta]; exact hc.le r⟩, _, by exact sat.le, e⟩
  · rw [sat.deg_eq e, W.charge.im, W.charge.arr_mono (p.j.mono_arrT m), p.j.src_arr, d]
    exact p.degree _
include p

theorem realize : ∃ r : Realization W c P I, r.Onto := by
  have ex (A) : ∃ Y, S.Ok A → k.frame Y = A := by
    by_cases a : S.Ok A
    · obtain ⟨Y,e⟩ := k.onto a; exact ⟨Y, fun _ => e⟩
    · exact ⟨0, fun b => (a b).elim⟩
  choose s hs using ex
  have cancel (Y) : p.j.ob (s (k.frame Y)) = p.j.ob Y := by
    apply p.eq (Z := S.η (k.frame Y))
    rw [hs _ (k.ok Y)]
    exact hc.isom_id (k.ok Y)
  let r : Realization W c P I := {
    send A := p.j.ob (s A)
    bundle _ := p.bundle _
    eta a := by rw [p.eta, ← k.eta, hs _ a]
    unit := (congrArg (fun A => p.j.ob (s A)) k.one.symm).trans ((cancel _).trans p.one)
    plus a b := by
      rw [← p.plus, ← cancel ((Sheet.HasPlus.plus _ _)), k.plus, hs _ a, hs _ b]
    box {A B} a b := by
      rw [← p.mul]
      apply p.eq (Z := Q.ob (s A * s B))
      have e := k.mul (s A) (s B)
      rw [hs _ a, hs _ b] at e
      rwa [hs _ (P.ok a b)]
    reg a := by
      conv_rhs => rw [← hs _ a]
      exact ⟨p.back hc, fun h => (p.reg hc fq h).1⟩
    deg h := by
      conv_rhs => rw [← hs _ (hc.ok h)]
      exact (p.reg hc fq (by rwa [hs _ (hc.ok h)])).2
  }
  refine ⟨r, fun M b => ?_⟩
  obtain ⟨Y,f,hf,t⟩ := p.spans b
  have e : W.Isom (r.send (k.frame Y)) M (W.η.arr f) := by
    have h : r.send (k.frame Y) = p.j.ob Y := cancel Y
    rw [h]
    exact W.isom (p.bundle _) hf t rfl
  have s' := e.on.src.trans (r.eta (k.ok Y))
  exact ⟨_, (fq.move (k.ok Y) s' e.iso).ok_tgt,
    (r.move fq (k.ok Y) s' e.iso).trans e.transport_eq⟩
end Port

theorem realize_onto [AbelTheory] [Coh.Strictifier]
    [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero] [G.Tag]
    [G.Length] [G.Ranked] [G.ProductLength]
    {S : Shell G} {c : Chart S ℝ} {P : S.Box S S} {I : S.F} {q : S.Shapes}
    (hc : c.Law) (m : c.Monoidal P I) (fq : c.Full q) :
    ∃ (O : Coh.Over G) (_ : O.coh.Strict),
      (G.Complete → c.Closed → O.coh.Metric) ∧
      ∃ r : Realization O.coh c P I, r.Onto := by
  obtain ⟨D, _, _, _, Q, _, _, _, _, _, _, ⟨k⟩⟩ := FrameModel.exists_model hc m fq
  obtain ⟨O, _, ⟨p⟩⟩ := (k.seaworthy hc fq m).port
  obtain ⟨r, h⟩ := p.realize hc fq
  exact ⟨O, inferInstance, r.metric h, r, h⟩
open Chart.FreeTheory

theorem restrict [Chart.FreeTheory]
    {W : Coh} [W.Strict] {S : Shell W.G} {c : Chart S ℝ}
    {P : S.Box S S} {I : S.F} {f : P.FreeOK c.Reg c.Reg c.Reg} (hc : c.Law)
    (r : Realization W c.free (P.free f) (S.embed I)) (h : r.Onto) :
    ∃ t : Realization W c P I, t.Spans := by
  have ok {A} := (embed_ok hc (A := A)).mp
  let t : Realization W c P I := {
    send A := r.send (S.embed A)
    bundle a := r.bundle (ok a)
    eta a := r.eta (ok a)
    plus a b := by rw [S.embed_plus]; exact r.plus (ok a) (ok b)
    box a b := by rw [P.embed_box]; exact r.box (ok a) (ok b)
    unit := r.unit
    reg a := (r.reg (ok a)).trans ((embed_same hc _).iff _)
    deg w := by
      have u := ((embed_same hc _).iff _).mpr w
      exact (r.deg u).trans ((embed_same hc _).eq u)
  }
  refine ⟨t, fun M b => ?_⟩
  obtain ⟨A,a,rfl⟩ := h b
  obtain ⟨v,K,i,p⟩ := sliced hc a
  exact ⟨A.base, (embed_ok hc).mpr i.ok_tgt, r.send K, _, _,
    r.bundle i.ok_src, W.lift_on ..,
    (r.integral i.toIntegral).mono_lift.mpr v.mono, r.saturated i,
    W.lift_on .., r.epi_lift p v.epi⟩
section

theorem available [AbelTheory] [Coh.Strictifier] [Chart.FreeTheory] : Available where
  realize_onto := realize_onto
  realize hc m := by
    obtain ⟨O, _, build, r, h⟩ :=
      realize_onto (law hc) (monoidal hc m (freeOK hc hc hc m.toBoxed)) (full hc)
    exact ⟨O, inferInstance, fun g e => build g (closed hc e), restrict hc r h⟩
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope
end
end
