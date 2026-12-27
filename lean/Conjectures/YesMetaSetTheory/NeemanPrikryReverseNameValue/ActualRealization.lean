import YesMetaZFC.Model.Forcing.Names.ActualValuation
import YesMetaZFC.Model.Forcing.Ground.Ordinals

/-! # 在含原接受集的对象模型中实现名称商

对原名字支撑作接受边递归。对原泛型扩张的成员关系归纳，证明同一商类的
各个原名字取得同一集合。这样得到成员满覆盖的实际映射，并且规范名沿原地模型图。
-/

namespace YesMetaZFC.Model.Forcing.Internal

open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable {B R b : M.Domain} {G : M.Domain → Prop}

private noncomputable def Nv_realizes_d (e : M.Domain → N.Domain) (H : N.Domain)
    (x : Name_quot_l M B R b G) (y : N.Domain) : Prop :=
  ∃ τ S, Supp_d M B S ∧ M.mem τ S ∧ Qval_d M B R b G τ x ∧ Nv_value_d H (e S) (e τ) y

variable (Z : M.Models ZF) (W : N.Models ZF)
variable (O : Cond_order_d M B R b) (generic : Generic_d M B R b G)
variable (e : M.Domain → N.Domain) (inj : Function.Injective e)
variable (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
variable {H : N.Domain} (hits : ∀ p, G p ↔ N.mem (e p) H) (bounded : N.MemberSubset H (e B))

include Z W O generic inj full hits bounded in
private theorem nv_realizes_children_l {x : Name_quot_l M B R b G} {v : N.Domain}
    (realizes : Nv_realizes_d e H x v) :
    (∀ y, N.mem y v → ∃ w, w ∈ x ∧ Nv_realizes_d e H w y) ∧
    (∀ w, w ∈ x → ∃ y, N.mem y v ∧ Nv_realizes_d e H w y) := by
  obtain ⟨τ, S, supp, τS, nv, _, A, V, F, edges, eval, row⟩ := realizes
  have mem {a c} : N.mem (e a) (e c) ↔ M.mem a c := image_member_l e inj full
  have pair := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) W.1
  have children := (eval.graph_l.2 _ _ row).2.2
  constructor
  · intro y hy
    obtain ⟨s, sS, st, sy⟩ := (children y).mp hy
    obtain ⟨t, tS, rfl⟩ := (full S s).mp sS
    obtain ⟨_, _, p, pH, tp⟩ := (edges.read _ _).mp st
    obtain ⟨q, _, rfl⟩ := (full B p).mp (bounded p pH)
    have tq := (pair t q τ).mpr tp
    obtain ⟨w, tw⟩ := name_value_l (R := R) (z := b) (U := G) ⟨S, tS, supp⟩
    refine ⟨w, (qval_mem_l O Z generic nv).mpr ⟨t, q, tq, (hits q).mpr pH, tw⟩, ?_⟩
    exact ⟨t, S, supp, tS, tw, mem.mpr tS, A, V, F, edges, eval, sy⟩
  · intro w wx
    obtain ⟨t, q, tq, qG, tw⟩ := (qval_mem_l O Z generic nv).mp wx
    have tS := (supp_entry_l M supp τS tq).1
    have st : Rd_entry_d (e t) (e τ) A :=
      (edges.read _ _).mpr ⟨mem.mpr tS, mem.mpr τS, e q, (hits q).mp qG, (pair t q τ).mp tq⟩
    obtain ⟨y, _, ty⟩ := eval.function.2.1 (e t) (mem.mpr tS)
    exact ⟨y, (children y).mpr ⟨e t, mem.mpr tS, st, ty⟩,
      t, S, supp, tS, tw, mem.mpr tS, A, V, F, edges, eval, ty⟩

include Z W O generic inj full hits bounded in
/-- 给定扩张内部的原接受集，实际构造整个名称商的满成员嵌入。
    所有兼容的支撑递归均读到该嵌入的值。 -/
theoremₛ nv_extension_realization_l (wf : WellFounded M.mem) :
    let E := extension_l M Z B R b G
    ∃ j : E.Domain → N.Domain,
      Function.Injective j ∧
      (∀ x y, N.mem y (j x) ↔ ∃ a, E.mem a x ∧ j a = y) ∧
      (∀ a x, Gval_d M B R b G a x → j x = e a) ∧
      ∀ τ x, Qval_d M B R b G τ x →
        ∃ S, Supp_d M B S ∧ M.mem τ S ∧ Nv_value_d H (e S) (e τ) (j x) := by
  let E := extension_l M Z B R b G
  let ZE := preserves_zf_l O Z generic
  obtain ⟨p, pG⟩ := generic.inhabited
  obtain ⟨d, checks, groundFull, groundInj⟩ := check_map_l O Z generic pG
  have wfe : WellFounded E.mem :=
    extension_wellFounded_l O Z generic (generic.proper p pG).1 d checks groundFull groundInj wf
  have total (x : E.Domain) : ∃ v, Nv_realizes_d e H x v := by
    obtain ⟨τ, ⟨S, τS, supp⟩, value⟩ := value_name_l x
    have τImage := (image_member_l e inj full).mpr τS
    obtain ⟨A, V, F, edges, eval⟩ := nv_eval_exists_l W H (e S)
    obtain ⟨v, _, row⟩ := eval.function.2.1 (e τ) τImage
    exact ⟨v, τ, S, supp, τS, value, τImage, A, V, F, edges, eval, row⟩
  have children {x : E.Domain} {v : N.Domain} (hv : Nv_realizes_d e H x v) :=
    nv_realizes_children_l Z W O generic e inj full hits bounded hv
  have unique (x : E.Domain) : ∀ y v, Nv_realizes_d e H x y → Nv_realizes_d e H x v → y = v := by
    induction x using wfe.induction with
    | h x ih =>
      intro y v hy hv
      apply W.1.eq_of_same_members y v
      intro t
      constructor
      · intro ty
        obtain ⟨a, ax, at'⟩ := (children hy).1 t ty
        obtain ⟨s, sv, as'⟩ := (children hv).2 a ax
        exact (ih a ax s t as' at') ▸ sv
      · intro tv
        obtain ⟨a, ax, at'⟩ := (children hv).1 t tv
        obtain ⟨s, sy, as'⟩ := (children hy).2 a ax
        exact (ih a ax s t as' at') ▸ sy
  obtain ⟨j, val⟩ := Classical.axiomOfChoice total
  have jFull (x : E.Domain) (y : N.Domain) : N.mem y (j x) ↔ ∃ a, E.mem a x ∧ j a = y := by
    constructor
    · intro hy
      obtain ⟨a, ax, av⟩ := (children (val x)).1 y hy
      exact ⟨a, ax, unique a (j a) y (val a) av⟩
    · rintro ⟨a, ax, rfl⟩
      obtain ⟨s, sx, av⟩ := (children (val x)).2 a ax
      exact (unique a s (j a) av (val a)) ▸ sx
  have jInj (x : E.Domain) : ∀ y, j x = j y → x = y := by
    induction x using wfe.induction with
    | h x ih =>
      intro y same
      apply ZE.1.eq_of_same_members x y
      intro a
      constructor
      · intro ax
        have h := (jFull x (j a)).mpr ⟨a, ax, rfl⟩
        obtain ⟨c, cy, ca⟩ := (jFull y (j a)).mp (same ▸ h)
        exact (ih a ax c ca.symm).symm ▸ cy
      · intro ay
        have h := (jFull y (j a)).mpr ⟨a, ay, rfl⟩
        obtain ⟨c, cx, ca⟩ := (jFull x (j a)).mp (same.symm ▸ h)
        exact (ih c cx a ca) ▸ cx
  have ground (a : M.Domain) : j (d a) = e a := by
    induction a using wf.induction with
    | h a ih =>
      apply W.1.eq_of_same_members (j (d a)) (e a)
      intro y
      refine (jFull (d a) y).trans ((full a y).trans ?_).symm
      constructor
      · rintro ⟨c, ca, eq⟩
        exact ⟨d c, (groundFull a (d c)).mpr ⟨c, ca, rfl⟩, (ih c ca).trans eq⟩
      · rintro ⟨x, xa, eq⟩
        obtain ⟨c, ca, rfl⟩ := (groundFull a x).mp xa
        exact ⟨c, ca, (ih c ca).symm.trans eq⟩
  refine ⟨j, fun _ _ h => jInj _ _ h, jFull, ?_, ?_⟩
  · intro a x hx
    have eq := (gval_check_map_l O Z generic pG d checks a x).mp hx
    exact eq ▸ ground a
  · intro τ x tx
    obtain ⟨S, τS, supp⟩ := qval_name_l tx
    exact ⟨S, supp, τS,
      (nv_value_image_l Z W O generic e inj full j jFull supp τS hits bounded (wf.apply τ) tx (j x)).mpr rfl⟩

end YesMetaZFC.Model.Forcing.Internal
