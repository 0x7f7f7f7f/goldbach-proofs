import Conjectures.Bsd.PortNeutralUnitary.A48

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.BSD.RADCOM.Split
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Coh.Linear.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Coh.Tower
open Conjectures.Bsd.SeedC03.Coh.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Sheet.Ob
variable (W : Coh) {K L : Type*} [Field K] [Field L]

variable (K) in
abbrev linearOfC [W.C.Linear K] [W.C.Compatible K] : W.Linear K where
  g := W.η.pushLinear K
  g_compatible := W.η.compatible_push K
  η_linear := W.η.linear_push K

abbrev linearOfUnit (s : K →+* W.C.UnitEnd) : W.Linear K :=
  let := W.C.linearOfUnit s
  let := W.C.compatible_linearOfUnit s
  W.linearOfC K

theorem sca_linearOfUnit_one (s : K →+* W.C.UnitEnd) (a : K) :
    letI := W.linearOfUnit s
    (1 : W.C.Ob).sca a = (s a).arr :=
  W.C.sca_linearOfUnit_one s a
variable [W.Strict]

theorem eta_mapUnit_injective : Function.Injective W.η.mapUnit := by
  intro f g h
  apply Hom.ext
  apply W.bundle_one.ext f.on g.on
  simpa only [W.η.arr_mapUnit_strict] using congrArg Hom.arr h

theorem exists_integral_scalar [W.G.Linear K]
    (h : ∀ a : K, W.Integral 1 1 ((1 : W.G.Ob).sca a)) :
    ∃ s : K →+* W.C.UnitEnd,
      ∀ a, W.η.mapUnit (s a) = algebraMap K W.G.UnitEnd a := by
  let s (a : K) : W.C.UnitEnd :=
    ⟨W.lift 1 1 ((1 : W.G.Ob).sca a), W.lift_on ..⟩
  have hs (a) : W.η.mapUnit (s a) = algebraMap K W.G.UnitEnd a := by
    apply Hom.ext
    rw [W.η.arr_mapUnit_strict]
    exact (h a).eta_lift
  let s' : K →+* W.C.UnitEnd := {
    toFun := s
    map_zero' := W.eta_mapUnit_injective (by rw [hs, map_zero, map_zero])
    map_one' := W.eta_mapUnit_injective (by rw [hs, map_one, map_one])
    map_add' x y := W.eta_mapUnit_injective (by rw [hs, map_add, map_add, hs, hs])
    map_mul' x y := W.eta_mapUnit_injective (by rw [hs, map_mul, map_mul, hs, hs]) }
  exact ⟨s', hs⟩

abbrev linearOfG [W.G.Linear K] [W.G.Compatible K]
    (h : ∀ a : K, W.Integral 1 1 ((1 : W.G.Ob).sca a)) :
    W.Linear K :=
  let s := (W.exists_integral_scalar h).choose
  let := W.C.linearOfUnit s
  let := W.C.compatible_linearOfUnit s
  { η_linear := W.η.linear_iff_unit.mpr fun a => by
      have ha : algebraMap K W.C.UnitEnd a = s a :=
        Hom.ext (W.C.sca_linearOfUnit_one s a)
      rw [ha]
      exact (W.exists_integral_scalar h).choose_spec a }

theorem integral_sca_one [W.Linear K] (a : K) :
    W.Integral 1 1 ((1 : W.G.Ob).sca a) :=
  W.integral W.bundle_one W.bundle_one (by exact Arr.on_iff.mpr ⟨src_sca 1 a, tgt_sca 1 a⟩) (W.η.arr_sca_one a)
variable {W}

omit [W.Strict] in
theorem integral_sca [W.Linear K] {A : W.C.Ob} (h : W.Bundle A) (a : K) :
    W.Integral A A ((W.η.ob A).sca a) :=
  W.integral h h (by exact Arr.on_iff.mpr ⟨src_sca A a, tgt_sca A a⟩) (W.η.arr_scaT _ _)

omit [W.Strict] in
theorem Integral.smul [W.Linear K] {A B f} (h : W.Integral A B f)
    (a : K) : W.Integral A B (a • f) := by
  refine W.integral h.left h.right (i := a • W.lift A B f) (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_smul a (W.lift A B f)) (src_lift W A B f), Eq.trans (Arr.tgt_smul a (W.lift A B f)) (tgt_lift W A B f)⟩) ?_
  rw [W.η.arr_smulT, h.eta_lift]

omit [W.Strict] in
theorem Integral.lift_smul [W.Linear K] {A B f} (h : W.Integral A B f)
    (a : K) : W.lift A B (a • f) = a • W.lift A B f :=
  W.lift_eq h.left h.right (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_smul a (W.lift A B f)) (src_lift W A B f), Eq.trans (Arr.tgt_smul a (W.lift A B f)) (tgt_lift W A B f)⟩) (by rw [W.η.arr_smulT, h.eta_lift])
namespace Tower
variable [Algebra K L] [W.Linear K] [W.Linear L]

theorem of_c (h : W.C.Tower K L) : W.Tower K L where
  c := h
  g := .of_unit fun a => by
    rw [← W.η.arr_sca_one, h.sca, W.η.arr_sca_one]

theorem of_g (h : W.G.Tower K L) : W.Tower K L where
  c := .of_unit fun a => by
    apply W.bundle_one.ext (A := 1) (by exact Arr.on_iff.mpr ⟨src_sca 1 ((algebraMap K L) a), tgt_sca 1 ((algebraMap K L) a)⟩) (by exact Arr.on_iff.mpr ⟨src_sca 1 a, tgt_sca 1 a⟩)
    rw [W.η.arr_sca_one, W.η.arr_sca_one, h.sca]
  g := h
end Tower
namespace Map
variable {U V : Coh} [U.Strict] [V.Strict]
variable [W.Linear K] (F : W.Map V)
section
variable [U.Linear K] [V.Linear K]

theorem linear_of_g (h : F.g.Linear K) : F.Linear K where
  g := h
  c := F.c.linear_iff_unit_strict.mpr fun a => by
    apply V.bundle_one.ext (A := 1) (by exact Arr.on_iff.mpr ⟨Eq.trans (F.c.src_arr (sca 1 a)) (Eq.trans (congrArg (fun x => F.c.5 x) (src_sca 1 a)) (Map.ob_one F.c)), Eq.trans (F.c.tgt_arr (sca 1 a)) (Eq.trans (congrArg (fun x => F.c.5 x) (tgt_sca 1 a)) (Map.ob_one F.c))⟩) (by exact Arr.on_iff.mpr ⟨src_sca 1 a, tgt_sca 1 a⟩)
    rw [F.eta_arr, W.η.arr_sca_one, V.η.arr_sca_one, F.g.arr_sca_one]

theorem linear_of_c (h : F.c.Linear K) : F.Linear K where
  c := h
  g := F.g.linear_iff_unit_strict.mpr fun a => by
    rw [← W.η.arr_sca_one, ← F.eta_arr, F.c.arr_sca_one, V.η.arr_sca_one]

instance : (id W).Linear K := by
  apply linear_of_c
  exact inferInstanceAs (W.C.idMap.Linear K)

instance [F.Linear K] (P : U.Map W) [P.Linear K] : (F.comp P).Linear K := by
  apply linear_of_c
  exact inferInstanceAs ((F.c.comp P.c).Linear K)

theorem linear_comp_iff_left (P : U.Map W) [P.Linear K] :
    (F.comp P).Linear K ↔ F.Linear K :=
  ⟨fun h => F.linear_of_c ((F.c.linear_comp_iff_left P.c).mp h.c), fun _ => inferInstance⟩
end

theorem integral_sca_target [V.G.Linear K] [F.g.Linear K] (a : K) :
    V.Integral 1 1 ((1 : V.G.Ob).sca a) := by
  refine V.integral V.bundle_one V.bundle_one
    (i := F.c.arr ((1 : W.C.Ob).sca a)) (by exact Arr.on_iff.mpr ⟨Eq.trans (F.c.src_arr (sca 1 a)) (Eq.trans (congrArg (fun x => F.c.5 x) (src_sca 1 a)) (Map.ob_one F.c)), Eq.trans (F.c.tgt_arr (sca 1 a)) (Eq.trans (congrArg (fun x => F.c.5 x) (tgt_sca 1 a)) (Map.ob_one F.c))⟩) ?_
  rw [F.eta_arr, W.η.arr_sca_one, F.g.arr_sca_one]
variable (K)

abbrev pushLinear : V.Linear K :=
  let := F.c.pushLinear K
  let := F.c.compatible_push K
  V.linearOfC K

theorem linear_push :
    letI := F.pushLinear K
    F.Linear K := by
  let := F.pushLinear K
  exact F.linear_of_c (F.c.linear_push K)

theorem exists_linear : ∃ _ : V.Linear K, F.Linear K :=
  ⟨F.pushLinear K, F.linear_push K⟩
end Map
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C03.Coh.LinearPull.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Map
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Map
open Sheet
variable {U W V : Coh} [U.Strict] [W.Strict] [V.Strict]
variable (F : W.Map V)
variable (K : Type*) [Field K]
section
variable [F.c.Full] [V.Linear K]

abbrev pullLinear : W.Linear K :=
  let := F.c.pullLinear K
  let := F.c.compatible_pull K
  W.linearOfC K

theorem linear_pull :
    letI := F.pullLinear K
    F.Linear K := by
  let := F.pullLinear K
  exact F.linear_of_c (F.c.linear_pull K)

theorem exists_pullLinear : ∃ _ : W.Linear K, F.Linear K :=
  ⟨F.pullLinear K, F.linear_pull K⟩
end
variable {K} [W.Linear K] [V.Linear K] [F.Linear K]

theorem linear_comp_iff_right [U.Linear K] (P : U.Map W) :
    (F.comp P).Linear K ↔ P.Linear K := by
  refine ⟨fun h => P.linear_of_c (P.c.linear_iff_unit_strict.mpr fun a => ?_),
    fun _ => inferInstance⟩
  (focus (rewrite [← F.c.arr_inj, F.c.arr_sca_one]; rotate_left; exact Arr.par_iff.mpr ⟨Eq.trans (Eq.trans (P.c.src_arr (Ob.sca 1 a)) (Eq.trans (congrArg (fun x => P.c.5 x) (Ob.src_sca 1 a)) (Map.ob_one P.c))) (Eq.symm (Ob.src_sca 1 a)), Eq.trans (Eq.trans (P.c.tgt_arr (Ob.sca 1 a)) (Eq.trans (congrArg (fun x => P.c.5 x) (Ob.tgt_sca 1 a)) (Map.ob_one P.c))) (Eq.symm (Ob.tgt_sca 1 a))⟩; exact Map.dom_all F.c (P.c.arr (Ob.sca 1 a)).src; exact Map.dom_all F.c (P.c.arr (Ob.sca 1 a)).tgt; try with_reducible rfl))
  exact (F.comp P).c.arr_sca_one a
variable {L : Type*} [Field L] [Algebra K L] [W.Linear L] [V.Linear L] [F.Linear L]

include F in
theorem tower_iff : W.Tower K L ↔ V.Tower K L := by
  constructor
  · intro h
    apply Tower.of_c
    apply Sheet.Tower.of_unit
    intro a
    rw [← F.c.arr_sca_one, h.c.sca, F.c.arr_sca_one]
  · intro h
    apply Tower.of_c
    apply Sheet.Tower.of_unit
    intro a
    (focus (rewrite [← F.c.arr_inj, F.c.arr_sca_one, F.c.arr_sca_one, h.c.sca]; rotate_left; exact Arr.par_iff.mpr ⟨Eq.trans (Ob.src_sca 1 ((algebraMap K L) a)) (Eq.symm (Ob.src_sca 1 a)), Eq.trans (Ob.tgt_sca 1 ((algebraMap K L) a)) (Eq.symm (Ob.tgt_sca 1 a))⟩; exact Map.dom_all F.c (Ob.sca 1 ((algebraMap K L) a)).src; exact Map.dom_all F.c (Ob.sca 1 ((algebraMap K L) a)).tgt; try with_reducible rfl))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Map
end
end
end

-- C03.Strong.Linear.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Strong
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Strong
variable {U W V : Coh} [U.Strict] [W.Strict] [V.Strict]
variable {K : Type*} [Field K] [U.Linear K] [W.Linear K] [V.Linear K]
variable (F : W.Strong V) (P : U.Strong W)

instance : (id W).Linear K := by rw [id_toMap]; infer_instance

instance [F.Linear K] [P.Linear K] : (F.comp P).Linear K := by
  rw [comp_toMap]
  infer_instance

theorem linear_comp_iff_left [P.Linear K] :
    (F.comp P).Linear K ↔ F.Linear K :=
  F.toMap.linear_comp_iff_left P.toMap

theorem linear_comp_iff_right [F.Linear K] :
    (F.comp P).Linear K ↔ P.Linear K :=
  F.toMap.linear_comp_iff_right P.toMap
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Strong
end
end

-- Hub.Sat.Linear.lean
section
section
open Filter Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Filter

theorem near_linear (W : Coh) [W.Strict] (K : Type*) [Field K] [Small.{0} K]
    [W.Linear K] :
    ∀ᶠ G in W.near, G.Linear K := by
  filter_upwards [W.near_forall (fun a : K => W.near_c_arr ((1 : W.C.Ob).sca a))]
    with G h
  exact G.linear_of_c (G.c.linear_iff_unit_strict.mpr h)
variable {W V D : Coh} [W.Core] [V.Core] [D.Core] [D.Dense] [D.Trimmed]
variable {F : W.Strong V} (r : Return F D)
variable (K : Type*) [Field K] [W.Linear K] [V.Linear K] [F.Linear K]

theorem Return.exists_linear [r.roundtrip.Linear K] :
    ∃ _ : D.Linear K, r.up.Linear K ∧ r.via.Linear K ∧ r.back.Linear K := by
  obtain ⟨l, h⟩ := r.up.exists_linear K
  refine ⟨l, h, (r.via.linear_comp_iff_left r.up).mp ?_,
    (r.back.linear_comp_iff_left r.up).mp ?_⟩
  · rw [show r.via.comp r.up = F from Strong.ext r.out.c_arr r.out.g_arr]
    infer_instance
  · rw [show r.back.comp r.up = r.roundtrip from
      Strong.ext r.roundtrip_eq.c_arr r.roundtrip_eq.g_arr]
    infer_instance

theorem Returns.exists_extension [Small.{0} K] (h : Returns F)
    {L : Type*} [Field L] [Algebra K L]
    [V.Linear L] [V.Tower K L] :
    ∃ _ : W.Linear L, W.Tower K L := by
  obtain ⟨D, c, d, t, r, h⟩ := h (W.near_linear K)
  obtain ⟨k, _, _, _⟩ := r.exists_linear K
  obtain ⟨l, _⟩ := r.via.exists_pullLinear L
  obtain ⟨l', _⟩ := r.back.exists_linear L
  refine ⟨l', r.back.tower_iff.mp (r.via.tower_iff.mpr inferInstance)⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- Cat.Maps.Inverse.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Ob Arr
variable {C D E : Sheet}

class ObBijective (F : C.Map D) : Prop where
  bijective : Function.Bijective F.ob
variable (F : C.Map D)

theorem arr_injective_of [F.Total] [F.Faithful] (h : Function.Injective F.ob) :
    Function.Injective F.arr := by
  intro f g e
  have s : f.src = g.src := h (by rw [← F.src_arr, ← F.src_arr, e])
  have t : f.tgt = g.tgt := h (by rw [← F.tgt_arr, ← F.tgt_arr, e])
  rwa [← F.arr_inj (by exact par_iff.mpr ⟨s, t⟩) (by exact dom_all F f.src) (by exact dom_all F f.tgt)]

theorem ob_bijective [F.ObBijective] : Function.Bijective F.ob :=
  ObBijective.bijective

instance : C.idMap.ObBijective := ⟨Function.bijective_id⟩

instance (G : D.Map E) [F.ObBijective] [G.ObBijective] : (G.comp F).ObBijective :=
  ⟨G.ob_bijective.comp F.ob_bijective⟩
variable [F.Total] [F.ObBijective]

instance (priority := 100) : F.EssSurj where
  ess_surj Y := by
    obtain ⟨X, e⟩ := F.ob_bijective.surjective Y
    exact ⟨F.link X, (F.tgt_link (by exact dom_all F X)).trans e⟩

def inverseData : D.idMap.LiftData F where
  l Y := F.link (Function.surjInv F.ob_bijective.surjective Y)
  tgt {Y} _ := (F.tgt_link (by exact dom_all F (Function.surjInv (Function.Bijective.surjective (ob_bijective F)) Y))).trans
    (Function.rightInverse_surjInv F.ob_bijective.surjective Y)
variable [F.Full] [F.Faithful]

def inverse : D.Map C := F.inverseData.lift

instance : F.inverse.Total := by unfold inverse; infer_instance

instance : F.inverse.Full := by unfold inverse; infer_instance

instance : F.inverse.Faithful := by unfold inverse; infer_instance

private theorem isId_compare : F.inverseData.compare.IsId := by
  intro Y _
  (focus (rewrite [LiftData.compare_app, comp_ob, ← F.inverseData.src_l]; rotate_left; (expose_names; exact (inclusion_dom (fun x => True) Y).mpr ((inclusion_dom (fun x => True) Y).mp ((LiftData.dom_lift (inverseData F) Y).mp ((comp_dom F (inverseData F).lift Y).mp h).left))); try with_reducible rfl))
  unfold inverseData
  exact (F.iso_link (by exact dom_all F (Function.surjInv (inverseData._proof_1 F) Y))).trans (by dsimp; (focus (rewrite [src_link]; rotate_left; exact dom_all F (Function.surjInv (inverseData._proof_1 F) Y); try with_reducible rfl)))

@[simp] theorem ob_inverse (Y) : F.ob (F.inverse.ob Y) = Y :=
  F.isId_compare.ob (X := Y) (by exact (comp_dom F (inverseData F).lift Y).mpr ⟨(LiftData.dom_lift (inverseData F) Y).mpr ((inclusion_dom (fun x => True) Y).mpr True.intro), LiftData.dom_lift_ob (inverseData F) Y⟩)

@[simp] theorem inverse_ob (X) : F.inverse.ob (F.ob X) = X :=
  F.ob_bijective.injective (F.ob_inverse _)

instance : F.inverse.ObBijective where
  bijective :=
    ⟨fun {X Y} h => (F.ob_inverse X).symm.trans ((congrArg F.ob h).trans (F.ob_inverse Y)),
     fun X => ⟨_, F.inverse_ob X⟩⟩

@[simp] theorem arr_inverse (f) : F.arr (F.inverse.arr f) = f :=
  F.isId_compare.arr (f := f) (by exact (comp_dom F (inverseData F).lift f.src).mpr ⟨(LiftData.dom_lift (inverseData F) f.src).mpr ((inclusion_dom (fun x => True) f.src).mpr True.intro), LiftData.dom_lift_ob (inverseData F) f.src⟩) (by exact (comp_dom F (inverseData F).lift f.tgt).mpr ⟨(LiftData.dom_lift (inverseData F) f.tgt).mpr ((inclusion_dom (fun x => True) f.tgt).mpr True.intro), LiftData.dom_lift_ob (inverseData F) f.tgt⟩)

theorem arr_bijective : Function.Bijective F.arr :=
  ⟨F.arr_injective_of F.ob_bijective.injective, fun _ => ⟨_, F.arr_inverse _⟩⟩

@[simp] theorem inverse_arr (f) : F.inverse.arr (F.arr f) = f :=
  F.arr_bijective.injective (F.arr_inverse _)

theorem comp_inverse : F.comp F.inverse = D.idMap := ext_total F.arr_inverse

theorem inverse_comp : F.inverse.comp F = C.idMap := ext_total F.inverse_arr

instance [F.StrictAdd] : F.inverse.StrictAdd where
  zero := F.ob_bijective.injective (by rw [ob_inverse, ob_zero])
  fst _ _ _ _ := F.arr_bijective.injective (by (focus (rewrite [arr_inverse, arr_fst, ob_inverse, ob_inverse]; rotate_left; (expose_names; exact dom_all F ((inverse F).ob x)); (expose_names; exact dom_all F ((inverse F).ob x_1)); try with_reducible rfl)))
  snd _ _ _ _ := F.arr_bijective.injective (by (focus (rewrite [arr_inverse, arr_snd, ob_inverse, ob_inverse]; rotate_left; (expose_names; exact dom_all F ((inverse F).ob x)); (expose_names; exact dom_all F ((inverse F).ob x_1)); try with_reducible rfl)))
section
variable [F.PP] [F.Embeds]

instance : F.inverse.PP := by unfold inverse; infer_instance

instance : F.inverse.IsEquiv := inferInstanceAs F.inverseData.lift.IsEquiv

@[simp] theorem cut_inverse (V) : F.cut (F.inverse.cut V) = V := by
  induction V using Cut.induction_sup with
  | single Y V v => exact F.isId_compare.cut F.inverseData.respects_compare (by exact (comp_dom F (inverseData F).lift Y).mpr ⟨(LiftData.dom_lift (inverseData F) Y).mpr ((inclusion_dom (fun x => True) Y).mpr True.intro), LiftData.dom_lift_ob (inverseData F) Y⟩) v
  | sup _ _ h k => rw [cut_sup, cut_sup, h, k]

@[simp] theorem inverse_cut (U) : F.inverse.cut (F.cut U) = U := by
  induction U using Cut.induction_sup with
  | single X U u =>
    (focus (rewrite [← F.cut_inj (F.dom_all X), cut_inverse]; rotate_left; exact Eq.mpr (congrArg (LE.le ((inverse F).cut (F.cut U))) (Eq.symm (congrArg (fun x => x.full) (inverse_ob F X)))) (cut_le_full (inverse F) (dom_all (inverse F) (F.ob X)) (cut_le_full F (dom_all F X) u)); exact u; try with_reducible rfl))
  | sup _ _ h k => rw [cut_sup, cut_sup, h, k]

theorem cut_bijective : Function.Bijective F.cut :=
  ⟨Function.LeftInverse.injective F.inverse_cut, fun _ => ⟨_, F.cut_inverse _⟩⟩

instance [C.Reg] [D.Reg] [F.StrictSub] : F.inverse.StrictSub where
  incl _ _ _ _ _ :=
    F.arr_bijective.injective (by (focus (rewrite [arr_inverse, arr_incl, ob_inverse, cut_inverse]; rotate_left; (expose_names; exact dom_all F ((inverse F).ob x)); (expose_names; exact dom_sub F (dom_all F ((inverse F).ob x)) ((inverse F).cut x_1)); (expose_names; exact cut_le_full (inverse F) h h_2); try with_reducible rfl)))

instance [C.Coker] [D.Coker] [F.StrictQuot] : F.inverse.StrictQuot where
  proj _ _ _ _ _ :=
    F.arr_bijective.injective (by (focus (rewrite [arr_inverse, arr_proj, ob_inverse, cut_inverse]; rotate_left; (expose_names; exact dom_all F ((inverse F).ob x)); (expose_names; exact dom_quot F (dom_all F ((inverse F).ob x)) ((inverse F).cut x_1)); (expose_names; exact cut_le_full (inverse F) h h_2); try with_reducible rfl)))
end
variable [C.Tensor] [D.Tensor]

instance [C.Tag] [D.Tag] [F.StrictTag] : F.inverse.StrictTag where
  enter _ _ _ :=
    F.arr_bijective.injective (by (focus (rewrite [arr_inverse, arr_enter, ob_inverse]; rotate_left; (expose_names; exact dom_all F ((inverse F).ob x)); try with_reducible rfl)))
variable [F.Sym]

instance : F.inverse.Sym := by unfold inverse; infer_instance

theorem unit_inverse : (Sheet.Arr.comp F.unit (F.arr F.inverse.unit)) = 1 :=
  (F.isId_compare.unit F.inverseData.monoidal_compare).trans D.idMap.unit_eq_one

theorem split_inverse (X Y) :
    (Sheet.Arr.comp (F.split (F.inverse.ob X) (F.inverse.ob Y)) (F.arr (F.inverse.split X Y))) = (X * Y).id :=
  (F.isId_compare.split F.inverseData.monoidal_compare (X := X) (Y := Y)
    (by exact (comp_dom F (inverseData F).lift X).mpr ⟨(LiftData.dom_lift (inverseData F) X).mpr ((inclusion_dom (fun x => True) X).mpr True.intro), LiftData.dom_lift_ob (inverseData F) X⟩) (by exact (comp_dom F (inverseData F).lift Y).mpr ⟨(LiftData.dom_lift (inverseData F) Y).mpr ((inclusion_dom (fun x => True) Y).mpr True.intro), LiftData.dom_lift_ob (inverseData F) Y⟩)).trans (D.idMap.split_id (by exact (inclusion_dom (fun x => True) X).mpr True.intro) (by exact (inclusion_dom (fun x => True) Y).mpr True.intro))

theorem inverse_unit : (Sheet.Arr.comp F.inverse.unit (F.inverse.arr F.unit)) = 1 := by
  apply F.arr_bijective.injective
  (focus (rewrite [arr_comp, arr_inverse, ← id_one, arr_id]; rotate_left; exact dom_one F; exact Eq.trans (Eq.trans ((inverse F).tgt_arr F.unit) (congrArg (fun x => (inverse F).5 x) (tgt_unit F))) (Eq.symm (src_unit (inverse F))); exact dom_all F ((inverse F).arr F.unit).src; exact dom_all F ((inverse F).arr F.unit).tgt; exact dom_all F (inverse F).unit.tgt; try with_reducible rfl))
  apply F.iso_unit.mono.cancel (by exact Eq.trans (Eq.trans (tgt_comp (F.arr (inverse F).unit) F.unit) (Eq.trans (F.tgt_arr (inverse F).unit) (congrArg (fun x => F.5 x) (tgt_unit (inverse F))))) (Eq.symm (src_unit F))) (by exact Eq.trans (tgt_id (F.ob 1)) (Eq.symm (src_unit F)))
  (focus (rewrite [← comp_assoc, unit_inverse, ← id_one, id_comp, comp_id]; rotate_left; exact src_unit F; exact tgt_unit F; try with_reducible rfl))

theorem inverse_split (X Y) :
    (Sheet.Arr.comp (F.inverse.split (F.ob X) (F.ob Y)) (F.inverse.arr (F.split X Y))) = (X * Y).id := by
  apply F.arr_bijective.injective
  (focus (rewrite [arr_comp, arr_inverse, arr_id]; rotate_left; exact dom_mul F (dom_all F X) (dom_all F Y); exact Eq.trans (Eq.trans ((inverse F).tgt_arr (F.split X Y)) (congrArg (fun x => (inverse F).5 x) (tgt_split F X Y))) (Eq.symm (src_split (inverse F) (F.ob X) (F.ob Y))); exact dom_all F ((inverse F).arr (F.split X Y)).src; exact dom_all F ((inverse F).arr (F.split X Y)).tgt; exact dom_all F ((inverse F).split (F.ob X) (F.ob Y)).tgt; try with_reducible rfl))
  have i := F.iso_split (F.dom_all X) (F.dom_all Y)
  apply i.mono.cancel (by exact Eq.trans (Eq.trans (tgt_comp (F.arr ((inverse F).split (F.ob X) (F.ob Y))) (F.split X Y)) (Eq.trans (F.tgt_arr ((inverse F).split (F.ob X) (F.ob Y))) (congrArg (fun x => F.5 x) (Eq.trans (tgt_split (inverse F) (F.ob X) (F.ob Y)) (Eq.trans (congrArg (fun x => x * (inverse F).ob (F.ob Y)) (inverse_ob F X)) (congrArg (fun x => X * x) (inverse_ob F Y))))))) (Eq.symm (src_split F X Y))) (by exact Eq.trans (tgt_id (F.ob (X * Y))) (Eq.symm (src_split F X Y)))
  have e := F.split_inverse (F.ob X) (F.ob Y)
  rw [inverse_ob, inverse_ob] at e
  (focus (rewrite [← comp_assoc, e, id_comp, comp_id]; rotate_left; exact src_split F X Y; exact tgt_split F X Y; try with_reducible rfl))

instance [F.StrictMul] : F.inverse.StrictMul where
  unit_one := by
    apply F.arr_bijective.injective
    have e := F.unit_inverse
    (focus (rewrite [unit_eq_one, ← id_one, id_comp, id_one] at e; rotate_left; exact Eq.trans (F.tgt_arr (inverse F).unit) (Eq.trans (congrArg (fun x => F.5 x) (tgt_unit (inverse F))) (ob_one F)); try with_reducible rfl))
    rw [e, arr_one]
  split_id X Y _ _ := by
    apply F.arr_bijective.injective
    have e := F.split_inverse X Y
    (focus (rewrite [split_id, id_comp] at e; rotate_left; exact Eq.trans (Eq.trans (F.tgt_arr ((inverse F).split X Y)) (Eq.trans (congrArg (fun x => F.5 x) (tgt_split (inverse F) X Y)) (Eq.trans (ob_mul F (dom_all F ((inverse F).ob X)) (dom_all F ((inverse F).ob Y))) (Eq.trans (congrArg (fun x => x * F.ob ((inverse F).ob Y)) (ob_inverse F X)) (congrArg (fun x => X * x) (ob_inverse F Y)))))) (Eq.symm (Eq.trans (congrArg (fun x => x * F.ob ((inverse F).ob Y)) (ob_inverse F X)) (congrArg (fun x => X * x) (ob_inverse F Y)))); exact dom_all F ((inverse F).ob X); exact dom_all F ((inverse F).ob Y); try with_reducible rfl))
    (focus (rewrite [e, arr_id, ob_mul, ob_inverse, ob_inverse]; rotate_left; exact dom_all F ((inverse F).ob X); exact dom_all F ((inverse F).ob Y); exact dom_mul F (dom_all F ((inverse F).ob X)) (dom_all F ((inverse F).ob Y)); try with_reducible rfl))
variable [F.PP] [F.Embeds]

instance [C.Rectangle] [D.Rectangle] [F.Rect] : F.inverse.Rect :=
  inferInstanceAs F.inverseData.lift.Rect

instance [C.Ab] [D.Ab] [C.Tag] [D.Tag] [F.Strict] : F.inverse.Strict where
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.Linear.Transfer.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Map.Trans
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Arr Ob
universe u v w
variable {C D E : Sheet} {K : Type u} [Field K] {L : Type v} [Field L]
  {R : Type w} [Field R]
namespace Trans.IsIso
variable {F G : C.Map D} {η : F.Trans G}

theorem semiLinear [C.Linear K] [D.Linear L] {σ : K →+* L}
    (i : η.IsIso) (h : G.SemiLinear σ) : F.SemiLinear σ := by
  intro X d a
  (focus (rewrite [← i.model_arr (by exact on_iff.mpr ⟨src_sca X a, tgt_sca X a⟩ : (Sheet.Arr.On (X.sca a) X X))]; rotate_left; exact d; exact d; try with_reducible rfl))
  simpa only [i.src_model d, i.tgt_model d] using h.link_sca (i.model X) a
variable (K)

theorem linear [C.Linear K] [D.Linear K] [G.Linear K]
    (i : η.IsIso) : F.Linear K :=
  F.linear_iff.mpr (i.semiLinear (G.semiLinear_id K))
end Trans.IsIso
section
variable (F : C.Map D) (J : D.Map E) [J.Faithful]

theorem semiLinear_of_comp [C.Linear K] [D.Linear L] [E.Linear R]
    {σ : K →+* L} {τ : L →+* R}
    (w : ∀ X, F.Dom X → J.Dom (F.ob X))
    (j : J.SemiLinear τ) (h : (J.comp F).SemiLinear (τ.comp σ)) : F.SemiLinear σ := by
  intro X d a
  have := w _ d
  (focus (rewrite [← J.arr_inj, j.arr_sca]; rotate_left; exact this; exact par_iff.mpr ⟨Eq.trans (Eq.trans (F.src_arr (X.sca a)) (congrArg (fun x => F.5 x) (src_sca X a))) (Eq.symm (src_sca (F.ob X) (σ a))), Eq.trans (Eq.trans (F.tgt_arr (X.sca a)) (congrArg (fun x => F.5 x) (tgt_sca X a))) (Eq.symm (tgt_sca (F.ob X) (σ a)))⟩; exact Eq.mpr (congrArg (fun x => J.1 x) (Eq.trans (F.src_arr (X.sca a)) (congrArg (fun x => F.5 x) (src_sca X a)))) this; exact Eq.mpr (congrArg (fun x => J.1 x) (Eq.trans (F.tgt_arr (X.sca a)) (congrArg (fun x => F.5 x) (tgt_sca X a)))) this; try with_reducible rfl))
  exact h X (by exact (comp_dom J F X).mpr ⟨d, this⟩) a

theorem linear_of_comp [C.Linear K] [D.Linear K] [E.Linear K] [J.Linear K]
    (w : ∀ X, F.Dom X → J.Dom (F.ob X))
    (h : (J.comp F).Linear K) : F.Linear K :=
  F.linear_iff.mpr
    (F.semiLinear_of_comp J w (J.semiLinear_id K) ((J.comp F).linear_iff.mp h))
end
namespace LiftData
variable {F : C.Map E} {J : D.Map E} [J.Full] [J.Faithful] (s : F.LiftData J)

theorem semiLinear [C.Linear K] [D.Linear L] [E.Linear R]
    {σ : K →+* L} {τ : L →+* R}
    (j : J.SemiLinear τ) (h : F.SemiLinear (τ.comp σ)) : s.lift.SemiLinear σ :=
  s.lift.semiLinear_of_comp J (by intros; (expose_names; exact dom_lift_ob s X)) j (s.isIso_compare.semiLinear h)

instance [C.Linear K] [D.Linear K] [E.Linear K] [J.Linear K] [F.Linear K] :
    s.lift.Linear K :=
  s.lift.linear_of_comp J (by intros; (expose_names; exact dom_lift_ob s X)) (s.isIso_compare.linear K)
end LiftData

instance (F : C.Map D) [F.Total] [F.ObBijective] [F.Full] [F.Faithful]
    [C.Linear K] [D.Linear K] [F.Linear K] : F.inverse.Linear K :=
  inferInstanceAs (F.inverseData.lift.Linear K)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Hub.Sat.Neutral.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Coh.Strong
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
namespace Sheet.Map
open Arr
variable {C D : Sheet}

theorem cutSurj_of_full_essSurj [D.Reg] (F : C.Map D) [F.PP] [F.Full] [F.EssSurj] :
    F.CutSurj where
  cut_surj X d Y y := by
    obtain ⟨l,e⟩ := EssSurj.ess_surj (F := F) ((F.ob X).sub Y)
    obtain ⟨f,hf,r⟩ := F.arr_surj l.dom d (g := (Sheet.Arr.comp ((F.ob X).incl Y) l.iso)) (by exact on_iff.mpr ⟨Eq.trans (src_comp ((F.ob X).incl Y) l.iso) (Link.src_iso l), Eq.trans (tgt_comp ((F.ob X).incl Y) l.iso) (Ob.tgt_incl (F.ob X) Y)⟩)
    refine ⟨f.im, by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (on_iff.mp hf).right) (le_refl X.full)), ?_⟩
    (focus (rewrite [F.cut_im, r, l.isIso.epi.im_comp, Ob.im_incl y]; rotate_left; exact Eq.trans (Eq.trans (Link.tgt_iso l) e) (Eq.symm (Ob.src_incl (F.ob X) Y)); exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).left) l.dom; exact Eq.mpr (congrArg (fun x => F.1 x) (on_iff.mp hf).right) d; try with_reducible rfl))
end Sheet.Map
namespace Coh
open Sheet Filter Sheet.Map
variable {Z W V D : Coh}
section
variable (W) [W.Strict] [W.Metric]

theorem near_n_ob (x : W.N.Ob) : ∀ᶠ F in W.near, F.n.ob x = x :=
  (W.near_c_ob x.widen).mono fun _ h ↦ Ob.widen_injective h

theorem near_n_arr (x : W.N.Arr) : ∀ᶠ F in W.near, F.n.arr x = x :=
  (W.near_c_arr x.widen).mono fun _ h ↦ Arr.widen_injective h

theorem near_n_cut (x : W.N.Cut) : ∀ᶠ F in W.near, F.n.cut x = x :=
  (W.near_c_cut x.widen).mono fun _ h ↦ Cut.widen_injective h
end
variable [Z.Core] [W.Core] [V.Core] [D.Core] [D.Dense] [D.Trimmed]
namespace Strong

theorem trim_surj_n (F : D.Strong V) [F.Trim] : Function.Surjective F.n.ob := by
  intro x
  obtain ⟨y,e⟩ := Trim.surj (F := F) x.widen
  exact ⟨y.narrow (F.neutral_of (e.symm ▸ x.widen_property)), Ob.widen_injective e⟩

instance trim_equiv_n (F : D.Strong V) [F.Trim] : F.n.IsEquiv := by
  have full : F.n.Full :=
    F.n.full_of_comp V.NIncl (by intros; (expose_names; exact dom_all (NIncl V) ((n F).ob X))) (by rw [F.NIncl_comp_n]; infer_instance)
  have surj : F.n.EssSurj := ⟨fun x ↦ by
    obtain ⟨y,rfl⟩ := F.trim_surj_n x
    exact ⟨_, F.n.tgt_link (by exact dom_all (n F) y)⟩⟩
  exact {
    toReflects := inferInstance
    toEssSurj := surj
    toCutSurj := cutSurj_of_full_essSurj F.n }

def CompEq.monIso {G : W.Strong V} {F : Z.Strong W} {H : Z.Strong V}
    (e : G.CompEq F H) :
    (G.n.comp F.n).MonIso H.n :=
  .ofEqStrict (fun _ ↦ Ob.widen_injective (e.c_ob _))
    (fun _ ↦ Arr.widen_injective (e.c_arr _))
end Strong
namespace Return
variable {F : W.Strong V} (r : Return F D)

def n : V.N.Map W.N := r.back.n.comp r.via.n.quasi

instance : r.n.Total := by unfold n; infer_instance

instance : r.n.PP := by unfold n; infer_instance

instance : r.n.Sym := by unfold n; infer_instance

def nVia : (r.n.comp r.via.n).MonIso r.back.n := by
  let G := r.via.n
  let t : (G.quasi.comp G).MonIso D.N.idMap :=
    ⟨_, G.isIso_quasiSource, G.monoidal_quasiSource⟩
  exact (MonIso.assoc r.back.n G.quasi G).trans ((t.post r.back.n).trans
    (.ofEqStrict (fun _ ↦ rfl) (fun _ ↦ rfl)))

def nRoundtrip : (r.n.comp F.n).MonIso r.roundtrip.n :=
  (r.out.monIso.symm.post r.n).trans (((MonIso.assoc r.n r.via.n r.up.n).symm.trans
    (r.nVia.pre r.up.n)).trans r.roundtrip_eq.monIso)

instance : r.n.LengthPreserving := by
  apply LengthPreserving.of_rk
  rintro A _
  obtain ⟨B,rfl⟩ := r.via.trim_surj_n A
  have e := (r.nVia.isIso B (by (expose_names; exact (comp_dom r.n (Strong.n r.via) B).mpr ⟨dom_all (Strong.n r.via) B, h⟩))).rk_eq
  (focus (rewrite [Trans.src_app, Trans.tgt_app, r.back.n.rk_ob] at e; rotate_left; exact dom_all (Strong.n r.back) B; try with_reducible rfl))
  exact e.trans (r.via.n.rk_ob (by exact dom_all (Strong.n r.via) B)).symm

instance {K : Type*} [Field K] [W.Linear K] [V.Linear K]
    [F.Linear K] [r.roundtrip.Linear K] : r.n.Linear K := by
  obtain ⟨_, _, _, _⟩ := r.exists_linear K
  unfold n
  infer_instance
end Return
end Coh
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- Hub.Sat.Ret.lean
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Map Arr
noncomputable section
variable {C D : Sheet} [C.Tensor] [D.Tensor]
  (G : C.Map D) (F : D.Map C) (H : C.Map C)
  [G.Total] [G.Sym] [F.Total] [F.Sym] [H.Total] [H.Sym]

omit [C.Tensor] [D.Tensor] [G.Sym] [F.Sym] [H.Total] [H.Sym] in
private theorem section_for_diag (inj : Function.Injective G.ob)
    (η : (F.comp G).Trans H) (hi : η.IsIso) :
    ∃ s : F.Section, ∀ X, (s.compare.pre G).app X = η.app X := by
  let link (X : C.Ob) : F.Link :=
    ⟨G.ob X, H.ob X, by exact dom_all F (G.ob X), η.app X, η.on X, hi X (by exact (comp_dom F G X).mpr ⟨dom_all G X, dom_all F (G.ob X)⟩)⟩
  let l := Function.extend G.ob link F.link
  have eq (X) : l (G.ob X) = link X := inj.extend_apply ..
  have src (Y) : (l Y).src = Y := by
    by_cases h : ∃ X, G.ob X = Y
    · obtain ⟨X,rfl⟩ := h
      rw [eq]
    · rw [show l Y = F.link Y from dite_eq_right h]
      exact src_link F (dom_all F Y)
  let s : F.Section := ⟨l,fun _ => src _⟩
  refine ⟨s,fun X => ?_⟩
  (focus (rewrite [Trans.pre_app, Section.compare_app, show s.l (G.ob X) = link X from eq X]; rotate_left; exact dom_all F (G.ob X); try with_reducible rfl))

theorem replace_along
    [C.Length] [D.Length] [D.Reg] [F.PP] [F.LengthPreserving]
    [G.StrictMul]
    (inj : Function.Injective G.ob)
    (η : (F.comp G).Trans H) (hi : η.IsIso) (hm : η.Monoidal) :
    ∃ (f : D.Map C) (_ : f.Total) (_ : f.Sym) (_ : f.PP) (_ : f.LengthPreserving),
      (∀ X, f.ob (G.ob X) = H.ob X) ∧
      (∀ a, f.arr (G.arr a) = H.arr a) ∧
      f.unit = H.unit ∧
      (∀ X Y, f.split (G.ob X) (G.ob Y) = H.split X Y) := by
  obtain ⟨s,hs⟩ := section_for_diag G F H inj η hi
  let t := (s.compare.pre G).comp (η.inv hi (by intros; (expose_names; exact (comp_dom F G X).mpr ⟨dom_all G X, dom_all F (G.ob X)⟩)))
  have mt : t.Monoidal := (s.monoidal_compare.pre G).comp (hm.inv ..)
  have idt : t.IsId := by
    intro X d
    unfold t
    (focus (rewrite [Trans.comp_app, Trans.inv_app, hs, Iso.comp_inv, Trans.tgt_app]; rotate_left; exact Trans.IsIso.iso_app hi ((comp_dom F G X).mpr ⟨dom_all G X, dom_all F (G.ob X)⟩); try with_reducible rfl))
  have len : s.replace.LengthPreserving := by
    apply LengthPreserving.of_rk
    intro X _
    have e := (s.isIso_compare X (by (expose_names; exact (LiftData.dom_lift s.liftData X).mp h))).rk_eq
    (focus (rewrite [Trans.src_app, Trans.tgt_app, F.rk_ob] at e; rotate_left; (expose_names; exact (LiftData.dom_lift s.liftData X).mp h); try with_reducible rfl))
    exact e.symm
  refine ⟨s.replace, inferInstance, inferInstance, inferInstance, len,
    fun _ => (idt.ob (by (expose_names; exact dom_all H x))).symm, fun _ => (idt.arr (by (expose_names; exact dom_all H x.src)) (by (expose_names; exact dom_all H x.tgt))).symm, ?_, ?_⟩
  · (focus (rewrite [idt.unit mt, comp_unit, G.unit_eq_one, ← Ob.id_one, arr_id, comp_id]; rotate_left; exact src_unit s.replace; exact (LiftData.dom_lift s.liftData 1).mpr (dom_one F); try with_reducible rfl))
  · intro X Y
    (focus (rewrite [idt.split mt, comp_split, G.split_id, arr_id, comp_id]; rotate_left; exact src_split s.replace (G.ob X) (G.ob Y); exact (LiftData.dom_lift s.liftData (G.ob X * G.ob Y)).mpr (dom_mul F (dom_all F (G.ob X)) (dom_all F (G.ob Y))); exact dom_all G X; exact dom_all G Y; exact dom_all H X; exact dom_all H Y; try with_reducible rfl))
variable [UPTheory] {ι : Type} (U : Ultrafilter ι)
  [C.Length] [C.Reg] [C.Rectangle] [C.ProductLength]

theorem ret_of_iso
    (Φ : (UP U (fun _ => C)).Map C)
    [Φ.Total] [Φ.PP] [Φ.LengthPreserving] [Φ.Sym]
    [H.StrictMul]
    (η : (Φ.comp (UP.diag U C)).Trans H) (hi : η.IsIso) (hm : η.Monoidal) :
    ∃ r : C.Ret U, ∀ a, H.arr a = a → r.Keeps a := by
  obtain ⟨f,total,sym,pp,len,ob,arr,unit,split⟩ :=
    replace_along _ Φ H (UP.injective_diag_ob U) η hi hm
  refine ⟨{
    φ := f
    unit := unit.trans H.unit_eq_one
    Fixed X := H.ob X = X
    ob_eq h := (ob _).trans h
    split_eq hx hy := (split _ _).trans (by (focus (rewrite [H.split_id, hx, hy]; rotate_left; (expose_names; exact dom_all H X); (expose_names; exact dom_all H Y); try with_reducible rfl)))
  }, fun a ha => ⟨?_, ?_, (arr a).trans ha⟩⟩
  · have h := congrArg Arr.src ha
    rw [src_arr] at h
    exact h
  · have h := congrArg Arr.tgt ha
    rw [tgt_arr] at h
    exact h
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end

-- Hub.Sat.NProof.lean
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Coh.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Map Filter

theorem nSatTheory
    [Limit.Theory.{0}] [Limit.DiagTheory.{0}] [ReturnTheory.{0}] :
    NSatTheory where
  sat W := by
    intro _ _
    constructor
    intro ι U _ Z _
    obtain ⟨V, _, L⟩ := Limit.Theory.exists_limit U (fun _ => W)
    obtain ⟨L⟩ := L
    let D := L.const
    have pin : ∀ᶠ F in W.near, ∀ a : Z, F.n.arr a = a.val :=
      W.near_forall (fun a => W.near_n_arr a)
    obtain ⟨T, _, _, _, r, fix⟩ := ReturnTheory.returns L D pin
    let η : ((r.n.comp L.neutral).comp (UP.diag U W.N)).MonIso r.roundtrip.n :=
      ((MonIso.assoc _ _ _).trans (D.nConstIso.post r.n)).trans r.nRoundtrip
    obtain ⟨ret,hret⟩ := ret_of_iso _ _ _ η.toTrans η.isIso η.monoidal
    exact ⟨ret, fun a ha => hret a (fix ⟨a, ha⟩)⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end

-- C09.Chart.Defs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

structure Shell (G : Sheet) where
  F : Type 1
  Ok : F → Prop
  η : F → G.Ob
  plus : F → F → F
  ok_plus {A B} : Ok A → Ok B → Ok (plus A B)
  eta_plus (A B) : η (plus A B) = (Sheet.HasPlus.plus (η A) (η B))
variable {G : Sheet}
namespace Shell

structure Shapes (S : Shell G) where
  sub : S.F → G.Cut → S.F
  quot : S.F → G.Cut → S.F
  move : S.F → G.Arr → S.F

structure Box [G.Tensor] (S T R : Shell G) where
  box : S.F → T.F → R.F
  ok {A B} : S.Ok A → T.Ok B → R.Ok (box A B)
  eta_box (A B) : R.η (box A B) = S.η A * T.η B
end Shell

structure Chart (S : Shell G) (V : Type*) where
  D : S.F → Deg G.Cut V
namespace Chart
variable {S T R : Shell G}
section Values
variable {V : Type*} (c : Chart S V)

abbrev Reg (A : S.F) : G.Cut → Prop := (c.D A).Reg

abbrev deg (A : S.F) : G.Cut → V := (c.D A).deg

def d (A : S.F) : V := c.deg A (S.η A).full

def map {W : Type*} (f : V → W) : Chart S W where
  D A := (c.D A).map f

def Same (c' : Chart S V) : Prop :=
  ∀ A, (c.D A).Same (c'.D A)
end Values
variable (c : Chart S ℝ)

structure Corr (c' : Chart T ℝ) (A : S.F) (B : T.F) (f : G.Arr) : Prop where
  ok_src : S.Ok A
  ok_tgt : T.Ok B
  on : (Sheet.Arr.On f (S.η A) (T.η B))
  iso : f.Iso
  iff {X} : X ≤ (S.η A).full → (c.Reg A X ↔ c'.Reg B (f.map X))
  eq {X} : c.Reg A X → c'.deg B (f.map X) = c.deg A X

abbrev Match (A B : S.F) (f : G.Arr) := c.Corr c A B f

structure Rational (A B : S.F) (f : G.Arr) : Prop where
  ok_src : S.Ok A
  ok_tgt : S.Ok B
  on : (Sheet.Arr.On f (S.η A) (S.η B))
  reg : c.Reg (S.plus A B) f.graph

def pole (A B : S.F) (f : G.Arr) : ℝ :=
  c.d A - c.deg (S.plus A B) f.graph

structure Integral (A B : S.F) (f : G.Arr) : Prop extends c.Rational A B f where
  pole_eq : c.pole A B f = 0

structure Tight (A B : S.F) (f : G.Arr) : Prop extends c.Integral A B f where
  deg_ker_im : c.deg A f.ker + c.deg B f.im = c.d A

structure Isom (A B : S.F) (f : G.Arr) : Prop extends c.Tight A B f where
  iso : f.Iso

structure Law : Prop where
  ok {A X} : c.Reg A X → S.Ok A
  le {A X} : c.Reg A X → X ≤ (S.η A).full
  full {A} : S.Ok A → c.Reg A (S.η A).full
  law {A} : S.Ok A → (c.D A).Law
  reg_box_iff {A B X Y} : S.Ok A → S.Ok B → X ≤ (S.η A).full → Y ≤ (S.η B).full →
    (c.Reg (S.plus A B) ((S.η A).box (S.η B) X Y) ↔ c.Reg A X ∧ c.Reg B Y)
  deg_box {A B X Y} : c.Reg A X → c.Reg B Y →
    c.deg (S.plus A B) ((S.η A).box (S.η B) X Y) = c.deg A X + c.deg B Y
  match_swap {A B} : S.Ok A → S.Ok B →
    c.Match (S.plus A B) (S.plus B A) ((S.η A).plusSwap (S.η B))
  match_assoc {A B C} : S.Ok A → S.Ok B → S.Ok C →
    c.Match (S.plus (S.plus A B) C) (S.plus A (S.plus B C))
      ((S.η A).plusAssoc (S.η B) (S.η C))
  match_swap23 {A B C} : S.Ok A → S.Ok B → S.Ok C →
    c.Match (S.plus A (S.plus B C)) (S.plus A (S.plus C B))
      ((Sheet.HasPlus.plus ((S.η A).id) ((S.η B).plusSwap (S.η C))))
  integral_id {A} : S.Ok A → c.Integral A A (S.η A).id

structure Full [G.Ab] (q : S.Shapes) : Prop where
  incl {A X} : c.Reg A X → c.Tight (q.sub A X) A ((S.η A).incl X)
  proj {A X} : c.Reg A X → c.Tight A (q.quot A X) ((S.η A).proj X)
  move {A} {f : G.Arr} : S.Ok A → f.src = S.η A → f.Iso → c.Isom A (q.move A f) f

def Closed [G.Length] : Prop :=
  ∀ ⦃A⦄, S.Ok A → (c.D A).Good

def slope [G.Length] (A : S.F) : SLaw := (c.D A).slope
section Tensor
variable [G.Length] [G.Tensor] [G.Rectangle]

structure Boxed (c' : Chart T ℝ) (e : Chart R ℝ) (P : S.Box T R) : Prop where
  reg_mul {A B X Y} : c.Reg A X → c'.Reg B Y → e.Reg (P.box A B) (X * Y)
  deg_mul {A B X Y} : c.Reg A X → c'.Reg B Y →
    e.deg (P.box A B) (X * Y) = c.deg A X * len Y + len X * c'.deg B Y
  strips {A B X X' Y Y'} : c.Reg A X' → c.Reg A X → X' ≤ X →
    c'.Reg B Y' → c'.Reg B Y → Y' ≤ Y →
    e.deg (P.box A B) (X' * Y') + e.deg (P.box A B) (X' * Y ⊔ X * Y') =
      e.deg (P.box A B) (X' * Y) + e.deg (P.box A B) (X * Y')
  plusMul {A B C} : S.Ok A → S.Ok B → T.Ok C →
    e.Match (P.box (S.plus A B) C) (R.plus (P.box A C) (P.box B C))
      ((S.η A).plusMul (S.η B) (T.η C))
  mulPlus {A B C} : S.Ok A → T.Ok B → T.Ok C →
    e.Match (P.box A (T.plus B C)) (R.plus (P.box A B) (P.box A C))
      ((S.η A).mulPlus (T.η B) (T.η C))

structure Monoidal (P : S.Box S S) (I : S.F) : Prop extends c.Boxed c c P where
  ok : S.Ok I
  eta : S.η I = 1
  left {A} : S.Ok A → c.Isom (P.box I A) A (S.η A).id
  right {A} : S.Ok A → c.Isom (P.box A I) A (S.η A).id
  swap {A B} : S.Ok A → S.Ok B →
    c.Isom (P.box A B) (P.box B A) ((S.η A).swap (S.η B))
  assoc {A B C} : S.Ok A → S.Ok B → S.Ok C →
    c.Isom (P.box (P.box A B) C) (P.box A (P.box B C)) (S.η A * S.η B * S.η C).id
end Tensor
end Chart
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C03.Envelope.Signature.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope
open Sheet

structure Realization (W : Coh) {S : Shell W.G} (c : Chart S ℝ)
    (P : S.Box S S) (I : S.F) where
  send : S.F → W.C.Ob
  bundle {A} : S.Ok A → W.Bundle (send A)
  eta {A} : S.Ok A → W.η.ob (send A) = S.η A
  plus {A B} : S.Ok A → S.Ok B → send (S.plus A B) = (Sheet.HasPlus.plus (send A) (send B))
  box {A B} : S.Ok A → S.Ok B → send (P.box A B) = send A * send B
  unit : send I = 1
  reg {A X} : S.Ok A → (W.Reg (send A) X ↔ c.Reg A X)
  deg {A X} : c.Reg A X → W.deg (send A) X = c.deg A X
namespace Realization
variable {W : Coh} {S : Shell W.G} {c : Chart S ℝ}
  {P : S.Box S S} {I : S.F} (r : Realization W c P I)

def Onto : Prop :=
  ∀ ⦃B⦄, W.Bundle B → ∃ A, S.Ok A ∧ r.send A = B

def Spans : Prop :=
  ∀ ⦃B⦄, W.Bundle B → ∃ A, S.Ok A ∧ ∃ (K : W.C.Ob) (i p : W.C.Arr),
    W.Bundle K ∧
    ((Sheet.Arr.On i K (r.send A))) ∧ i.Mono ∧ W.Saturated (r.send A) i.im ∧
    ((Sheet.Arr.On p K B)) ∧ p.Epi
end Realization

class Available : Prop where
  realize_onto {G : Sheet}
      [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero] [G.Tag]
      [G.Length] [G.Ranked] [G.ProductLength]
      {S : Shell G} {c : Chart S ℝ} {P : S.Box S S} {I : S.F} {q : S.Shapes} :
    c.Law → c.Monoidal P I → c.Full q →
    ∃ (O : Coh.Over G) (_ : O.coh.Strict),
      (G.Complete → c.Closed → O.coh.Metric) ∧
      ∃ r : Realization O.coh c P I, r.Onto
  realize {G : Sheet}
      [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero] [G.Tag]
      [G.Length] [G.Ranked] [G.ProductLength]
      {S : Shell G} {c : Chart S ℝ} {P : S.Box S S} {I : S.F} :
    c.Law → c.Monoidal P I →
    ∃ (O : Coh.Over G) (_ : O.coh.Strict),
      (G.Complete → c.Closed → O.coh.Metric) ∧
      ∃ r : Realization O.coh c P I, r.Spans
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope
end
end
end

-- C03.Envelope.Transport.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope
open Sheet

structure Logbook (W V : Coh) (g : W.G.Map V.G)
    (R : W.C.Ob → V.C.Ob → Prop) : Prop where
  left {A B} : R A B → W.Bundle A
  right {A B} : R A B → V.Bundle B
  eta {A B} : R A B → V.η.ob B = g.ob (W.η.ob A)
  one : R 1 1
  mul {A B A' B'} : R A B → R A' B' → R (A * A') (B * B')
  plus {A B A' B'} : R A B → R A' B' → R ((Sheet.HasPlus.plus A A')) ((Sheet.HasPlus.plus B B'))
  covers {A} : W.Bundle A → ∃ A' B, R A' B ∧ ∃ f, ((Sheet.Arr.On f A A')) ∧ f.Iso

class Transports : Prop where
  extend {W V : Coh} [W.Strict] [V.Strict]
      {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
      {R : W.C.Ob → V.C.Ob → Prop}
      (h : Logbook W V g R)
      (rk : ∀ X, (g.ob X).rk = X.rk)
      (pres : ∀ ⦃A B X⦄, R A B → W.Reg A X →
        V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X) :
    ∃ F : W.Map V, F.Over g ∧ ∀ ⦃A B⦄, R A B → F.c.ob A = B
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope
end
end
end

-- C09.Chart.CohDefs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet
variable (W : Coh) [W.Strict]

abbrev shell : Shell W.G where
  F := W.C.Ob
  Ok := W.Bundle
  η := W.η.ob
  plus := ((Sheet.HasPlus.plus · ·))
  ok_plus := Bundle.plus
  eta_plus := W.η.ob_plusT

def chart : Chart W.shell ℝ where
  D := W.D

def shapes : W.shell.Shapes where
  sub := W.pre
  quot := W.post
  move := W.transport

def shellBox : W.shell.Box W.shell W.shell where
  box := fun A B => (A : W.C.Ob) * B
  ok := Bundle.mul
  eta_box A B := (W.η.splits.split_on A B).src.symm.trans <|
    congrArg Arr.src (Sheet.Map.StrictMul.split_id A B
      (W.η.dom_all _) (W.η.dom_all _))

@[simp] theorem shell_ok : W.shell.Ok = W.Bundle := rfl

@[simp] theorem shell_eta : W.shell.η = W.η.ob := rfl

@[simp] theorem shell_plus : W.shell.plus = (((Sheet.HasPlus.plus · ·)) : W.C.Ob → _ → _) := rfl

@[simp] theorem chart_D : W.chart.D = W.D := rfl

@[simp] theorem chart_reg : W.chart.Reg = W.Reg := rfl

@[simp] theorem chart_deg : W.chart.deg = W.deg := rfl

@[simp] theorem chart_slope : W.chart.slope = W.slope := rfl

@[simp] theorem shapes_sub : W.shapes.sub = W.pre := rfl

@[simp] theorem shapes_quot : W.shapes.quot = W.post := rfl

@[simp] theorem shapes_move : W.shapes.move = W.transport := rfl

@[simp] theorem shellBox_box : W.shellBox.box = ((· * ·) : W.C.Ob → _ → _) := rfl

class ChartTheory : Prop where
  chart_law (W : Coh) [W.Strict] : W.chart.Law
  chart_full (W : Coh) [W.Strict] : W.chart.Full W.shapes
  chart_closed (W : Coh) [W.Strict] [W.Metric] : W.chart.Closed
  chart_monoidal (W : Coh) [W.Strict] :
    W.chart.Monoidal W.shellBox (1 : W.C.Ob)
  chart_integral (W : Coh) [W.Strict] {A B g} :
    W.chart.Integral A B g ↔ W.Integral A B g
  chart_tight (W : Coh) [W.Strict] {A B g} :
    W.chart.Tight A B g ↔ W.Integral A B g ∧ W.Saturated B (W.lift A B g).im
  chart_isom_eq (W : Coh) [W.Strict] {A B} :
    W.chart.Isom A B (W.η.ob A).id → A = B
export PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.ChartTheory
  (chart_law chart_full chart_closed chart_monoidal chart_integral chart_tight chart_isom_eq)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C09.Chart.Basic.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Sheet Sheet.Ob Sheet.Arr
variable {G : Sheet}
namespace Chart
variable {S : Shell G} {c : Chart S ℝ} {A B : S.F} {X Y : G.Cut} {f : G.Arr}
namespace Law
variable (hc : c.Law)
include hc

theorem bot (a : S.Ok A) : c.Reg A ⊥ := (hc.law a).bot

theorem deg_bot (a : S.Ok A) : c.deg A ⊥ = 0 := (hc.law a).deg_bot

theorem inf (hx : c.Reg A X) (hy : c.Reg A Y) : c.Reg A (X ⊓ Y) :=
  (hc.law (hc.ok hx)).inf hx hy

theorem sup (hx : c.Reg A X) (hy : c.Reg A Y) : c.Reg A (X ⊔ Y) :=
  (hc.law (hc.ok hx)).sup hx hy

theorem supermod (hx : c.Reg A X) (hy : c.Reg A Y) :
    c.deg A X + c.deg A Y ≤ c.deg A (X ⊓ Y) + c.deg A (X ⊔ Y) :=
  (hc.law (hc.ok hx)).supermod hx hy

theorem box (hx : c.Reg A X) (hy : c.Reg B Y) :
    c.Reg (S.plus A B) ((S.η A).box (S.η B) X Y) :=
  (hc.reg_box_iff (hc.ok hx) (hc.ok hy) (hc.le hx) (hc.le hy)).mpr ⟨hx,hy⟩

theorem d_plus (a : S.Ok A) (b : S.Ok B) : c.d (S.plus A B) = c.d A + c.d B := by
  rw [d, S.eta_plus, ← box_full_fullP, hc.deg_box (hc.full a) (hc.full b)]
  rfl

theorem separate_left (a : S.Ok A) (b : S.Ok B) (hx : c.Reg (S.plus A B) X) :
    c.Reg A (((S.η A).inl (S.η B)).comap X) ∧
    c.Reg B (((S.η A).snd (S.η B)).map X) ∧
    c.deg (S.plus A B) X ≤ c.deg A (((S.η A).inl (S.η B)).comap X) +
      c.deg B (((S.η A).snd (S.η B)).map X) := by
  let U := ((S.η A).inl (S.η B)).comap X
  let V := ((S.η A).snd (S.η B)).map X
  let I := (S.η A).box (S.η B) (S.η A).full ⊥
  have le : X ≤ ((Sheet.HasPlus.plus (S.η A) (S.η B))).full := S.eta_plus A B ▸ hc.le hx
  have e : I ⊓ X = (S.η A).box (S.η B) U ⊥ := by
    rw [box_bot_right, map_comap, im_inl]
  have e' : I ⊔ X = (S.η A).box (S.η B) (S.η A).full V := by
    rw [box_full_left, comap_map, src_sndP, inf_eq_left.mpr le, ker_snd]
  have h : c.Reg (S.plus A B) I := hc.box (hc.full a) (hc.bot b)
  have hu : c.Reg A U :=
    ((hc.reg_box_iff a b (comap_le_full ..) bot_le).mp (e ▸ hc.inf h hx)).1
  have hv : c.Reg B V :=
    ((hc.reg_box_iff a b le_rfl (map_le_full ..)).mp (e' ▸ hc.sup h hx)).2
  refine ⟨hu, hv, ?_⟩
  have d := hc.supermod h hx
  rw [e, e', hc.deg_box hu (hc.bot b), hc.deg_box (hc.full a) hv,
    hc.deg_box (hc.full a) (hc.bot b)] at d
  change c.deg _ _ ≤ c.deg A U + c.deg B V
  linear_combination d

theorem separate_right (a : S.Ok A) (b : S.Ok B) (hx : c.Reg (S.plus A B) X) :
    c.Reg A (((S.η A).fst (S.η B)).map X) ∧
    c.Reg B (((S.η A).inr (S.η B)).comap X) ∧
    c.deg (S.plus A B) X ≤ c.deg A (((S.η A).fst (S.η B)).map X) +
      c.deg B (((S.η A).inr (S.η B)).comap X) := by
  let U := ((S.η A).fst (S.η B)).map X
  let V := ((S.η A).inr (S.η B)).comap X
  let I := (S.η A).box (S.η B) ⊥ (S.η B).full
  have le : X ≤ ((Sheet.HasPlus.plus (S.η A) (S.η B))).full := S.eta_plus A B ▸ hc.le hx
  have e : I ⊓ X = (S.η A).box (S.η B) ⊥ V := by
    rw [box_bot_left, map_comap, im_inr]
  have e' : I ⊔ X = (S.η A).box (S.η B) U (S.η B).full := by
    rw [box_full_right, comap_map, src_fstP, inf_eq_left.mpr le, ker_fst]
  have h : c.Reg (S.plus A B) I := hc.box (hc.bot a) (hc.full b)
  have hv : c.Reg B V :=
    ((hc.reg_box_iff a b bot_le (comap_le_full ..)).mp (e ▸ hc.inf h hx)).2
  have hu : c.Reg A U :=
    ((hc.reg_box_iff a b (map_le_full ..) le_rfl).mp (e' ▸ hc.sup h hx)).1
  refine ⟨hu, hv, ?_⟩
  have d := hc.supermod h hx
  rw [e, e', hc.deg_box (hc.bot a) hv, hc.deg_box hu (hc.full b),
    hc.deg_box (hc.bot a) (hc.full b)] at d
  change c.deg _ _ ≤ c.deg A U + c.deg B V
  linear_combination d
end Law

theorem deg_graph (c : Chart S ℝ) (A B) (f : G.Arr) :
    c.deg (S.plus A B) f.graph = c.d A - c.pole A B f :=
  (sub_sub_cancel _ _).symm

theorem Integral.deg_graph (hf : c.Integral A B f) :
    c.deg (S.plus A B) f.graph = c.d A := by
  rw [c.deg_graph, hf.pole_eq, sub_zero]

theorem Rational.integral_iff (hf : c.Rational A B f) :
    c.Integral A B f ↔ c.pole A B f = 0 :=
  ⟨Integral.pole_eq, (⟨hf, ·⟩)⟩
namespace Rational
variable (hf : c.Rational A B f) (hc : c.Law)
include hf hc

theorem deg_graph_le : c.deg (S.plus A B) f.graph ≤ c.d A := by
  have h := (hc.separate_right hf.ok_src hf.ok_tgt hf.reg).2.2
  erw [hf.on.isGraph.total, hf.on.isGraph.single, hc.deg_bot hf.ok_tgt, add_zero] at h
  exact h

theorem pole_nonneg : 0 ≤ c.pole A B f := sub_nonneg.mpr (hf.deg_graph_le hc)

theorem integral_of_nonpos (h : c.pole A B f ≤ 0) : c.Integral A B f :=
  ⟨hf, h.antisymm (hf.pole_nonneg hc)⟩

theorem integral_of_le (h : c.d A ≤ c.deg (S.plus A B) f.graph) :
    c.Integral A B f :=
  hf.integral_of_nonpos hc (sub_nonpos.mpr h)

theorem map (hx : c.Reg A X) : c.Reg B (f.map X) := by
  have h := hc.inf hf.reg (hc.box hx (hc.full hf.ok_tgt))
  rw [box_full_right] at h
  rw [f.map_via_graph, hf.on.src, hf.on.tgt]
  exact (hc.separate_left hf.ok_src hf.ok_tgt h).2.1

theorem comap (hy : c.Reg B Y) : c.Reg A (f.comap Y) := by
  have h := hc.inf hf.reg (hc.box (hc.full hf.ok_src) hy)
  rw [box_full_left] at h
  rw [f.comap_via_graph, hf.on.src, hf.on.tgt]
  exact (hc.separate_right hf.ok_src hf.ok_tgt h).1

theorem im : c.Reg B f.im :=
  (map_full hf.on.src) ▸ hf.map hc (hc.full hf.ok_src)

theorem ker : c.Reg A f.ker :=
  hf.comap hc (hc.bot hf.ok_tgt)

theorem deg_part (hx : c.Reg A X) :
    c.deg A X - c.pole A B f ≤ c.deg (S.plus A B)
      (f.graph ⊓ ((S.η A).fst (S.η B)).comap X) := by
  have h := hc.supermod hf.reg (hc.box hx (hc.full hf.ok_tgt))
  have e := comap_sup_map ((S.η A).fst (S.η B)) X f.graph
  erw [hf.on.isGraph.total, sup_eq_right.mpr (hc.le hx), comap_full (tgt_fst ..), src_fstP,
    inf_eq_left.mpr hf.on.graph_le_full, sup_comm] at e
  erw [hc.deg_box hx (hc.full hf.ok_tgt), box_full_right, ← e,
    ← box_full_fullP, hc.deg_box (hc.full hf.ok_src) (hc.full hf.ok_tgt)] at h
  unfold pole d
  linear_combination h

theorem deg_le (hx : c.Reg A X) (hy : c.Reg B Y) :
    c.deg A X + c.deg B Y - c.pole A B f ≤
      c.deg A (X ⊓ f.comap Y) + c.deg B (f.map X ⊔ Y) := by
  let s := (S.η A).snd (S.η B)
  let p := (S.η A).fst (S.η B)
  let Gx := f.graph ⊓ p.comap X
  have hg : c.Reg (S.plus A B) Gx := by
    unfold Gx p
    rw [← box_full_right]
    exact hc.inf hf.reg (hc.box hx (hc.full hf.ok_tgt))
  have hy' : c.Reg (S.plus A B) (s.comap Y) := by
    unfold s
    rw [← box_full_left]
    exact hc.box (hc.full hf.ok_src) hy
  have proj : p.map (Gx ⊓ s.comap Y) = X ⊓ f.comap Y := by
    rw [inf_right_comm, map_inf_comap, f.comap_via_graph, hf.on.src, hf.on.tgt, inf_comm]
  have join : Gx ⊔ s.comap Y = s.comap (f.map X ⊔ Y) := by
    have le : Gx ≤ s.src.full := inf_le_left.trans hf.on.graph_le_full
    have e : f.map X = s.map Gx := by rw [f.map_via_graph, hf.on.src, hf.on.tgt]
    rw [sup_comm (f.map X), e, comap_sup_map, inf_eq_left.mpr le, sup_comm]
  have sec : ((S.η A).inr (S.η B)).comap (Gx ⊓ s.comap Y) = ⊥ := by
    rw [comap_inf, comap_inf, hf.on.isGraph.single, bot_inf_eq, bot_inf_eq]
  have H := hc.supermod hg hy'
  have e {Z} (hz : c.Reg B Z) :
      c.deg (S.plus A B) (s.comap Z) = c.d A + c.deg B Z := by
    unfold s
    rw [← box_full_left, hc.deg_box (hc.full hf.ok_src) hz]
    rfl
  rw [join, e hy, e (hc.sup (hf.map hc hx) hy)] at H
  have H' := (hc.separate_right hf.ok_src hf.ok_tgt (hc.inf hg hy')).2.2
  rw [sec, hc.deg_bot hf.ok_tgt, proj] at H'
  linear_combination H + H' + hf.deg_part hc hx

theorem deg_map (hx : c.Reg A X) :
    c.deg A X - c.pole A B f ≤ c.deg A (X ⊓ f.ker) + c.deg B (f.map X) := by
  have h := hf.deg_le hc hx (hc.bot hf.ok_tgt)
  rwa [hc.deg_bot hf.ok_tgt, add_zero, sup_bot_eq] at h

theorem deg_map_mono (hm : f.Mono) (hx : c.Reg A X) :
    c.deg A X - c.pole A B f ≤ c.deg B (f.map X) := by
  have h := hf.deg_map hc hx
  rwa [hm.ker, inf_bot_eq, hc.deg_bot hf.ok_src, zero_add] at h

theorem deg_comap (hy : c.Reg B Y) :
    c.d A + c.deg B Y - c.pole A B f ≤ c.deg A (f.comap Y) + c.deg B (f.im ⊔ Y) := by
  have h := hf.deg_le hc (hc.full hf.ok_src) hy
  rwa [map_full hf.on.src, inf_eq_right.mpr (hc.le (hf.comap hc hy))] at h

theorem deg_ker_im_ge :
    c.d A - c.pole A B f ≤ c.deg A f.ker + c.deg B f.im := by
  have h := hf.deg_map hc (hc.full hf.ok_src)
  rwa [map_full hf.on.src, inf_eq_right.mpr (hc.le (hf.ker hc))] at h
end Rational
namespace Integral
variable (hf : c.Integral A B f) (hc : c.Law)
include hf hc

theorem deg_le (hx : c.Reg A X) (hy : c.Reg B Y) :
    c.deg A X + c.deg B Y ≤
      c.deg A (X ⊓ f.comap Y) + c.deg B (f.map X ⊔ Y) := by
  simpa only [hf.pole_eq, sub_zero] using hf.toRational.deg_le hc hx hy

theorem deg_map (hx : c.Reg A X) :
    c.deg A X ≤ c.deg A (X ⊓ f.ker) + c.deg B (f.map X) := by
  simpa only [hf.pole_eq, sub_zero] using hf.toRational.deg_map hc hx

theorem deg_map_mono (hm : f.Mono) (hx : c.Reg A X) :
    c.deg A X ≤ c.deg B (f.map X) := by
  simpa only [hf.pole_eq, sub_zero] using hf.toRational.deg_map_mono hc hm hx

theorem deg_comap (hy : c.Reg B Y) :
    c.d A + c.deg B Y ≤ c.deg A (f.comap Y) + c.deg B (f.im ⊔ Y) := by
  simpa only [hf.pole_eq, sub_zero] using hf.toRational.deg_comap hc hy

theorem deg_ker_im_ge :
    c.d A ≤ c.deg A f.ker + c.deg B f.im := by
  simpa only [hf.pole_eq, sub_zero] using hf.toRational.deg_ker_im_ge hc

theorem deg_im_mono (hm : f.Mono) : c.d A ≤ c.deg B f.im :=
  map_full hf.on.src ▸ hf.deg_map_mono hc hm (hc.full hf.ok_src)

theorem d_le (hi : f.Iso) : c.d A ≤ c.d B := by
  have h := hf.deg_im_mono hc hi.mono
  rwa [hi.epi.im, hf.on.tgt] at h

theorem tight_of_le (h : c.deg A f.ker + c.deg B f.im ≤ c.d A) :
    c.Tight A B f :=
  ⟨hf, h.antisymm (hf.deg_ker_im_ge hc)⟩

theorem tight_mono (hm : f.Mono) (h : c.deg B f.im ≤ c.d A) :
    c.Tight A B f := by
  apply hf.tight_of_le hc
  rwa [hm.ker, hc.deg_bot hf.ok_src, zero_add]

theorem tight_epi (he : f.Epi) (h : c.deg A f.ker + c.d B ≤ c.d A) :
    c.Tight A B f := by
  apply hf.tight_of_le hc
  rwa [he.im, hf.on.tgt]

theorem isom (hi : f.Iso) (h : c.d B ≤ c.d A) :
    c.Isom A B f := by
  refine ⟨hf.tight_mono hc hi.mono ?_, hi⟩
  rwa [hi.epi.im, hf.on.tgt]
end Integral
namespace Tight
variable (hf : c.Tight A B f) (hc : c.Law)
include hf hc

theorem deg_comap (hy : c.Reg B Y) (le : Y ≤ f.im) :
    c.deg A (f.comap Y) = c.deg A f.ker + c.deg B Y := by
  refine le_antisymm ?_ ?_
  · have h := hf.toIntegral.deg_map hc (hf.comap hc hy)
    rwa [map_comap_of_le le, inf_eq_right.mpr (ker_le_comap ..)] at h
  · have h := hf.toIntegral.deg_comap hc hy
    rw [sup_eq_left.mpr le, ← hf.deg_ker_im] at h
    linear_combination h

theorem deg_comap_epi (he : f.Epi) (hy : c.Reg B Y) :
    c.deg A (f.comap Y) = c.deg A f.ker + c.deg B Y :=
  hf.deg_comap hc hy (by rw [he.im, hf.on.tgt]; exact hc.le hy)

theorem deg_map (hx : c.Reg A X) (le : f.ker ≤ X) :
    c.deg B (f.map X) = c.deg A X - c.deg A f.ker := by
  have h := hf.deg_comap hc (hf.map hc hx) (map_le_im ..)
  rw [comap_map_of_le le (hf.on.src.symm ▸ hc.le hx)] at h
  exact (sub_eq_of_eq_add' h).symm

theorem deg_map_mono (hm : f.Mono) (hx : c.Reg A X) :
    c.deg B (f.map X) = c.deg A X := by
  rw [hf.deg_map hc hx (hm.ker.symm ▸ bot_le), hm.ker, hc.deg_bot hf.ok_src, sub_zero]

theorem deg_im_mono (hm : f.Mono) : c.deg B f.im = c.d A := by
  have h := hf.deg_ker_im
  rwa [hm.ker, hc.deg_bot hf.ok_src, zero_add] at h

omit hc in
theorem deg_ker_epi (he : f.Epi) : c.deg A f.ker = c.d A - c.d B := by
  have h := hf.deg_ker_im
  rw [he.im, hf.on.tgt] at h
  exact eq_sub_of_add_eq h
end Tight
namespace Rational
variable (hf : c.Rational A B f) (hc : c.Law)
include hf hc

theorem reg_map_iff (lo : f.ker ≤ X) (hi : X ≤ (S.η A).full) :
    c.Reg B (f.map X) ↔ c.Reg A X :=
  ⟨fun h => comap_map_of_le lo (hf.on.src.symm ▸ hi) ▸ hf.comap hc h, hf.map hc⟩

theorem reg_map_mono (hm : f.Mono) (hi : X ≤ (S.η A).full) :
    c.Reg B (f.map X) ↔ c.Reg A X :=
  hf.reg_map_iff hc (hm.ker.symm ▸ bot_le) hi

theorem reg_comap_iff (hi : Y ≤ f.im) :
    c.Reg A (f.comap Y) ↔ c.Reg B Y :=
  ⟨fun h => map_comap_of_le hi ▸ hf.map hc h, hf.comap hc⟩

theorem reg_comap_epi (he : f.Epi) (hi : Y ≤ (S.η B).full) :
    c.Reg A (f.comap Y) ↔ c.Reg B Y :=
  hf.reg_comap_iff hc (by rw [he.im, hf.on.tgt]; exact hi)
end Rational
namespace Isom
variable (hf : c.Isom A B f) (hc : c.Law)
include hf hc

theorem deg_map (hx : c.Reg A X) :
    c.deg B (f.map X) = c.deg A X :=
  hf.deg_map_mono hc hf.iso.mono hx

theorem deg_comap (hy : c.Reg B Y) :
    c.deg A (f.comap Y) = c.deg B Y := by
  rw [hf.deg_comap_epi hc hf.iso.epi hy, hf.iso.mono.ker,
    hc.deg_bot hf.ok_src, zero_add]

theorem d_eq : c.d B = c.d A := by
  have h := hf.deg_im_mono hc hf.iso.mono
  rwa [hf.iso.epi.im, hf.on.tgt] at h

theorem toMatch : c.Match A B f :=
  ⟨hf.ok_src, hf.ok_tgt, hf.on, hf.iso,
    fun h => (hf.reg_map_mono hc hf.iso.mono h).symm, hf.deg_map hc⟩
end Isom
namespace Corr
variable {T R : Shell G} {e : Chart T ℝ} {e' : Chart R ℝ} {D : T.F} {E : R.F}
  (hf : c.Corr e A D f)
include hf

theorem map (hc : c.Law) (hx : c.Reg A X) :
    e.Reg D (f.map X) :=
  (hf.iff (hc.le hx)).mp hx

theorem reg_comap_iff (hy : Y ≤ (T.η D).full) :
    c.Reg A (f.comap Y) ↔ e.Reg D Y := by
  rw [hf.iff (hf.on.src ▸ comap_le_full ..),
    map_comap_of_le (by rw [hf.iso.epi.im, hf.on.tgt]; exact hy)]

theorem comap (he : e.Law) (hy : e.Reg D Y) :
    c.Reg A (f.comap Y) :=
  (hf.reg_comap_iff (he.le hy)).mpr hy

theorem deg_comap (he : e.Law) (hy : e.Reg D Y) :
    c.deg A (f.comap Y) = e.deg D Y := by
  rw [← hf.eq (hf.comap he hy),
    map_comap_of_le (by rw [hf.iso.epi.im, hf.on.tgt]; exact he.le hy)]

theorem d_eq (hc : c.Law) : e.d D = c.d A := by
  have h := hf.eq (hc.full hf.ok_src)
  rwa [map_full hf.on.src, hf.iso.epi.im, hf.on.tgt] at h

theorem inv (he : e.Law) : e.Corr c D A f.inv := by
  have := hf.on
  refine ⟨hf.ok_tgt, hf.ok_src, by exact on_iff.mpr ⟨Eq.trans (src_inv f) (on_iff.mp this).right, Eq.trans (tgt_inv f) (on_iff.mp this).left⟩, hf.iso.inv, ?_, ?_⟩
  · intro Y hy
    rw [hf.iso.map_inv, hf.reg_comap_iff hy]
  · intro Y hy
    rw [hf.iso.map_inv, hf.deg_comap he hy]

theorem trans (hc : c.Law) {g} (hg : e.Corr e' D E g) :
    c.Corr e' A E ((Sheet.Arr.comp g f)) := by
  have := hf.on
  have := hg.on
  refine ⟨hf.ok_src, hg.ok_tgt, by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp g f) (on_iff.mp this_1).left, Eq.trans (tgt_comp g f) (on_iff.mp this).right⟩), hg.iso.comp hf.iso (by (expose_names; exact Eq.trans (on_iff.mp this_1).right (Eq.symm (on_iff.mp this).left))), ?_, ?_⟩
  · intro X hx
    rw [map_comp, ← hg.iff (by (expose_names; exact le_trans (map_le_full f X) (Eq.mpr (congrArg (fun x => x.full ≤ (T.η D).full) (on_iff.mp this_1).right) (le_refl (T.η D).full)))), hf.iff hx]
  · intro X hx
    rw [map_comp, hg.eq (hf.map hc hx), hf.eq hx]
end Corr

theorem Law.isom_id (hc : c.Law) (a : S.Ok A) : c.Isom A A (S.η A).id :=
  (hc.integral_id a).isom hc (iso_id _) le_rfl

theorem Law.match_id (hc : c.Law) (a : S.Ok A) : c.Match A A (S.η A).id :=
  (hc.isom_id a).toMatch hc
section Id
variable {T : Shell G} {e : Chart T ℝ} {D : T.F} {Z : G.Ob}

theorem Law.corr_id (hc : c.Law) (a : S.Ok A) (d : T.Ok D)
    (hz : S.η A = Z) (hz' : T.η D = Z)
    (hs : (c.D A).Same (e.D D)) :
    c.Corr e A D Z.id := by
  subst Z
  refine ⟨a, d, by exact on_iff.mpr ⟨src_id (S.η A), Eq.trans (tgt_id (S.η A)) (Eq.symm hz')⟩, iso_id _, ?_, ?_⟩
  · intro X hx
    rw [map_id, inf_eq_left.mpr hx]
    exact hs.iff _
  · intro X hx
    rw [map_id, inf_eq_left.mpr (hc.le hx)]
    exact (hs.eq hx).symm

theorem Corr.same (h : c.Corr e A D Z.id) (hc : c.Law) (he : e.Law) :
    (c.D A).Same (e.D D) := by
  have sz : Z = S.η A := h.on.src
  have tz : Z = T.η D := h.on.tgt
  refine ⟨fun X => ⟨fun hx => ?_, fun hx => ?_⟩, fun {X} hx => ?_⟩
  · have m := h.map hc hx
    rwa [map_id, sz, inf_eq_left.mpr (hc.le hx)] at m
  · have m := h.comap he hx
    rwa [comap_id, tz, inf_eq_left.mpr (he.le hx)] at m
  · have m := (h.eq hx).symm
    rwa [map_id, sz, inf_eq_left.mpr (hc.le hx)] at m

theorem Isom.same (h : c.Isom A B Z.id) (hc : c.Law) :
    (c.D A).Same (c.D B) :=
  (h.toMatch hc).same hc hc
end Id
end Chart
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C09.Chart.Relax.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Filter Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter Topology Sheet
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {G : Sheet} {Gi : ι → Sheet} [∀ i, (Gi i).Length] {F : (UP U Gi).Map G}
  {S : Shell G} {Si : ∀ i, Shell (Gi i)}

abbrev Shell.Links (S : Shell G) (Si : ∀ i, Shell (Gi i)) (F : (UP U Gi).Map G) :=
  S.F → (∀ i, (Si i).F) → F.UPLink → Prop

structure Shell.Linked (L : S.Links Si F) : Prop where
  ok {A a l} : L A a l → S.Ok A
  ev {A a l} : L A a l → ∀ᶠ i in U, (Si i).Ok (a i)
  src {A a l} : L A a l → ∀ᶠ i in U, l.src i = (Si i).η (a i)
  tgt {A a l} : L A a l → l.tgt = S.η A
  exists_link {A} : S.Ok A → ∃ a l, L A a l
  plus {A a l B b m} : L A a l → L B b m →
    L (S.plus A B) (fun i => (Si i).plus (a i) (b i)) (l.plus m)
namespace Chart
variable [F.PP] (c : Chart S ℝ) (ci : ∀ i, Chart (Si i) ℝ)

abbrev Recover (A : S.F) (a : ∀ i, (Si i).F) (l : F.UPLink) :=
  Deg.Recover U l.Cut (fun i => (ci i).D (a i)) (c.D A)

structure Relax (L : S.Links Si F) : Prop extends Shell.Linked L where
  laws : ∀ᶠ i in U, (ci i).Law
  ok_of_reg {A X} : c.Reg A X → S.Ok A
  relax {A a l} : L A a l →
    Deg.Relax U l.Cut (fun i => (ci i).D (a i)) (c.D A)
  recover_bot {A a l} : L A a l → c.Recover ci A a l ⊥ ⊥
  recover_full {A a l} : L A a l →
    c.Recover ci A a l (fun i => ((Si i).η (a i)).full) (S.η A).full
namespace Relax
variable {c ci} {L : S.Links Si F} (h : c.Relax ci L)
  {A B : S.F} {a b : ∀ i, (Si i).F} {l m n : F.UPLink}
  {X Y : G.Cut}
  {fs : ∀ i, (Gi i).Arr} {f : G.Arr}
include h
open Sheet.Ob Sheet.Arr Sheet.Map.UPLink

theorem tendsto_d (ha : L A a l) :
    Tendsto (fun i => (ci i).d (a i)) U (𝓝 (c.d A)) :=
  (h.recover_full ha).lim

theorem upper (ha : L A a l) (hx : c.Reg A X) :
    ∃ xs, c.Recover ci A a l xs X :=
  (h.relax ha).upper hx

theorem le (hx : c.Reg A X) : X ≤ (S.η A).full := by
  obtain ⟨_, _, ha⟩ := h.exists_link (h.ok_of_reg hx)
  obtain ⟨_, hr⟩ := h.upper ha hx
  rw [← h.tgt ha]
  exact hr.rep.le_full

theorem deg_law (ha : S.Ok A) : (c.D A).Law := by
  obtain ⟨a, l, ha⟩ := h.exists_link ha
  exact (h.relax ha).law
    ⟨fun x y => x.sup y, fun x y => x.inf y⟩
    ((h.laws.and (h.ev ha)).mono fun _ hi => hi.1.law hi.2)
    (h.recover_bot ha)

private theorem separate (oa : S.Ok A) (ob : S.Ok B) (hx : c.Reg (S.plus A B) X) :
    c.Reg A (((S.η A).fst (S.η B)).map X) ∧
    c.Reg B (((S.η A).inr (S.η B)).comap X) ∧
    c.deg (S.plus A B) X ≤ c.deg A (((S.η A).fst (S.η B)).map X) +
      c.deg B (((S.η A).inr (S.η B)).comap X) := by
  obtain ⟨a, l, ha⟩ := h.exists_link oa
  obtain ⟨b, m, hb⟩ := h.exists_link ob
  obtain ⟨xs, hr⟩ := h.upper (h.plus ha hb) hx
  rw [← h.tgt ha, ← h.tgt hb]
  have ev := ((h.ev ha).and ((h.ev hb).and (hr.ev.and h.laws))).mono
    (fun _ hi => hi.2.2.2.separate_right hi.1 hi.2.1 hi.2.2.1)
  have src := (h.src ha).and (h.src hb)
  refine And.imp_right (And.imp_right And.left) <| (h.relax ha).lower_two (h.relax hb)
    ((Arr.fst l m).map hr.rep) ((Arr.inr l m).comap hr.rep) ?_ ?_ hr.lim ?_
  all_goals
    filter_upwards [ev, src] with i hi si
    rw [si.1, si.2]
  · exact hi.1
  · exact hi.2.1
  · exact hi.2.2

private theorem of_box (oa : S.Ok A) (ob : S.Ok B)
    (lx : X ≤ (S.η A).full) (ly : Y ≤ (S.η B).full)
    (r : c.Reg (S.plus A B) ((S.η A).box (S.η B) X Y)) :
    c.Reg A X ∧ c.Reg B Y ∧
      c.deg (S.plus A B) ((S.η A).box (S.η B) X Y) ≤ c.deg A X + c.deg B Y := by
  have s := h.separate oa ob r
  rwa [map_fst_box, comap_inr_box, inf_eq_left.mpr lx, inf_eq_left.mpr ly] at s

private theorem box (hx : c.Reg A X) (hy : c.Reg B Y) :
    c.Reg (S.plus A B) ((S.η A).box (S.η B) X Y) ∧
      c.deg (S.plus A B) ((S.η A).box (S.η B) X Y) = c.deg A X + c.deg B Y := by
  have oa := h.ok_of_reg hx
  have ob := h.ok_of_reg hy
  obtain ⟨a, l, ha⟩ := h.exists_link oa
  obtain ⟨b, m, hb⟩ := h.exists_link ob
  obtain ⟨xs, rx⟩ := h.upper ha hx
  obtain ⟨ys, ry⟩ := h.upper hb hy
  have r := rx.rep.box ry.rep
  rw [h.tgt ha, h.tgt hb] at r
  have ev := ((h.src ha).and (h.src hb)).and (h.laws.and (rx.ev.and ry.ev))
  obtain ⟨reg, ge⟩ := (h.relax (h.plus ha hb)).lower r
    (by
      filter_upwards [ev] with i hi
      rw [hi.1.1, hi.1.2]
      exact hi.2.1.box hi.2.2.1 hi.2.2.2)
    ((rx.lim.add ry.lim).congr' (by
      filter_upwards [ev] with i hi
      rw [hi.1.1, hi.1.2]
      exact (hi.2.1.deg_box hi.2.2.1 hi.2.2.2).symm))
  exact ⟨reg, ge.antisymm' (h.of_box oa ob (h.le hx) (h.le hy) reg).2.2⟩
section Corr
variable {T : Shell G} {Ti : ∀ i, Shell (Gi i)} {c' : Chart T ℝ}
  {ci' : ∀ i, Chart (Ti i) ℝ} {L' : T.Links Ti F} (h' : c'.Relax ci' L')
  {B : T.F} {b : ∀ i, (Ti i).F}
include h'

theorem corr (ha : L A a l) (hb : L' B b m) (p : l.Arr m fs f)
    (ev : ∀ᶠ i in U, (ci i).Corr (ci' i) (a i) (b i) (fs i)) :
    c.Corr c' A B f := by
  have on : (Sheet.Arr.On f (S.η A) (T.η B)) := by rw [← h.tgt ha, ← h'.tgt hb]; exact p.on
  have iso := p.iso (ev.mono fun _ hi => hi.iso)
  have fwd {X} (hx : c.Reg A X) : c'.Reg B (f.map X) ∧ c.deg A X ≤ c'.deg B (f.map X) := by
    obtain ⟨_, rx⟩ := h.upper ha hx
    exact (h'.relax hb).lower (p.map rx.rep)
      (((ev.and h.laws).and rx.ev).mono fun _ hi => hi.1.1.map hi.1.2 hi.2)
      (rx.lim.congr' ((ev.and rx.ev).mono fun _ hi => (hi.1.eq hi.2).symm))
  have rev {X} (lx : X ≤ (S.η A).full) (hy : c'.Reg B (f.map X)) :
      c.Reg A X ∧ c'.deg B (f.map X) ≤ c.deg A X := by
    obtain ⟨_, ry⟩ := h'.upper hb hy
    have ev' := ev.and (h'.laws.and ry.ev)
    have rep := p.comap ry.rep
    rw [Arr.comap_map, iso.mono.ker, on.src, inf_eq_left.mpr lx, bot_sup_eq] at rep
    exact (h.relax ha).lower rep
      (ev'.mono fun _ hi => hi.1.comap hi.2.1 hi.2.2)
      (ry.lim.congr' (ev'.mono fun _ hi => (hi.1.deg_comap hi.2.1 hi.2.2).symm))
  exact ⟨h.ok ha, h'.ok hb, on, iso,
    fun lx => ⟨fun hx => (fwd hx).1, fun hy => (rev lx hy).1⟩,
    fun hx => (fwd hx).2.antisymm' (rev (h.le hx) (fwd hx).1).2⟩
end Corr

theorem match_of (ha : L A a l) (hb : L B b m) (p : l.Arr m fs f)
    (ev : ∀ᶠ i in U, (ci i).Match (a i) (b i) (fs i)) :
    c.Match A B f :=
  h.corr h ha hb p ev

theorem rational (ha : L A a l) (hb : L B b m) (p : l.Arr m fs f)
    (ev : ∀ᶠ i in U, (ci i).Rational (a i) (b i) (fs i))
    {r : ι → ℝ} {s : ℝ} (lim : Tendsto r U (𝓝 s))
    (le : ∀ᶠ i in U, (ci i).pole (a i) (b i) (fs i) ≤ r i) :
    c.Rational A B f ∧ c.pole A B f ≤ s := by
  have on : (Sheet.Arr.On f (S.η A) (S.η B)) := by rw [← h.tgt ha, ← h.tgt hb]; exact p.on
  obtain ⟨reg, ge⟩ := (h.relax (h.plus ha hb)).lower_bound p.graph
    (ev.mono fun _ hi => hi.reg) ((h.tendsto_d ha).sub lim)
    (le.mono fun _ hi => sub_le_comm.mp hi)
  exact ⟨⟨h.ok ha, h.ok hb, on, reg⟩, sub_le_comm.mp ge⟩

theorem integral (ha : L A a l) (hb : L B b m) (p : l.Arr m fs f)
    (ev : ∀ᶠ i in U, (ci i).Integral (a i) (b i) (fs i)) :
    c.Integral A B f := by
  obtain ⟨rat, le⟩ := h.rational ha hb p (ev.mono fun _ hi => hi.toRational)
    tendsto_const_nhds (ev.mono fun _ hi => hi.pole_eq.le)
  have ge := (h.separate rat.ok_src rat.ok_tgt rat.reg).2.2
  rw [rat.on.isGraph.total, rat.on.isGraph.single] at ge
  have db : c.deg B ⊥ = 0 := (h.deg_law rat.ok_tgt).deg_bot
  rw [db, add_zero] at ge
  exact ⟨rat, le.antisymm (sub_nonneg.mpr ge)⟩

theorem law : c.Law where
  ok := h.ok_of_reg
  le := h.le
  law := h.deg_law
  full oa := by
    obtain ⟨_, _, ha⟩ := h.exists_link oa
    exact (h.recover_full ha).reg
  reg_box_iff oa ob lx ly :=
    ⟨fun r => ⟨(h.of_box oa ob lx ly r).1, (h.of_box oa ob lx ly r).2.1⟩,
      fun hr => (h.box hr.1 hr.2).1⟩
  deg_box hx hy := (h.box hx hy).2
  match_swap oa ob := by
    obtain ⟨a, l, ha⟩ := h.exists_link oa
    obtain ⟨b, m, hb⟩ := h.exists_link ob
    rw [← h.tgt ha, ← h.tgt hb]
    refine h.match_of (h.plus ha hb) (h.plus hb ha)
      ((Arr.snd l m).pair (Arr.fst l m)) ?_
    filter_upwards [h.src ha, h.src hb, h.ev ha, h.ev hb, h.laws] with i sa sb ua ub hi
    rw [sa,sb]
    exact hi.match_swap ua ub
  match_assoc oa ob oc := by
    obtain ⟨a, l, ha⟩ := h.exists_link oa
    obtain ⟨b, m, hb⟩ := h.exists_link ob
    obtain ⟨k, n, hk⟩ := h.exists_link oc
    rw [← h.tgt ha, ← h.tgt hb, ← h.tgt hk]
    refine h.match_of (h.plus (h.plus ha hb) hk) (h.plus ha (h.plus hb hk))
      (((Arr.fst l m).comp (Arr.fst _ n)).pair
        (((Arr.snd l m).comp (Arr.fst _ n)).pair (Arr.snd _ n))) ?_
    filter_upwards [h.src ha, h.src hb, h.src hk, h.ev ha, h.ev hb, h.ev hk, h.laws]
      with i sa sb sk ua ub uk hi
    simp only [Map.UPLink.src_plusP, sa, sb, sk]
    exact hi.match_assoc ua ub uk
  match_swap23 oa ob oc := by
    obtain ⟨a, l, ha⟩ := h.exists_link oa
    obtain ⟨b, m, hb⟩ := h.exists_link ob
    obtain ⟨k, n, hk⟩ := h.exists_link oc
    rw [← h.tgt ha, ← h.tgt hb, ← h.tgt hk]
    refine h.match_of (h.plus ha (h.plus hb hk)) (h.plus ha (h.plus hk hb))
      ((Arr.id l).plus ((Arr.snd m n).pair (Arr.fst m n))) ?_
    filter_upwards [h.src ha, h.src hb, h.src hk, h.ev ha, h.ev hb, h.ev hk, h.laws]
      with i sa sb sk ua ub uk hi
    simp only [sa, sb, sk]
    exact hi.match_swap23 ua ub uk
  integral_id oa := by
    obtain ⟨a, l, ha⟩ := h.exists_link oa
    rw [← h.tgt ha]
    refine h.integral ha ha (Arr.id l) ?_
    filter_upwards [h.src ha, h.ev ha, h.laws] with i sa ua hi
    rw [sa]
    exact hi.integral_id ua

theorem isom (ha : L A a l) (hb : L B b m) (p : l.Arr m fs f)
    (ev : ∀ᶠ i in U, (ci i).Isom (a i) (b i) (fs i)) :
    c.Isom A B f :=
  (h.integral ha hb p (ev.mono fun _ hi => hi.toIntegral)).isom h.law
    (p.iso (ev.mono fun _ hi => hi.iso))
    (le_of_tendsto_of_tendsto (h.tendsto_d hb) (h.tendsto_d ha)
      ((ev.and h.laws).mono fun _ hi => (hi.1.d_eq hi.2).le))

theorem tight_iff (ha : L A a l) (hb : L B b m) (p : l.Arr m fs f)
    (ev : ∀ᶠ i in U, (ci i).Tight (a i) (b i) (fs i)) :
    c.Tight A B f ↔
      c.Recover ci A a l (fun i => (fs i).ker) f.ker ∧
      c.Recover ci B b m (fun i => (fs i).im) f.im := by
  constructor
  · intro hf
    exact ((h.relax ha).lower_two (h.relax hb) p.ker p.im
      ((ev.and h.laws).mono fun _ hi => hi.1.ker hi.2)
      ((ev.and h.laws).mono fun _ hi => hi.1.im hi.2)
      (h.tendsto_d ha) (ev.mono fun _ hi => hi.deg_ker_im.ge)).2.2.2 hf.deg_ker_im.le
  · rintro ⟨rk, ri⟩
    exact ⟨h.integral ha hb p (ev.mono fun _ hi => hi.toIntegral),
      tendsto_nhds_unique (rk.lim.add ri.lim)
        ((h.tendsto_d ha).congr' (ev.mono fun _ hi => hi.deg_ker_im.symm))⟩

theorem recover_box (ha : L A a l) (hb : L B b m) {xs ys}
    (rx : c.Recover ci A a l xs X) (ry : c.Recover ci B b m ys Y) :
    c.Recover ci (S.plus A B) (fun i => (Si i).plus (a i) (b i)) (l.plus m)
      (fun i => ((Si i).η (a i)).box ((Si i).η (b i)) (xs i) (ys i))
      ((S.η A).box (S.η B) X Y) := by
  have r := rx.rep.box ry.rep
  rw [h.tgt ha, h.tgt hb] at r
  have ev := h.laws.and (rx.ev.and ry.ev)
  refine ⟨r.congr ?_, h.law.box rx.reg ry.reg,
    ev.mono (fun _ hi => hi.1.box hi.2.1 hi.2.2), ?_⟩
  · filter_upwards [h.src ha, h.src hb] with i sa sb
    rw [sa,sb]
  · change Tendsto _ _ (𝓝 (c.deg _ _))
    rw [h.law.deg_box rx.reg ry.reg]
    exact (rx.lim.add ry.lim).congr'
      (ev.mono fun _ hi => (hi.1.deg_box hi.2.1 hi.2.2).symm)
end Relax
end Chart
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C03.Limit.Kit.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} [∀ i, (W i).Core] {G : Sheet} [G.Length] [G.Tensor]
variable (g : (UP U (fun i => (W i).G)).Map G) [g.PP] [g.Sym]

structure Kit where
  S : Shell G
  c : Chart S ℝ
  P : S.Box S S
  I : S.F
  L : S.Links (fun i => (W i).shell) g
  rel : c.Relax (fun i => (W i).chart) L
  closed : c.Closed
  fr {A a l} : L A a l →
    Deg.FullRelax U (fun i => ((W i).η.ob (a i)).full) (S.η A).full l.Cut
      (fun i => (W i).D (a i)) (c.D A)
  adm {A a l} : L A a l → Adm U W a
  has {a} : Adm U W a → ∀ l, (∀ᶠ i in U, (W i).η.ob (a i) = l.src i) → ∃ A, L A a l
  unit : L I 1 1
  mul {A a l B b m} : L A a l → L B b m → L (P.box A B) (a*b) (l*m)
namespace Raw

structure Frame where
  a : ∀ i, (W i).C.Ob
  l : g.UPLink
  adm : Adm U W a
  eta : ∀ᶠ i in U, (W i).η.ob (a i) = l.src i

omit [g.PP] [g.Sym] [G.Length] [G.Tensor] in
instance : Small.{1} (Frame g) := by
  refine small_of_injective (f := fun x : Frame g => (x.a, x.l.src, x.l.iso)) ?_
  intro x y e
  simp only [Prod.mk.injEq] at e
  have ha := e.1
  have hl : x.l = y.l := Map.UPLink.ext e.2.1 e.2.2
  cases x
  cases y
  congr
variable {g}

def Frame.one : Frame g :=
  ⟨1, 1, Adm.one .., .of_forall fun i => (W i).η.ob_one⟩

def Frame.plus (x y : Frame g) : Frame g :=
  ⟨_, x.l.plus y.l, x.adm.plus y.adm, by
    filter_upwards [x.eta, y.eta] with i xi yi
    rw [(W i).η.ob_plusT, xi, yi]
    rfl⟩

def Frame.mul (x y : Frame g) : Frame g :=
  ⟨_, x.l * y.l, x.adm.mul y.adm, by
    filter_upwards [x.eta, y.eta] with i xi yi
    rw [Pi.mul_apply, (W i).η.ob_mulT, xi, yi]
    rfl⟩
variable (g)

abbrev E := (equivShrink.{1} (Frame g)).symm

def S : Shell G where
  F := Shrink (Frame g)
  Ok _ := True
  η x := (E g x).l.tgt
  plus x y := (E g).symm ((E g x).plus (E g y))
  ok_plus _ _ := trivial
  eta_plus _ _ := by rw [Equiv.apply_symm_apply]; rfl

def P : (S g).Box (S g) (S g) where
  box x y := (E g).symm ((E g x).mul (E g y))
  ok _ _ := trivial
  eta_box _ _ := by
    change (E g ((E g).symm _)).l.tgt = _
    rw [Equiv.apply_symm_apply]
    rfl

def c : Chart (S g) ℝ where
  D x := Deg.relax U (E g x).l.Cut (fun i => (W i).D ((E g x).a i))

def L : (S g).Links (fun i => (W i).shell) g :=
  fun x a l => (E g x).a = a ∧ (E g x).l = l

omit [G.Length] [G.Tensor] [g.PP] [g.Sym] in
theorem enc (x : Frame g) : L g ((E g).symm x) x.a x.l := by
  unfold L
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl, rfl⟩
variable [G.Ranked] [FreeUl U] [g.LengthPreserving]

omit [G.Tensor] [g.Sym] in
theorem fr {x a l} (h : L g x a l) :
    Deg.FullRelax U (fun i => ((W i).η.ob (a i)).full) ((S g).η x).full l.Cut
      (fun i => (W i).D (a i)) ((c g).D x) := by
  obtain ⟨rfl, rfl⟩ := h
  exact Deg.fullRelax_relax
    ((E g x).l.valCone.congr_host ((E g x).eta.mono fun _ h => congrArg _ h.symm))
    ((E g x).adm.bundle.mono fun _ h => h.fullOn) (E g x).adm.ui

def kit [ChartTheory] : Kit g where
  S := S g
  c := c g
  P := P g
  I := (E g).symm Frame.one
  L := L g
  rel := {
    ok _ := trivial
    ev {x} := by rintro _ _ ⟨rfl, rfl⟩; exact (E g x).adm.bundle
    src {x} := by rintro _ _ ⟨rfl, rfl⟩; exact (E g x).eta.mono fun _ hi => hi.symm
    tgt h := congrArg _ h.2.symm
    exists_link _ := ⟨_, _, rfl, rfl⟩
    plus {x _ _ y _ _} := by
      rintro ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      exact enc g ((E g x).plus (E g y))
    laws := .of_forall fun i => chart_law (W i)
    ok_of_reg _ := trivial
    relax h := (fr g h).relax
    recover_bot h := (fr g h).recover_bot
    recover_full h := (fr g h).recover_top }
  closed _ _ := (fr g ⟨rfl, rfl⟩).tgt.toGood
  fr := fr g
  adm {x} := by rintro _ _ ⟨rfl, rfl⟩; exact (E g x).adm
  has h l e := ⟨_, enc g ⟨_, l, h, e⟩⟩
  unit := enc g Frame.one
  mul {x _ _ y _ _} := by
    rintro ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact enc g ((E g x).mul (E g y))
end Raw

theorem kit [G.Ranked] [FreeUl U] [g.LengthPreserving] [ChartTheory] :
    Nonempty (Kit g) :=
  ⟨Raw.kit g⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end
