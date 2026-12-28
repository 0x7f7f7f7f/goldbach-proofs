import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.NBG.ClassEmbedding
import YesMetaZFC.SetTheory.Definitional.Project.Class

namespace Reinhardt
namespace Logic

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open Reinhardt.SetTheory.NBG

universe u v

def localEmbedding (parameterDepth localDepth : Nat) :
    Fin localDepth → Fin (parameterDepth + localDepth) :=
  fun index => ⟨index.val, by omega⟩

def parameterEmbedding (parameterDepth localDepth : Nat) :
    Fin (parameterDepth + 1) → Fin (parameterDepth + localDepth + 1)
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨index + 1, h⟩ => ⟨localDepth + index + 1, by omega⟩

def liftTerm (parameterDepth localDepth : Nat) (term : Term localDepth) :
    Term (parameterDepth + localDepth) :=
  term.rename (localEmbedding parameterDepth localDepth)

def liftClass (parameterDepth localDepth : Nat)
    (collection : Formula 1 (parameterDepth + 1)) :
    Formula 1 (parameterDepth + localDepth + 1) :=
  collection.rename (parameterEmbedding parameterDepth localDepth)

def relExtensionalEq (parameterDepth localDepth : Nat)
    (collection : Formula 1 (parameterDepth + 1))
    (left right : Term localDepth) :
    Formula 1 (parameterDepth + localDepth) :=
  .forallE <| .imp
    (liftClass parameterDepth localDepth collection)
    (.iff
      (.mem .newest (liftTerm parameterDepth localDepth left).weaken)
      (.mem .newest (liftTerm parameterDepth localDepth right).weaken))

def relSubset (parameterDepth localDepth : Nat)
    (collection : Formula 1 (parameterDepth + 1))
    (left right : Term localDepth) :
    Formula 1 (parameterDepth + localDepth) :=
  .forallE <| .imp
    (liftClass parameterDepth localDepth collection)
    (.imp
      (.mem .newest (liftTerm parameterDepth localDepth left).weaken)
      (.mem .newest (liftTerm parameterDepth localDepth right).weaken))

def RelClass {parameterDepth : Nat}
    (collection : Formula 1 (parameterDepth + 1)) :
    {localDepth : Nat} → Formula 1 localDepth → Formula 1 (parameterDepth + localDepth)
  | _, .falsum => .falsum
  | _, .truth => .truth
  | localDepth, .mem left right =>
      .mem (liftTerm parameterDepth localDepth left)
        (liftTerm parameterDepth localDepth right)
  | localDepth, .atom symbol _ arguments =>
      match symbol with
      | .extensionalEq =>
          relExtensionalEq parameterDepth localDepth collection
            (arguments 0) (arguments 1)
      | .subset =>
          relSubset parameterDepth localDepth collection
            (arguments 0) (arguments 1)
  | _, .neg formula => .neg (RelClass collection formula)
  | _, .conj left right => .conj (RelClass collection left) (RelClass collection right)
  | _, .disj left right => .disj (RelClass collection left) (RelClass collection right)
  | _, .imp left right => .imp (RelClass collection left) (RelClass collection right)
  | _, .iff left right => .iff (RelClass collection left) (RelClass collection right)
  | localDepth, .forallE body =>
      .forallE <| .imp
        (liftClass parameterDepth localDepth collection)
        (RelClass collection body)
  | localDepth, .existsE body =>
      .existsE <| .conj
        (liftClass parameterDepth localDepth collection)
        (RelClass collection body)

def ParameterClass {M : Structure.{u}} {parameterDepth : Nat}
    (parameters : Env M parameterDepth)
    (collection : Formula 1 (parameterDepth + 1)) : Reinhardt.SetTheory.NBG.Class M :=
  fun value => Formula.satisfies (parameters.push value) collection

theorem parameterClass_eq_denote {M : Structure.{u}} {parameterDepth : Nat}
    (parameters : Env M parameterDepth)
    (collection : Formula 1 (parameterDepth + 1)) :
    ParameterClass parameters collection =
      DefinableClass.denote parameters collection := rfl

def SubstructureEnv {M : Structure.{u}} (D : Reinhardt.SetTheory.NBG.Class M)
    (hD : ∃ value, D value) {depth : Nat}
    (ambient : Env M depth)
    (restricted : Env (ClassStructure M D hD) depth) : Prop :=
  (∀ index, (restricted.bound index).val = ambient.bound index) ∧
    (∀ id, (restricted.free id).val = ambient.free id)

theorem SubstructureEnv.push {M : Structure.{u}} {D : Reinhardt.SetTheory.NBG.Class M}
    {hD : ∃ value, D value} {depth : Nat}
    {ambient : Env M depth}
    {restricted : Env (ClassStructure M D hD) depth}
    (hEnv : SubstructureEnv D hD ambient restricted)
    (value : (ClassStructure M D hD).Domain) :
    SubstructureEnv D hD (ambient.push value.val) (restricted.push value) := by
  constructor
  · intro index
    refine Fin.cases ?_ (fun previous => ?_) index
    · rfl
    · exact hEnv.1 previous
  · exact hEnv.2

def liftEnv {M : Structure.{u}} {D : Reinhardt.SetTheory.NBG.Class M}
    {hD : ∃ value, D value} {depth : Nat}
    (env : Env (ClassStructure M D hD) depth) : Env M depth where
  bound index := (env.bound index).val
  free id := (env.free id).val

theorem substructureEnv_lift {M : Structure.{u}} {D : Reinhardt.SetTheory.NBG.Class M}
    {hD : ∃ value, D value} {depth : Nat}
    (env : Env (ClassStructure M D hD) depth) :
    SubstructureEnv D hD (liftEnv env) env :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem term_eval_congr_closed {M : Structure.{u}} {depth : Nat}
    (term : Term depth) (hClosed : term.freeSupport = [])
    (left right : Env M depth) (hBound : left.bound = right.bound) :
    Definitional.Term.eval left term = Definitional.Term.eval right term := by
  cases term with
  | bound index =>
      change left.bound index = right.bound index
      exact congrFun hBound index
  | free id =>
      simp at hClosed

theorem push_bound_congr {M : Structure.{u}} {depth : Nat}
    {left right : Env M depth} (hBound : left.bound = right.bound)
    (value : M.Domain) :
    (left.push value).bound = (right.push value).bound := by
  funext index
  refine Fin.cases ?_ (fun previous => ?_) index
  · rfl
  · change left.bound previous = right.bound previous
    exact congrFun hBound previous

theorem formula_satisfies_congr_closed {M : Structure.{u}} {depth : Nat}
    (formula : Formula 1 depth) (hClosed : formula.FreeClosed)
    (left right : Env M depth) (hBound : left.bound = right.bound) :
    Formula.satisfies left formula ↔ Formula.satisfies right formula := by
  induction formula with
  | falsum =>
      simp [Formula.satisfies_falsum_iff]
  | truth =>
      simp [Formula.satisfies_truth_iff]
  | mem leftTerm rightTerm =>
      simp only [Definitional.Formula.FreeClosed] at hClosed
      simp only [Formula.satisfies_mem_iff]
      rw [term_eval_congr_closed leftTerm hClosed.1 left right hBound,
        term_eval_congr_closed rightTerm hClosed.2 left right hBound]
  | atom symbol hStage arguments =>
      cases symbol with
      | extensionalEq =>
          simp only [Formula.satisfies_atom_extensionalEq_iff]
          have hLeft := term_eval_congr_closed (arguments 0) (hClosed 0) left right hBound
          have hRight := term_eval_congr_closed (arguments 1) (hClosed 1) left right hBound
          simp only [hLeft, hRight]
      | subset =>
          simp only [Formula.satisfies_atom_subset_iff]
          have hLeft := term_eval_congr_closed (arguments 0) (hClosed 0) left right hBound
          have hRight := term_eval_congr_closed (arguments 1) (hClosed 1) left right hBound
          simp only [hLeft, hRight]
  | neg body ih =>
      simp only [Formula.satisfies_neg_iff]
      exact not_congr (ih hClosed left right hBound)
  | conj leftFormula rightFormula ihLeft ihRight =>
      simp only [Formula.satisfies_conj_iff]
      exact and_congr (ihLeft hClosed.1 left right hBound)
        (ihRight hClosed.2 left right hBound)
  | disj leftFormula rightFormula ihLeft ihRight =>
      simp only [Formula.satisfies_disj_iff]
      exact or_congr (ihLeft hClosed.1 left right hBound)
        (ihRight hClosed.2 left right hBound)
  | imp leftFormula rightFormula ihLeft ihRight =>
      simp only [Formula.satisfies_imp_iff]
      exact imp_congr (ihLeft hClosed.1 left right hBound)
        (ihRight hClosed.2 left right hBound)
  | iff leftFormula rightFormula ihLeft ihRight =>
      simp only [Formula.satisfies_iff_iff]
      exact iff_congr (ihLeft hClosed.1 left right hBound)
        (ihRight hClosed.2 left right hBound)
  | forallE body ih =>
      simp only [Formula.satisfies_forall_iff]
      constructor
      · intro h value
        exact (ih hClosed (left.push value) (right.push value)
          (push_bound_congr hBound value)).mp (h value)
      · intro h value
        exact (ih hClosed (left.push value) (right.push value)
          (push_bound_congr hBound value)).mpr (h value)
  | existsE body ih =>
      simp only [Formula.satisfies_exists_iff]
      constructor
      · rintro ⟨value, hValue⟩
        exact ⟨value, (ih hClosed (left.push value) (right.push value)
          (push_bound_congr hBound value)).mp hValue⟩
      · rintro ⟨value, hValue⟩
        exact ⟨value, (ih hClosed (left.push value) (right.push value)
          (push_bound_congr hBound value)).mpr hValue⟩

def combineEnv {M : Structure.{u}} {parameterDepth localDepth : Nat}
    (parameters : Env M parameterDepth) (locals : Env M localDepth) :
    Env M (parameterDepth + localDepth) where
  bound index :=
    if h : index.val < localDepth then
      locals.bound ⟨index.val, h⟩
    else
      parameters.bound ⟨index.val - localDepth, by omega⟩
  free := locals.free

theorem combineEnv_reindex_local {M : Structure.{u}}
    {parameterDepth localDepth : Nat}
    (parameters : Env M parameterDepth) (locals : Env M localDepth) :
    (combineEnv parameters locals).reindex
      (localEmbedding parameterDepth localDepth) = locals := by
  rw [Env.mk.injEq]
  constructor
  · funext index
    simp [combineEnv, Env.reindex, localEmbedding, index.isLt]
  · rfl

theorem combineEnv_push {M : Structure.{u}}
    {parameterDepth localDepth : Nat}
    (parameters : Env M parameterDepth) (locals : Env M localDepth)
    (value : M.Domain) :
    combineEnv parameters (locals.push value) =
      (combineEnv parameters locals).push value := by
  change (⟨(combineEnv parameters (locals.push value)).bound, locals.free⟩ : Env M _) =
    ⟨((combineEnv parameters locals).push value).bound, locals.free⟩
  rw [Env.mk.injEq]
  constructor
  · funext index
    refine Fin.cases ?_ (fun previous => ?_) index
    · rfl
    · by_cases h : previous.val < localDepth
      · have hNext : previous.val + 1 < localDepth + 1 := by omega
        simp [combineEnv, Env.push, h, hNext]
      · have hNext : ¬ previous.val + 1 < localDepth + 1 := by omega
        simp [combineEnv, Env.push, h, hNext]
  · rfl

theorem combineEnv_parameter_bound {M : Structure.{u}}
    {parameterDepth localDepth : Nat}
    (parameters : Env M parameterDepth) (locals : Env M localDepth)
    (value : M.Domain) :
    (((combineEnv parameters locals).push value).reindex
      (parameterEmbedding parameterDepth localDepth)).bound =
      (parameters.push value).bound := by
  funext index
  refine Fin.cases ?_ (fun parameter => ?_) index
  · rfl
  · change (combineEnv parameters locals).bound
        ⟨localDepth + parameter.val, by omega⟩ = parameters.bound parameter
    simp only [combineEnv]
    rw [dite_eq_right (by omega)]
    apply congrArg (fun entry => parameters.bound entry)
    apply Fin.ext
    simp

theorem eval_liftTerm {M : Structure.{u}}
    {parameterDepth localDepth : Nat}
    (parameters : Env M parameterDepth) (locals : Env M localDepth)
    (term : Term localDepth) :
    Definitional.Term.eval (combineEnv parameters locals)
      (liftTerm parameterDepth localDepth term) =
      Definitional.Term.eval locals term := by
  rw [liftTerm, Definitional.Term.eval_rename, combineEnv_reindex_local]

theorem term_eval_substructureEnv {M : Structure.{u}} {D : Reinhardt.SetTheory.NBG.Class M}
    {hD : ∃ value, D value} {depth : Nat}
    {ambient : Env M depth}
    {restricted : Env (ClassStructure M D hD) depth}
    (hEnv : SubstructureEnv D hD ambient restricted) (term : Term depth) :
    (Definitional.Term.eval restricted term).val =
      Definitional.Term.eval ambient term := by
  cases term with
  | bound index => exact hEnv.1 index
  | free id => exact hEnv.2 id

theorem relClass_guard {M : Structure.{u}}
    {parameterDepth localDepth : Nat}
    (collection : Formula 1 (parameterDepth + 1))
    (hClosed : collection.FreeClosed)
    (parameters : Env M parameterDepth) (locals : Env M localDepth)
    (value : M.Domain) :
    Formula.satisfies ((combineEnv parameters locals).push value)
      (liftClass parameterDepth localDepth collection) ↔
      Formula.satisfies (parameters.push value) collection := by
  rw [liftClass, Formula.satisfies_rename]
  apply formula_satisfies_congr_closed collection hClosed
  exact combineEnv_parameter_bound parameters locals value

theorem RelClass.satisfies {M : Structure.{u}} {D : Reinhardt.SetTheory.NBG.Class M}
    {hD : ∃ value, D value}
    {parameterDepth localDepth : Nat}
    (collection : Formula 1 (parameterDepth + 1))
    (hClosed : collection.FreeClosed)
    (formula : Formula 1 localDepth)
    (parameters : Env M parameterDepth)
    (ambient : Env M localDepth)
    (restricted : Env (ClassStructure M D hD) localDepth)
    (hClass : ∀ value,
      D value ↔ Formula.satisfies (parameters.push value) collection)
    (hEnv : SubstructureEnv D hD ambient restricted) :
    Formula.satisfies restricted formula ↔
      Formula.satisfies (combineEnv parameters ambient) (RelClass collection formula) := by
  induction formula with
  | falsum =>
      simp [RelClass, Formula.satisfies_falsum_iff]
  | truth =>
      simp [RelClass, Formula.satisfies_truth_iff]
  | mem left right =>
      simp only [RelClass, Formula.satisfies_mem_iff]
      change M.mem (Definitional.Term.eval restricted left).val
        (Definitional.Term.eval restricted right).val ↔ _
      rw [term_eval_substructureEnv hEnv left,
        term_eval_substructureEnv hEnv right,
        eval_liftTerm parameters ambient left,
        eval_liftTerm parameters ambient right]
  | atom symbol hStage arguments =>
      cases symbol with
      | extensionalEq =>
          have hTerm (i : Fin 2) :
              (Definitional.TermVector.eval restricted arguments i).val =
                Definitional.Term.eval (combineEnv parameters ambient)
                  (liftTerm parameterDepth _ (arguments i)) :=
            (term_eval_substructureEnv hEnv (arguments i)).trans
              (eval_liftTerm parameters ambient (arguments i)).symm
          have hMem (value : M.Domain) (i : Fin 2) :
              M.mem value (Definitional.TermVector.eval restricted arguments i).val ↔
                M.mem value (Definitional.Term.eval (combineEnv parameters ambient)
                  (liftTerm parameterDepth _ (arguments i))) :=
            Iff.of_eq (congrArg (M.mem value) (hTerm i))
          simp only [RelClass, relExtensionalEq, Formula.satisfies_forall_iff,
            Formula.satisfies_imp_iff, Formula.satisfies_iff_iff,
            Formula.satisfies_mem_iff,
            ClassStructure, Definitional.Term.eval_weaken]
          constructor
          · intro h value hGuard
            have hValue : D value :=
              (hClass value).mpr
                ((relClass_guard collection hClosed parameters ambient value).mp hGuard)
            have hAtom := h ⟨value, hValue⟩
            exact ((hMem value 0).symm.trans hAtom).trans (hMem value 1)
          · intro h value
            have hGuard :=
              (relClass_guard collection hClosed parameters ambient value.val).mpr
                ((hClass value.val).mp value.property)
            have hAtom := h value.val hGuard
            exact ((hMem value.val 0).trans hAtom).trans (hMem value.val 1).symm
      | subset =>
          have hTerm (i : Fin 2) :
              (Definitional.TermVector.eval restricted arguments i).val =
                Definitional.Term.eval (combineEnv parameters ambient)
                  (liftTerm parameterDepth _ (arguments i)) :=
            (term_eval_substructureEnv hEnv (arguments i)).trans
              (eval_liftTerm parameters ambient (arguments i)).symm
          have hMem (value : M.Domain) (i : Fin 2) :
              M.mem value (Definitional.TermVector.eval restricted arguments i).val ↔
                M.mem value (Definitional.Term.eval (combineEnv parameters ambient)
                  (liftTerm parameterDepth _ (arguments i))) :=
            Iff.of_eq (congrArg (M.mem value) (hTerm i))
          simp only [RelClass, relSubset, Formula.satisfies_forall_iff,
            Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
            ClassStructure,
            Definitional.Term.eval_weaken]
          constructor
          · intro h value hGuard
            have hValue : D value :=
              (hClass value).mpr
                ((relClass_guard collection hClosed parameters ambient value).mp hGuard)
            have hAtom := h ⟨value, hValue⟩
            exact fun hLeft => (hMem value 1).mp (hAtom ((hMem value 0).mpr hLeft))
          · intro h value
            have hGuard :=
              (relClass_guard collection hClosed parameters ambient value.val).mpr
                ((hClass value.val).mp value.property)
            have hAtom := h value.val hGuard
            exact fun hLeft => (hMem value.val 1).mpr (hAtom ((hMem value.val 0).mp hLeft))
  | neg body ih =>
      simp only [RelClass, Formula.satisfies_neg_iff]
      exact not_congr (ih ambient restricted hEnv)
  | conj left right ihLeft ihRight =>
      simp only [RelClass, Formula.satisfies_conj_iff]
      exact and_congr (ihLeft ambient restricted hEnv)
        (ihRight ambient restricted hEnv)
  | disj left right ihLeft ihRight =>
      simp only [RelClass, Formula.satisfies_disj_iff]
      exact or_congr (ihLeft ambient restricted hEnv)
        (ihRight ambient restricted hEnv)
  | imp left right ihLeft ihRight =>
      simp only [RelClass, Formula.satisfies_imp_iff]
      exact imp_congr (ihLeft ambient restricted hEnv)
        (ihRight ambient restricted hEnv)
  | iff left right ihLeft ihRight =>
      simp only [RelClass, Formula.satisfies_iff_iff]
      exact iff_congr (ihLeft ambient restricted hEnv)
        (ihRight ambient restricted hEnv)
  | forallE body ih =>
      simp only [RelClass, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff]
      constructor
      · intro h value hGuard
        have hValue : D value :=
          (hClass value).mpr
            ((relClass_guard collection hClosed parameters ambient value).mp hGuard)
        have hBody := (ih (ambient.push value) (restricted.push ⟨value, hValue⟩)
          (hEnv.push ⟨value, hValue⟩)).mp (h ⟨value, hValue⟩)
        rw [combineEnv_push] at hBody
        exact hBody
      · intro h value
        have hGuard :=
          (relClass_guard collection hClosed parameters ambient value.val).mpr
            ((hClass value.val).mp value.property)
        have hAmbient := h value.val hGuard
        rw [← combineEnv_push] at hAmbient
        exact (ih (ambient.push value.val) (restricted.push value)
          (hEnv.push value)).mpr hAmbient
  | existsE body ih =>
      simp only [RelClass, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff]
      constructor
      · rintro ⟨value, hBody⟩
        have hGuard :=
          (relClass_guard collection hClosed parameters ambient value.val).mpr
            ((hClass value.val).mp value.property)
        have hAmbient := (ih (ambient.push value.val) (restricted.push value)
          (hEnv.push value)).mp hBody
        rw [combineEnv_push] at hAmbient
        exact ⟨value.val, hGuard, hAmbient⟩
      · rintro ⟨value, hGuard, hAmbient⟩
        have hValue : D value :=
          (hClass value).mpr
            ((relClass_guard collection hClosed parameters ambient value).mp hGuard)
        rw [← combineEnv_push] at hAmbient
        exact ⟨⟨value, hValue⟩,
          (ih (ambient.push value) (restricted.push ⟨value, hValue⟩)
            (hEnv.push ⟨value, hValue⟩)).mpr hAmbient⟩

theorem classEmbedding_elementary_freeClosed
    {S : Structure.{u}} {T : Structure.{v}}
    (j : ClassEmbedding S T) (hj : j.Elementary)
    {depth : Nat} (formula : Formula 1 depth) (hClosed : formula.FreeClosed)
    (source : Env S depth) (target : Env T depth)
    (hBound : ∀ index, j.relation (source.bound index) (target.bound index)) :
    Formula.satisfies source formula ↔ Formula.satisfies target formula := by
  obtain ⟨b, hb⟩ := j.isFunction.total (source.free 0)
  let source' : Env S depth := ⟨source.bound, fun _ => source.free 0⟩
  let target' : Env T depth := ⟨target.bound, fun _ => b⟩
  have hEnv : EnvRel j source' target' := ⟨hBound, fun _ => hb⟩
  exact (formula_satisfies_congr_closed formula hClosed source source' rfl).trans
    ((hj formula source' target' hEnv).trans
      (formula_satisfies_congr_closed formula hClosed target' target rfl))

theorem parameterClass_preserved
    {S : Structure.{u}} {T : Structure.{v}}
    (j : ClassEmbedding S T) (hj : j.Elementary)
    {parameterDepth : Nat}
    (collection : Formula 1 (parameterDepth + 1))
    (hClosed : collection.FreeClosed)
    (sourceParameters : Env S parameterDepth)
    (targetParameters : Env T parameterDepth)
    (hParameters : ∀ index,
      j.relation (sourceParameters.bound index) (targetParameters.bound index))
    {source : S.Domain} {target : T.Domain}
    (hRelation : j.relation source target) :
    ParameterClass sourceParameters collection source ↔
      ParameterClass targetParameters collection target := by
  exact classEmbedding_elementary_freeClosed j hj collection hClosed
    (sourceParameters.push source) (targetParameters.push target)
    (fun index => Fin.cases hRelation (fun parameter => hParameters parameter) index)

theorem parameterClass_nonempty_target
    {S : Structure.{u}} {T : Structure.{v}}
    (j : ClassEmbedding S T) (hj : j.Elementary)
    {parameterDepth : Nat}
    (collection : Formula 1 (parameterDepth + 1))
    (hClosed : collection.FreeClosed)
    (sourceParameters : Env S parameterDepth)
    (targetParameters : Env T parameterDepth)
    (hParameters : ∀ index,
      j.relation (sourceParameters.bound index) (targetParameters.bound index))
    (hSource : ∃ value, ParameterClass sourceParameters collection value) :
    ∃ value, ParameterClass targetParameters collection value := by
  obtain ⟨source, hSourceClass⟩ := hSource
  obtain ⟨target, hRelation⟩ := j.isFunction.total source
  exact ⟨target,
    (parameterClass_preserved j hj collection hClosed sourceParameters targetParameters
      hParameters hRelation).mp hSourceClass⟩

def restrictClassEmbedding
    {S : Structure.{u}} {T : Structure.{v}}
    (j : ClassEmbedding S T) (hj : j.Elementary)
    {parameterDepth : Nat}
    (collection : Formula 1 (parameterDepth + 1))
    (hClosed : collection.FreeClosed)
    (sourceParameters : Env S parameterDepth)
    (targetParameters : Env T parameterDepth)
    (hParameters : ∀ index,
      j.relation (sourceParameters.bound index) (targetParameters.bound index))
    (hSource : ∃ value, ParameterClass sourceParameters collection value) :
    ClassEmbedding
      (ClassStructure S (ParameterClass sourceParameters collection) hSource)
      (ClassStructure T (ParameterClass targetParameters collection)
        (parameterClass_nonempty_target j hj collection hClosed sourceParameters
          targetParameters hParameters hSource)) where
  relation source target := j.relation source.val target.val
  isFunction := {
    total := fun source => by
      obtain ⟨target, hRelation⟩ := j.isFunction.total source.val
      have hTargetClass :=
        (parameterClass_preserved j hj collection hClosed sourceParameters targetParameters
          hParameters hRelation).mp source.property
      exact ⟨⟨target, hTargetClass⟩, hRelation⟩
    functional := by
      intro source target target' hTarget hTarget'
      apply Subtype.ext
      exact j.isFunction.functional hTarget hTarget'
  }
  preserves_mem := by
    intro source source' target target' hSource hTarget
    exact j.preserves_mem hSource hTarget

theorem restrictClassEmbedding_elementary
    {S : Structure.{u}} {T : Structure.{v}}
    (j : ClassEmbedding S T) (hj : j.Elementary)
    {parameterDepth : Nat}
    (collection : Formula 1 (parameterDepth + 1))
    (hClosed : collection.FreeClosed)
    (sourceParameters : Env S parameterDepth)
    (targetParameters : Env T parameterDepth)
    (hParameters : ∀ index,
      j.relation (sourceParameters.bound index) (targetParameters.bound index))
    (hSource : ∃ value, ParameterClass sourceParameters collection value) :
    (restrictClassEmbedding j hj collection hClosed sourceParameters targetParameters
      hParameters hSource).Elementary := by
  intro depth formula source target hEnv
  have hSourceRel := RelClass.satisfies collection hClosed formula sourceParameters
    (liftEnv source) source (fun _ => Iff.rfl) (substructureEnv_lift source)
  have hTargetRel := RelClass.satisfies collection hClosed formula targetParameters
    (liftEnv target) target (fun _ => Iff.rfl) (substructureEnv_lift target)
  have hCombined : EnvRel j
      (combineEnv sourceParameters (liftEnv source))
      (combineEnv targetParameters (liftEnv target)) := by
    constructor
    · intro index
      by_cases hLocal : index.val < depth
      · have hValue := hEnv.1 ⟨index.val, hLocal⟩
        simpa [combineEnv, liftEnv, hLocal, restrictClassEmbedding] using hValue
      · have hValue := hParameters ⟨index.val - depth, by omega⟩
        simpa [combineEnv, liftEnv, hLocal] using hValue
    · intro id
      exact hEnv.2 id
  have hAmbient := hj (RelClass collection formula)
    (combineEnv sourceParameters (liftEnv source))
    (combineEnv targetParameters (liftEnv target)) hCombined
  exact hSourceRel.trans (hAmbient.trans hTargetRel.symm)

theorem fixedParameterRestriction_elementary
    {M : Structure.{u}}
    (j : ClassEmbedding M M) (hj : j.Elementary)
    {parameterDepth : Nat}
    (collection : Formula 1 (parameterDepth + 1))
    (hClosed : collection.FreeClosed)
    (parameters : Env M parameterDepth)
    (hFixed : ∀ index, j.relation (parameters.bound index) (parameters.bound index))
    (hNonempty : ∃ value, ParameterClass parameters collection value) :
    (restrictClassEmbedding j hj collection hClosed parameters parameters hFixed
      hNonempty).Elementary :=
  restrictClassEmbedding_elementary j hj collection hClosed parameters parameters hFixed
    hNonempty

def classRestrictionRelation {M : Structure.{u}}
    (j : ClassEmbedding M M) (D : Reinhardt.SetTheory.NBG.Class M) (fallback : M.Domain) :
    ClassRelation M M :=
  fun argument value =>
    (D argument ∧ j.relation argument value) ∨ (¬ D argument ∧ value = fallback)

theorem classRestrictionRelation_isClassFunction {M : Structure.{u}}
    (j : ClassEmbedding M M) (D : Reinhardt.SetTheory.NBG.Class M) (fallback : M.Domain) :
    IsClassFunction (classRestrictionRelation j D fallback) where
  total argument := by
    rcases Classical.em (D argument) with hArgument | hArgument
    · obtain ⟨value, hValue⟩ := j.isFunction.total argument
      exact ⟨value, Or.inl ⟨hArgument, hValue⟩⟩
    · exact ⟨fallback, Or.inr ⟨hArgument, rfl⟩⟩
  functional := by
    intro argument value value' hValue hValue'
    rcases hValue with ⟨hArgument, hRelation⟩ | ⟨hArgument, hFallback⟩
    · rcases hValue' with ⟨_, hRelation'⟩ | ⟨hArgument', _⟩
      · exact j.isFunction.functional hRelation hRelation'
      · exact False.elim (hArgument' hArgument)
    · rcases hValue' with ⟨hArgument', _⟩ | ⟨_, hFallback'⟩
      · exact False.elim (hArgument hArgument')
      · exact hFallback.trans hFallback'.symm

theorem classRestrictionRelation_graph_set {M : Structure.{u}}
    (hExt : Extensional M)
    (hPair : ∀ left right : M.Domain, ∃ pair : M.Domain, KPair_d M pair left right)
    {X : ClassPart M} (hReplacement : ClassReplacement X)
    (j : ClassEmbedding M M) (hj : X.Relates j.relation)
    (D : Reinhardt.SetTheory.NBG.Class M) (hd : X.Contains D) (fallback domain : M.Domain) :
    ∃ graph : M.Domain,
      RestrictedGraphSet M (classRestrictionRelation j D fallback) domain graph := by
  have hd' := X.unaryAt hd (0 : Fin 2)
  have he := X.ofDef (Henkin.Definable.eqParam hExt (1 : Fin 2) fallback)
  have hr : X.Relates (classRestrictionRelation j D fallback) :=
    X.disj (X.conj hd' (X.binaryAt hj 0 1)) (X.conj (X.neg hd') he)
  exact restrictedGraph_set hExt hPair hReplacement hr
    (classRestrictionRelation_isClassFunction j D fallback) domain

theorem restrictedGraph_classRestriction_iff {M : Structure.{u}}
    (j : ClassEmbedding M M) (D : Reinhardt.SetTheory.NBG.Class M) (fallback domain pair : M.Domain)
    (hSubset : ∀ argument, M.mem argument domain → D argument) :
    RestrictedGraph M (classRestrictionRelation j D fallback) domain pair ↔
      ∃ argument value : M.Domain,
        M.mem argument domain ∧ j.relation argument value ∧
          KPair_d M pair argument value := by
  constructor
  · rintro ⟨argument, value, hMember, hRelation, hPair⟩
    refine ⟨argument, value, hMember, ?_, hPair⟩
    rcases hRelation with ⟨_, hRelation⟩ | ⟨hOutside, _⟩
    · exact hRelation
    · exact False.elim (hOutside (hSubset argument hMember))
  · rintro ⟨argument, value, hMember, hRelation, hPair⟩
    exact ⟨argument, value, hMember,
      Or.inl ⟨hSubset argument hMember, hRelation⟩, hPair⟩

theorem classRestrictionRelation_graph_mem_iff_of_subset {M : Structure.{u}}
    {j : ClassEmbedding M M} {D : Reinhardt.SetTheory.NBG.Class M}
    {fallback domain graph : M.Domain}
    (hGraph : RestrictedGraphSet M (classRestrictionRelation j D fallback) domain graph)
    (hSubset : ∀ argument, M.mem argument domain → D argument) (pair : M.Domain) :
    M.mem pair graph ↔
      ∃ argument value : M.Domain,
        M.mem argument domain ∧ j.relation argument value ∧
          KPair_d M pair argument value := by
  rw [hGraph pair]
  exact restrictedGraph_classRestriction_iff j D fallback domain pair hSubset

theorem restrictedGraphSet_internal_of_closure {M : Structure.{u}}
    {N : Reinhardt.SetTheory.NBG.Class M} {hN : ∃ value, N value}
    {R : ClassRelation M M} {domain graph : M.Domain}
    (hGraph : RestrictedGraphSet M R domain graph)
    (hClosure : N graph) :
    ∃ member : (ClassStructure M N hN).Domain,
      member.val = graph ∧ RestrictedGraphSet M R domain member.val :=
  ⟨⟨graph, hClosure⟩, rfl, hGraph⟩

end Logic
end Reinhardt
