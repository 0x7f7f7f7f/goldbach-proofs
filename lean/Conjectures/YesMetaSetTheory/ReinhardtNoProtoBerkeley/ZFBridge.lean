import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.FiniteNames
import YesMetaZFC.SetTheory.Replacement
import YesMetaZFC.SetTheory.Ord.Natural

namespace Reinhardt.Logic.BerkeleyZF

open YesMetaZFC.SetTheory
open Definitional.Project

abbrev membership (M : Structure.{0}) : Membership M.Domain M.Domain :=
  ⟨fun set value => M.mem value set⟩

private def pushIndex {α : Type} {n : Nat} (index : α → Fin n) :
    Option α → Fin (n + 1) :=
  fun i => i.elim 0 (fun a => (index a).succ)

def translate : {α : Type} → {n : Nat} → Bk.Formula α → (α → Fin n) → Formula 1 n
  | _, _, .eq x y, index => .extensionalEq (.bound (index x)) (.bound (index y))
  | _, _, .mem x y, index => .mem (.bound (index x)) (.bound (index y))
  | _, _, .neg φ, index => .neg (translate φ index)
  | _, _, .and φ ψ, index => .conj (translate φ index) (translate ψ index)
  | _, _, .all φ, index => .forallE (translate φ (pushIndex index))

private theorem translate_closed {α : Type} (φ : Bk.Formula α)
    {n : Nat} (index : α → Fin n) : (translate φ index).FreeClosed := by
  induction φ generalizing n with
  | eq x y => simp [translate]
  | mem x y => exact ⟨rfl, rfl⟩
  | neg φ ih => exact ih index
  | and φ ψ ihφ ihψ =>
    exact ⟨ihφ index, ihψ index⟩
  | all φ ih => exact ih (pushIndex index)

theorem translate_satisfies {M : Structure.{0}} (ext : Extensional M)
    {α : Type} (φ : Bk.Formula α) {n : Nat} (index : α → Fin n) (env : Env M n) :
    letI := membership M
    Formula.satisfies env (translate φ index) ↔ φ.holds (env.bound ∘ index) := by
  letI := membership M
  induction φ generalizing n with
  | eq x y =>
    exact Formula.satisfies_extensionalEq_iff_eq ext _ _ _
  | mem x y =>
    exact Formula.satisfies_mem_iff _ _ _
  | neg φ ih =>
    rw [translate, Formula.satisfies_neg_iff, Bk.Formula.holds]
    exact not_congr (ih index env)
  | and φ ψ ihφ ihψ =>
    rw [translate, Formula.satisfies_conj_iff, Bk.Formula.holds]
    exact and_congr (ihφ index env) (ihψ index env)
  | all φ ih =>
    rw [translate, Formula.satisfies_forall_iff, Bk.Formula.holds]
    apply forall_congr'
    intro x
    have hEnv : (env.push x).bound ∘ pushIndex index =
        Bk.extendEnv (env.bound ∘ index) x := by
      funext name
      cases name <;> rfl
    exact (ih (pushIndex index) (env.push x)).trans (by rw [hEnv])

private def unary (n : Nat) (φ : Bk.Formula (Option (Fin n))) : UnarySchema n :=
  let index := pushIndex (id : Fin n → Fin n)
  ⟨Definitional.ClosedFormula.of_open (translate φ index) (translate_closed φ index)⟩

private def binary (n : Nat) (φ : Bk.Formula (Option (Option (Fin n)))) :
    BinarySchema n :=
  let index := pushIndex (pushIndex (id : Fin n → Fin n))
  ⟨Definitional.ClosedFormula.of_open (translate φ index) (translate_closed φ index)⟩

private theorem unary_denote {M : Structure.{0}} (ext : Extensional M) {n : Nat}
    (φ : Bk.Formula (Option (Fin n))) (env : Env M n) (x : M.Domain) :
    letI := membership M
    (unary n φ).denote env x ↔ φ.holds (Bk.extendEnv env.bound x) := by
  letI := membership M
  rw [UnarySchema.denote_iff, unary, Definitional.ClosedFormula.erase_of_open,
    translate_satisfies ext]
  have hEnv : (env.push x).bound ∘ pushIndex (id : Fin n → Fin n) =
      Bk.extendEnv env.bound x := by
    funext name
    cases name <;> rfl
  rw [hEnv]

private theorem binary_denote {M : Structure.{0}} (ext : Extensional M) {n : Nat}
    (φ : Bk.Formula (Option (Option (Fin n)))) (env : Env M n) (x y : M.Domain) :
    letI := membership M
    (binary n φ).denote env x y ↔ φ.holds (Bk.extendEnv (Bk.extendEnv env.bound x) y) := by
  letI := membership M
  rw [BinarySchema.denote_iff, binary, Definitional.ClosedFormula.erase_of_open,
    translate_satisfies ext]
  have hEnv : ((env.push x).push y).bound ∘ pushIndex (pushIndex (id : Fin n → Fin n)) =
      Bk.extendEnv (Bk.extendEnv env.bound x) y := by
    funext name
    rcases name with _ | (_ | _) <;> rfl
  rw [hEnv]

theorem modelsZFAxioms {M : Structure.{0}} (hZF : M.Models ZF) :
    letI := membership M
    Bk.ModelsZFAxioms M.Domain := by
  letI := membership M
  apply Bk.Audit.finite_iff_ZF.mp
  intro n φ hφ v
  have hKP := ZF.modelsKP hZF
  cases hφ with
  | extensionality =>
    exact (Bk.ZFFormula.holds_extensionality v).mpr hZF.1.eq_of_same_members
  | empty =>
    exact (Bk.ZFFormula.holds_empty v).mpr (KP.exists_empty hKP)
  | pair =>
    exact (Bk.ZFFormula.holds_pair v).mpr (KP.exists_pair hKP)
  | union =>
    exact (Bk.ZFFormula.holds_union v).mpr (KP.exists_union hKP)
  | power =>
    exact (Bk.ZFFormula.holds_power v).mpr (ZF.exists_powerSet hZF)
  | infinity =>
    apply (Bk.ZFFormula.holds_infinity v).mpr
    obtain ⟨a, ⟨e, he, hea⟩, step⟩ := KP.exists_inductive hKP
    refine ⟨a, ⟨e, hea, he⟩, ?_⟩
    intro x hx
    obtain ⟨y, hy, hya⟩ := step x hx
    refine ⟨y, hya, fun z => (hy z).trans ?_⟩
    exact or_congr Iff.rfl ⟨hZF.1.eq_of_same_members z x, fun eq => by
      subst z
      exact fun _ => Iff.rfl⟩
  | foundation =>
    apply (Bk.ZFFormula.holds_foundation v).mpr
    intro set hNonempty
    obtain ⟨minimal, hMinimal, hDisjoint⟩ := KP.mem_minimal_exists_d hKP hNonempty
    exact ⟨minimal, hMinimal, fun x hx hMem => hDisjoint x hMem hx⟩
  | separation φ =>
    apply (Bk.ZFFormula.holds_separation φ v).mpr
    intro a
    let env : Env M n := ⟨v, fun _ => a⟩
    obtain ⟨b, hb⟩ := ZF.separation_exists_d hZF (unary n φ) env a
    exact ⟨b, fun x => (hb x).trans (and_congr_right fun _ => unary_denote hZF.1 φ env x)⟩
  | replacement φ =>
    apply (Bk.ZFFormula.holds_replacement φ v).mpr
    intro a h
    let env : Env M n := ⟨v, fun _ => a⟩
    have hDenote := binary_denote hZF.1 φ env
    obtain ⟨b, hb⟩ := ZF.exists_functionalImageOn hZF (binary n φ) env a
      (fun x hx => by
        obtain ⟨y, hy⟩ := h x hx
        exact ⟨y, (hDenote x y).mpr ((hy y).mpr rfl)⟩)
      (fun x hx y z hy hz => by
        obtain ⟨w, hw⟩ := h x hx
        exact ((hw y).mp ((hDenote x y).mp hy)).trans
          ((hw z).mp ((hDenote x z).mp hz)).symm)
    exact ⟨b, fun y => (hb y).trans (exists_congr fun x =>
      and_congr_right fun _ => hDenote x y)⟩

noncomputable abbrev model {M : Structure.{0}} (hZF : M.Models ZF) : Bk.ZF M.Domain :=
  letI := membership M
  (Bk.ModelsZFAxioms.modelsZF (modelsZFAxioms hZF)).interface

end Reinhardt.Logic.BerkeleyZF
