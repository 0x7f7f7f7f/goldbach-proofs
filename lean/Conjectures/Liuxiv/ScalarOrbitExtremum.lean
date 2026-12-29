import Mathlib

namespace ScalarOrbit

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An invertible linear map preserving every line is a unit scalar.
This includes the zero space, where the scalar need not be unique. -/
theorem scalar_of_lines (g : V ≃ₗ[K] V) (h : ∀ x : V, x ≠ 0 → ∃ c : K, c • x = g x) :
    ∃ c : Kˣ, ∀ x : V, g x = (c : K) • x := by
  have dep (x : V) : ¬ LinearIndependent K ![x, g.toLinearMap x] := by
    intro hi
    have hx : x ≠ 0 := hi.ne_zero 0
    obtain ⟨c, hc⟩ := h x hx
    exact (LinearIndependent.pair_iff' hx).mp hi c hc
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent dep
  have he (x : V) : g x = c • x := by
    change g.toLinearMap x = _
    rw [hc]
    rfl
  by_cases h0 : c = 0
  · refine ⟨1, fun x => ?_⟩
    have hx : g x = 0 := by rw [he, h0, zero_smul]
    rw [g.map_eq_zero_iff.mp hx]
    simp
  exact ⟨Units.mk0 c h0, he⟩

variable (G : Subgroup (V ≃ₗ[K] V))

def cls (x : V) : Quotient (MulAction.orbitRel G V) := Quotient.mk _ x

theorem cls_eq (x y : V) : cls G x = cls G y ↔ ∃ g : G, g.val y = x :=
  Quotient.eq

/-- Use the extra point for the zero orbit. All other orbits meet a line. -/
noncomputable def project (p : Option (Projectivization K V)) :
    Quotient (MulAction.orbitRel G V) :=
  match p with
  | none => cls G 0
  | some L => cls G L.rep

theorem injective_of_lines
    (h : ∀ p q, project G (some p) = project G (some q) → p = q) :
    Function.Injective (project G) := by
  have nz (p : Projectivization K V) : project G (some p) ≠ project G none := by
    intro he
    obtain ⟨g, hg⟩ := (cls_eq G p.rep 0).mp he
    exact p.rep_ne_zero (hg.symm.trans (map_zero g.val))
  rintro (_ | p) (_ | q) he
  · rfl
  · exact (nz q he.symm).elim
  · exact (nz p he).elim
  · exact congrArg some (h p q he)

variable (hG : ∀ c : Kˣ, ∃ g : G, ∀ x : V, g.val x = (c : K) • x)
include hG

theorem project_mk (x : V) (hx : x ≠ 0) :
    project G (some (Projectivization.mk K x hx)) = cls G x := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
  obtain ⟨g, hg⟩ := hG c
  exact (cls_eq G _ _).mpr ⟨g, (hg x).trans hc⟩

theorem project_surjective : Function.Surjective (project G) := by
  intro z
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  by_cases hx : x = 0
  · subst x
    exact ⟨none, rfl⟩
  exact ⟨some (Projectivization.mk K x hx), project_mk G hG x hx⟩

/-- This equivalence needs no finiteness of the field or the space. -/
theorem project_injective_iff :
    Function.Injective (project G) ↔ ∀ g : G, ∃ c : Kˣ, ∀ x : V, g.val x = (c : K) • x := by
  constructor
  · intro hi g
    apply scalar_of_lines
    intro x hx
    have hy : g.val x ≠ 0 := fun h => hx (g.val.map_eq_zero_iff.mp h)
    apply (Projectivization.mk_eq_mk_iff' K _ _ hy hx).mp
    apply Option.some.inj
    apply hi
    rw [project_mk G hG, project_mk G hG]
    exact (cls_eq G _ _).mpr ⟨g, rfl⟩
  · intro hs
    apply injective_of_lines
    intro p q he
    obtain ⟨g, hg⟩ := (cls_eq G p.rep q.rep).mp he
    obtain ⟨c, hc⟩ := hs g
    rw [← p.mk_rep, ← q.mk_rep]
    exact (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨c, (hc q.rep).symm.trans hg⟩

end ScalarOrbit

theorem Conjectures.Liuxiv.ScalarOrbitExtremum : (∀ (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (G : Subgroup (V ≃ₗ[K] V)),
  (∀ c : Kˣ, ∃ g : G, ∀ x : V, g.val x = (c : K) • x) →
  let q := Fintype.card K
  let d := Module.finrank K V
  let r := Nat.card (Quotient (MulAction.orbitRel G V))
  let B := 1 + (q ^ d - 1) / (q - 1)
  r ≤ B ∧ (r = B ↔ ∀ g : G, ∃ c : Kˣ, ∀ x : V, g.val x = (c : K) • x) ∧
    (d = 1 → r = 2)) := by
  intro K V _ _ _ _ _ G hG
  dsimp only
  have hV : Finite V := Module.finite_of_finite K
  let fV := Fintype.ofFinite V
  let fP := Fintype.ofFinite (Projectivization K V)
  have hc : Nat.card (Option (Projectivization K V)) =
      1 + (Fintype.card K ^ Module.finrank K V - 1) / (Fintype.card K - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.add_comm,
      ← Nat.card_eq_fintype_card, Projectivization.card'' K V,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K)]
  have hs := ScalarOrbit.project_surjective G hG
  rw [← hc]
  refine ⟨Nat.card_le_card_of_surjective _ hs, ?_, ?_⟩
  · rw [← ScalarOrbit.project_injective_iff G hG]
    constructor
    · intro h
      exact ((Nat.bijective_iff_surjective_and_card _).mpr ⟨hs, h.symm⟩).injective
    · intro hi
      exact (Nat.card_eq_of_bijective _ ⟨hi, hs⟩).symm
  · intro hd
    have hp : Nat.card (Projectivization K V) = 1 := by
      rw [Projectivization.card_of_finrank K V hd]
      simp
    have hP := (Nat.card_eq_one_iff_unique.mp hp).1
    have hi := ScalarOrbit.injective_of_lines G (fun p q _ => Subsingleton.elim p q)
    rw [← Nat.card_eq_of_bijective _ ⟨hi, hs⟩, Nat.card_eq_fintype_card,
      Fintype.card_option, ← Nat.card_eq_fintype_card, hp]
