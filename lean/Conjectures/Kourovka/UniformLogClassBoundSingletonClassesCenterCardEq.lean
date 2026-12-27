import Mathlib

theorem Conjectures.Kourovka.UniformLogClassBoundSingletonClassesCenterCardEq : ∀ (G : Type) [Group G] [Fintype G], Nat.card {c : ConjClasses G // Nat.card c.carrier = 1} = Nat.card (Subgroup.center G) := by
  intro G _ _
  classical
  haveI : Fintype (ConjClasses G) := Fintype.ofFinite _
  haveI : Fintype {c : ConjClasses G // Nat.card c.carrier = 1} := Fintype.ofFinite _
  haveI : Fintype (Subgroup.center G) := Fintype.ofFinite _
  have hcarrier : ∀ z : G, z ∈ Subgroup.center G →
      (ConjClasses.mk z).carrier = {z} := by
    intro z hz
    ext y
    constructor
    · intro hy
      rw [ConjClasses.mem_carrier_iff_mk_eq] at hy
      have hconj : IsConj y z := ConjClasses.mk_eq_mk_iff_isConj.mp hy
      obtain ⟨u, hu⟩ := hconj
      have hzu : z * (u : G) = (u : G) * z :=
        ((Subgroup.mem_center_iff.mp hz) (u : G)).symm
      have heq : (u : G) * y = (u : G) * z := by rw [hu.eq, hzu]
      exact Set.mem_singleton_iff.mpr (mul_left_cancel heq)
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [ConjClasses.mem_carrier_iff_mk_eq]
  have huniq : ∀ c : ConjClasses G, Nat.card c.carrier = 1 →
      ∀ x y : G, x ∈ c.carrier → y ∈ c.carrier → x = y := by
    intro c hc x y hx hy
    have hcard : c.carrier.toFinset.card = 1 := by
      rw [← hc, Nat.card_eq_fintype_card, Set.toFinset_card]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hx' : x ∈ c.carrier.toFinset := Set.mem_toFinset.mpr hx
    have hy' : y ∈ c.carrier.toFinset := Set.mem_toFinset.mpr hy
    rw [ha, Finset.mem_singleton] at hx' hy'
    rw [hx', hy']
  choose rep hrep using fun c : ConjClasses G => ConjClasses.exists_rep c
  have hrep_mem : ∀ c : ConjClasses G, rep c ∈ c.carrier := by
    intro c
    rw [ConjClasses.mem_carrier_iff_mk_eq]
    exact hrep c
  have hcenter : ∀ c : {c : ConjClasses G // Nat.card c.carrier = 1},
      rep c.1 ∈ Subgroup.center G := by
    intro c
    rw [Subgroup.mem_center_iff]
    intro g
    have hconj_mem : g * rep c.1 * g⁻¹ ∈ c.1.carrier := by
      have hmk : ConjClasses.mk (g * rep c.1 * g⁻¹) =
          ConjClasses.mk (rep c.1) := by
        rw [ConjClasses.mk_eq_mk_iff_isConj]
        refine ⟨⟨g⁻¹, g, inv_mul_cancel g, mul_inv_cancel g⟩, ?_⟩
        show g⁻¹ * (g * rep c.1 * g⁻¹) = rep c.1 * g⁻¹
        group
      rw [ConjClasses.mem_carrier_iff_mk_eq, hmk, hrep c.1]
    have heq : g * rep c.1 * g⁻¹ = rep c.1 :=
      huniq c.1 c.2 _ _ hconj_mem (hrep_mem c.1)
    calc g * rep c.1 = (g * rep c.1 * g⁻¹) * g := by group
    _ = rep c.1 * g := by rw [heq]
  have hf_inj : Function.Injective
      (fun z : Subgroup.center G =>
        (⟨ConjClasses.mk z.1, by
          rw [hcarrier z.1 z.2]
          simp⟩ : {c : ConjClasses G // Nat.card c.carrier = 1})) := by
    intro a b hab
    have hmk : ConjClasses.mk a.1 = ConjClasses.mk b.1 :=
      congrArg Subtype.val hab
    have hconj : IsConj a.1 b.1 := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
    obtain ⟨u, hu⟩ := hconj
    have hau : (u : G) * a.1 = a.1 * (u : G) :=
      Subgroup.mem_center_iff.mp a.2 (u : G)
    have heq : a.1 * (u : G) = b.1 * (u : G) := by rw [← hau, hu.eq]
    exact Subtype.ext (mul_right_cancel heq)
  have hg_inj : Function.Injective
      (fun c : {c : ConjClasses G // Nat.card c.carrier = 1} =>
        (⟨rep c.1, hcenter c⟩ : Subgroup.center G)) := by
    intro c d hcd
    have hrep_eq : rep c.1 = rep d.1 := congrArg Subtype.val hcd
    apply Subtype.ext
    rw [← hrep c.1, ← hrep d.1, hrep_eq]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact le_antisymm (Fintype.card_le_of_injective _ hg_inj)
    (Fintype.card_le_of_injective _ hf_inj)
