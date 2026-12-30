import Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence.Defs

noncomputable section
open Finset Equiv
open scoped Classical
namespace OrthoP
variable {p : ℕ} [Fact p.Prime]

/- Following Sebastian Sonntag's argument, the two free columns can be interchanged. -/
private theorem dom_val (i : Fin (p-2)) : (dom (p := p) i).val = i.val + 2 :=
  ZMod.val_natCast_of_lt (by omega)

theorem dom_inj : Function.Injective (dom (p := p)) := by
  intro i j h
  have e := congrArg ZMod.val h
  rw [dom_val, dom_val] at e
  exact Fin.ext (by omega)

theorem dom_range (x : ZMod p) : x ∈ Set.range (dom (p := p)) ↔ x ≠ 0 ∧ x ≠ 1 := by
  constructor
  · rintro ⟨i, rfl⟩
    have h := dom_val (p := p) i
    constructor <;> intro he <;> rw [he] at h
    · rw [ZMod.val_zero] at h
      omega
    · rw [ZMod.val_one'' (Fact.out : p.Prime).ne_one] at h
      omega
  · rintro ⟨hz, ho⟩
    have h0 : x.val ≠ 0 := fun h => hz ((ZMod.val_injective p) (h.trans ZMod.val_zero.symm))
    have h1 : x.val ≠ 1 := fun h =>
      ho ((ZMod.val_injective p) (h.trans (ZMod.val_one'' (Fact.out : p.Prime).ne_one).symm))
    have hlt := x.val_lt
    refine ⟨⟨x.val - 2, by omega⟩, ZMod.val_injective p ?_⟩
    rw [dom_val]
    dsimp
    omega

private theorem agree_except (σ τ : Perm (ZMod p)) (h : ∀ x, x ≠ 1 → σ x = τ x) :
    σ = τ := by
  ext x
  by_cases hx : x = 1
  · subst x
    obtain ⟨y, hy⟩ := τ.surjective (σ 1)
    by_cases he : y = 1
    · exact hy.symm.trans (congrArg τ he)
    · exact (he (σ.injective ((h y he).trans hy))).elim
  · exact h x hx

theorem two (ho : Odd p) (f : Fin (p-2) → ZMod p) :
    ((univ : Finset (Perm (ZMod p))).filter (fun σ => ∀ i, σ (dom i) = f i)).card =
      if Function.Injective f then 2 else 0 := by
  have hp : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    obtain ⟨k, hk⟩ := ho
    omega
  have h01 : (0 : ZMod p) ≠ 1 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at hv
    omega
  by_cases hf : Function.Injective f
  · obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair dom f dom_inj hf
    let ρ := (swap (0 : ZMod p) 1).trans σ
    have hρ : ∀ i, ρ (dom i) = f i := by
      intro i
      have h := (dom_range (dom (p := p) i)).mp ⟨i, rfl⟩
      change σ (swap 0 1 (dom i)) = f i
      rw [swap_apply_of_ne_of_ne h.1 h.2, hσ]
    have hr : ρ 0 = σ 1 := by simp [ρ]
    rw [ite_eq_left hf, Finset.card_eq_two]
    refine ⟨σ, ρ, fun h => h01 (σ.injective ((congrArg (fun e : Perm (ZMod p) =>
      e 0) h).trans hr)), ?_⟩
    ext τ
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hτ
      have covered (e : Perm (ZMod p)) (he : ∀ i, e (dom i) = f i) (h0 : τ 0 = e 0) :
          τ = e := by
        apply agree_except
        intro x hx
        by_cases hz : x = 0
        · exact hz ▸ h0
        obtain ⟨i, rfl⟩ := (dom_range x).mpr ⟨hz, hx⟩
        exact (hτ i).trans (he i).symm
      obtain ⟨x, hx⟩ := σ.surjective (τ 0)
      by_cases hz : x = 0
      · exact Or.inl (covered σ hσ (hx.symm.trans (congrArg σ hz)))
      by_cases ho : x = 1
      · exact Or.inr (covered ρ hρ (hx.symm.trans ((congrArg σ ho).trans hr.symm)))
      obtain ⟨i, rfl⟩ := (dom_range x).mpr ⟨hz, ho⟩
      exact (hz (τ.injective ((hτ i).trans ((hσ i).symm.trans hx)))).elim
    · rintro (rfl | rfl)
      · exact hσ
      · exact hρ
  · rw [ite_eq_right hf, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ hσ
    apply hf
    intro i j h
    exact dom_inj (σ.injective ((hσ i).trans (h.trans (hσ j).symm)))

end OrthoP
