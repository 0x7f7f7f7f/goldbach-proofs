import Mathlib
import Conjectures.LanglandsBridges.MixedCasimirRankSeries.Poly
import Conjectures.LanglandsBridges.MixedCasimirRankSeries.Part
import Conjectures.LanglandsBridges.MixedCasimirRankSeries.Perm
import Conjectures.LanglandsBridges.MixedCasimirRankSeries.Laws

open scoped BigOperators
open Classical

namespace MixedCasimirRankSeries

-- ============================================================================
-- Modular decomposition of main_proof (fast, low-heartbeat lemmas)
-- ============================================================================

private abbrev PartT (m l t : ℕ) : Type :=
  {P : Finset (Finset (Fin m) × Finset (Fin l)) //
    (∀ B ∈ P, 0 < B.1.card + B.2.card) ∧
    (∀ i : Fin m, ∃! B : ↥P, i ∈ B.val.1) ∧
    (∀ i : Fin l, ∃! B : ↥P, i ∈ B.val.2) ∧
    (m + l - P.card) % 2 = t}

private abbrev IdxT (d : ℕ → ℕ → ℕ) (m l t : ℕ) : Type :=
  Σ P : PartT m l t, (∀ B : ↥(P.val), Fin (d B.val.1.card B.val.2.card))

private def toPartAll {m l t : ℕ} (P : PartT m l t) : PartAll m l :=
  ⟨P.val, P.property.1, P.property.2.1, P.property.2.2.1⟩

private lemma splitPart_sum (m l : ℕ) (F : PartAll m l → ℚ) :
    (∑ P : PartAll m l, (-1 : ℚ) ^ (m + l - P.val.card) * F P) =
    (∑ P : PartT m l 0, F (toPartAll P)) -
    (∑ P : PartT m l 1, F (toPartAll P)) := by
  let e : PartAll m l ≃ PartT m l 0 ⊕ PartT m l 1 :=
    { toFun := fun P =>
        if h0 : (m + l - P.val.card) % 2 = 0 then
          Sum.inl ⟨P.val, P.property.1, P.property.2.1, P.property.2.2, h0⟩
        else
          Sum.inr ⟨P.val, P.property.1, P.property.2.1, P.property.2.2, by omega⟩
      invFun := fun s =>
        match s with
        | Sum.inl P => toPartAll P
        | Sum.inr P => toPartAll P
      left_inv := fun P => by
        by_cases h0 : (m + l - P.val.card) % 2 = 0
        · apply Subtype.ext; simp [h0, toPartAll]
        · apply Subtype.ext; simp [h0, toPartAll]
      right_inv := fun s => by
        rcases s with P | P
        · simp [toPartAll, P.property.2.2.2]
        · simp [toPartAll, P.property.2.2.2] }
  rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_sum_type, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun P _ => ?_
    have hev : Even (m + l - P.val.card) := Nat.even_iff.mpr P.property.2.2.2
    simp [e, toPartAll, Even.neg_one_pow hev]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    have hodd : Odd (m + l - P.val.card) := Nat.odd_iff.mpr P.property.2.2.2
    simp [e, toPartAll, Odd.neg_one_pow hodd]

private lemma ite_pos_dec {α : Type} {p : Prop} (d : Decidable p) {a b : α} (hp : p) :
    @ite α p d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse h => exact absurd hp h

private lemma ite_neg_dec {α : Type} {p : Prop} (d : Decidable p) {a b : α} (hp : ¬p) :
    @ite α p d a b = b := by
  cases d with
  | isTrue h => exact absurd h hp
  | isFalse _ => rfl

private lemma part_trace_swap
    {E : Type} [Field E] [CharZero E]
    {d : ℕ → ℕ → ℕ}
    (ρ : ∀ i j : ℕ, (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) →*
      Module.End E (Fin (d i j) → E))
    {m l : ℕ} (P : PartAll m l) :
    let r := Fintype.equivFin ↥P.val
    (∑ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin l),
      ∑ α : (∀ B : ↥P.val, Fin (d B.val.1.card B.val.2.card)),
        ∑ τ : Equiv.Perm ↥P.val,
          (-1 : E) ^ (Finset.univ.filter (fun e : ↥P.val × ↥P.val =>
            r e.1 < r e.2 ∧ r (τ e.2) < r (τ e.1) ∧
            Even (e.1.val.1.card + e.1.val.2.card) ∧ Even (e.2.val.1.card + e.2.val.2.card))).card *
          ∏ B : ↥P.val,
            ∑ a : Equiv.Perm (Fin B.val.1.card),
              ∑ b : Equiv.Perm (Fin B.val.2.card),
                if moved m B.val.1 (τ B).val.1 g.1 a ∧
                   moved l B.val.2 (τ B).val.2 g.2 b then
                  ∑ k : Fin (d B.val.1.card B.val.2.card),
                    if k.val = (α (τ B)).val then
                      ρ B.val.1.card B.val.2.card (a, b) (Pi.single (α B) 1) k
                    else 0
                else 0) =
    ∑ τ : AutType P,
      (-1 : E) ^ (Finset.univ.filter (fun e : ↥P.val × ↥P.val =>
        r e.1 < r e.2 ∧ r (τ.val e.2) < r (τ.val e.1) ∧
        Even (e.1.val.1.card + e.1.val.2.card) ∧ Even (e.2.val.1.card + e.2.val.2.card))).card *
      ∑ α : (∀ B : ↥P.val, Fin (d B.val.1.card B.val.2.card)),
        ∏ B : ↥P.val,
          ((fac B.val.1.card B.val.2.card : E) *
            reynoldsMat ρ B.val.1.card B.val.2.card
              (cast (by rw [(τ.property B).1, (τ.property B).2]) (α (τ.val B))) (α B)) := by
  intro r
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext α
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have hτ_inner : ∀ τ : Equiv.Perm ↥P.val,
      (∑ α : (∀ B : ↥P.val, Fin (d B.val.1.card B.val.2.card)),
        ∑ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin l),
          (-1 : E) ^ (Finset.univ.filter (fun e : ↥P.val × ↥P.val =>
            r e.1 < r e.2 ∧ r (τ e.2) < r (τ e.1) ∧
            Even (e.1.val.1.card + e.1.val.2.card) ∧ Even (e.2.val.1.card + e.2.val.2.card))).card *
          ∏ B : ↥P.val,
            ∑ a : Equiv.Perm (Fin B.val.1.card),
              ∑ b : Equiv.Perm (Fin B.val.2.card),
                if moved m B.val.1 (τ B).val.1 g.1 a ∧
                   moved l B.val.2 (τ B).val.2 g.2 b then
                  ∑ k : Fin (d B.val.1.card B.val.2.card),
                    if k.val = (α (τ B)).val then
                      ρ B.val.1.card B.val.2.card (a, b) (Pi.single (α B) 1) k
                    else 0
                else 0) =
      if hτ : ∀ B : ↥P.val, (τ B).val.1.card = B.val.1.card ∧ (τ B).val.2.card = B.val.2.card then
        (-1 : E) ^ (Finset.univ.filter (fun e : ↥P.val × ↥P.val =>
          r e.1 < r e.2 ∧ r (τ e.2) < r (τ e.1) ∧
          Even (e.1.val.1.card + e.1.val.2.card) ∧ Even (e.2.val.1.card + e.2.val.2.card))).card *
        ∑ α : (∀ B : ↥P.val, Fin (d B.val.1.card B.val.2.card)),
          ∏ B : ↥P.val,
            ((fac B.val.1.card B.val.2.card : E) *
              reynoldsMat ρ B.val.1.card B.val.2.card
                (cast (by rw [(hτ B).1, (hτ B).2]) (α (τ B))) (α B))
      else 0 := by
    intro τ
    simp_rw [← Finset.mul_sum]
    have hα_inner : ∀ α : (∀ B : ↥P.val, Fin (d B.val.1.card B.val.2.card)),
        (∑ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin l),
          ∏ B : ↥P.val,
            ∑ a : Equiv.Perm (Fin B.val.1.card),
              ∑ b : Equiv.Perm (Fin B.val.2.card),
                if moved m B.val.1 (τ B).val.1 g.1 a ∧
                   moved l B.val.2 (τ B).val.2 g.2 b then
                  ∑ k : Fin (d B.val.1.card B.val.2.card),
                    if k.val = (α (τ B)).val then
                      ρ B.val.1.card B.val.2.card (a, b) (Pi.single (α B) 1) k
                    else 0
                else 0) =
        if hτ : ∀ B : ↥P.val, (τ B).val.1.card = B.val.1.card ∧ (τ B).val.2.card = B.val.2.card then
          ∏ B : ↥P.val,
            ((fac B.val.1.card B.val.2.card : E) *
              reynoldsMat ρ B.val.1.card B.val.2.card
                (cast (by rw [(hτ B).1, (hτ B).2]) (α (τ B))) (α B))
        else 0 := by
      intro α
      have hprod_expand : ∀ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin l),
          (∏ B : ↥P.val,
            ∑ a : Equiv.Perm (Fin B.val.1.card),
              ∑ b : Equiv.Perm (Fin B.val.2.card),
                if moved m B.val.1 (τ B).val.1 g.1 a ∧
                   moved l B.val.2 (τ B).val.2 g.2 b then
                  ∑ k : Fin (d B.val.1.card B.val.2.card),
                    if k.val = (α (τ B)).val then
                      ρ B.val.1.card B.val.2.card (a, b) (Pi.single (α B) 1) k
                    else 0
                else 0) =
          ∑ ab : (∀ B : ↥P.val, Equiv.Perm (Fin B.val.1.card) × Equiv.Perm (Fin B.val.2.card)),
            if ∀ B : ↥P.val, moved m B.val.1 (τ B).val.1 g.1 (ab B).1 ∧
                 moved l B.val.2 (τ B).val.2 g.2 (ab B).2 then
              ∏ B : ↥P.val,
                ∑ k : Fin (d B.val.1.card B.val.2.card),
                  if k.val = (α (τ B)).val then
                    ρ B.val.1.card B.val.2.card (ab B) (Pi.single (α B) 1) k
                  else 0
            else 0 := by
        intro g
        simp_rw [← Fintype.sum_prod_type']
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun ab _ => ?_
        by_cases hall : ∀ B : ↥P.val, moved m B.val.1 (τ B).val.1 g.1 (ab B).1 ∧
            moved l B.val.2 (τ B).val.2 g.2 (ab B).2
        · simp [hall]
        · simp only [hall, ↓reduceIte]
          push Not at hall
          obtain ⟨B₀, hB₀⟩ := hall
          refine Finset.prod_eq_zero (Finset.mem_univ B₀) ?_
          have hnot : ¬ (moved m B₀.val.1 (τ B₀).val.1 g.1 (ab B₀).1 ∧
              moved l B₀.val.2 (τ B₀).val.2 g.2 (ab B₀).2) := fun h => hB₀ h.1 h.2
          simp [hnot]
      simp_rw [hprod_expand]
      rw [Finset.sum_comm]
      split_ifs with hτ
      · have hsum_ab : ∀ ab : (∀ B : ↥P.val, Equiv.Perm (Fin B.val.1.card) × Equiv.Perm (Fin B.val.2.card)),
            (∑ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin l),
              if ∀ B : ↥P.val, moved m B.val.1 (τ B).val.1 g.1 (ab B).1 ∧
                   moved l B.val.2 (τ B).val.2 g.2 (ab B).2 then
                ∏ B : ↥P.val,
                  ∑ k : Fin (d B.val.1.card B.val.2.card),
                    if k.val = (α (τ B)).val then
                      ρ B.val.1.card B.val.2.card (ab B) (Pi.single (α B) 1) k
                    else 0
              else 0) =
            ∏ B : ↥P.val,
              ρ B.val.1.card B.val.2.card (ab B) (Pi.single (α B) 1)
                (cast (by rw [(hτ B).1, (hτ B).2]) (α (τ B))) := by
          intro ab
          let g₀ := (buildPerm1 P ⟨τ, hτ⟩ (fun B => (ab B).1), buildPerm2 P ⟨τ, hτ⟩ (fun B => (ab B).2))
          rw [Finset.sum_eq_single g₀]
          · have hall : ∀ B : ↥P.val, moved m B.val.1 (τ B).val.1 g₀.1 (ab B).1 ∧
                moved l B.val.2 (τ B).val.2 g₀.2 (ab B).2 :=
              (all_moved_iff P τ g₀ (fun B => (ab B).1) (fun B => (ab B).2)).mpr ⟨hτ, rfl⟩
            rw [ite_pos_dec _ hall]
            refine Finset.prod_congr rfl fun B _ => ?_
            let k₀ : Fin (d B.val.1.card B.val.2.card) :=
              cast (by rw [(hτ B).1, (hτ B).2]) (α (τ B))
            have hk₀ : k₀.val = (α (τ B)).val := by
              have hcast_val : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (x : Fin n₁),
                  (cast (congrArg Fin hn) x).val = x.val := by rintro n _ rfl x; rfl
              exact hcast_val _ _ (by rw [(hτ B).1, (hτ B).2]) (α (τ B))
            rw [Finset.sum_eq_single k₀]
            · rw [ite_pos_dec _ hk₀]
            · intro k _ hne
              have hval_ne : k.val ≠ (α (τ B)).val := fun h => hne (Fin.ext (h.trans hk₀.symm))
              exact ite_neg_dec _ hval_ne
            · intro hnot; exfalso; exact hnot (Finset.mem_univ k₀)
          · intro g _ hne
            have hnot : ¬ ∀ B : ↥P.val, moved m B.val.1 (τ B).val.1 g.1 (ab B).1 ∧
                moved l B.val.2 (τ B).val.2 g.2 (ab B).2 := by
              intro hall
              obtain ⟨_, heq⟩ := (all_moved_iff P τ g (fun B => (ab B).1) (fun B => (ab B).2)).mp hall
              exact hne heq
            exact ite_neg_dec _ hnot
          · intro hnot; exfalso; exact hnot (Finset.mem_univ g₀)
        rw [Finset.sum_congr rfl (fun ab _ => hsum_ab ab)]
        rw [← Fintype.prod_sum (f := fun (B : ↥P.val) (abB : Equiv.Perm (Fin B.val.1.card) × Equiv.Perm (Fin B.val.2.card)) =>
          ρ B.val.1.card B.val.2.card abB (Pi.single (α B) 1) (cast (by rw [(hτ B).1, (hτ B).2]) (α (τ B))))]
        refine Finset.prod_congr rfl fun B _ => ?_
        exact reynoldsMat_entry ρ B.val.1.card B.val.2.card _ (α B)
      · refine Finset.sum_eq_zero fun ab _ => Finset.sum_eq_zero fun g _ => ?_
        have hnot : ¬ ∀ B : ↥P.val, moved m B.val.1 (τ B).val.1 g.1 (ab B).1 ∧
            moved l B.val.2 (τ B).val.2 g.2 (ab B).2 := by
          intro hall
          obtain ⟨hτ', _⟩ := (all_moved_iff P τ g (fun B => (ab B).1) (fun B => (ab B).2)).mp hall
          exact hτ hτ'
        exact ite_neg_dec _ hnot
    simp_rw [hα_inner]
    split_ifs with hτ
    · rfl
    · simp
  simp_rw [hτ_inner]
  let SAut : Finset (Equiv.Perm ↥P.val) :=
    Finset.univ.filter (fun τ : Equiv.Perm ↥P.val =>
      ∀ B : ↥P.val, (τ B).val.1.card = B.val.1.card ∧ (τ B).val.2.card = B.val.2.card)
  have hsub : (∑ τ : AutType P,
      (-1 : E) ^ (Finset.univ.filter (fun e : ↥P.val × ↥P.val =>
        r e.1 < r e.2 ∧ r (τ.val e.2) < r (τ.val e.1) ∧
        Even (e.1.val.1.card + e.1.val.2.card) ∧ Even (e.2.val.1.card + e.2.val.2.card))).card *
      ∑ α : (∀ B : ↥P.val, Fin (d B.val.1.card B.val.2.card)),
        ∏ B : ↥P.val,
          ((fac B.val.1.card B.val.2.card : E) *
            reynoldsMat ρ B.val.1.card B.val.2.card
              (cast (by rw [(τ.property B).1, (τ.property B).2]) (α (τ.val B))) (α B))) =
      ∑ τ ∈ SAut,
        if hτ : ∀ B : ↥P.val, (τ B).val.1.card = B.val.1.card ∧ (τ B).val.2.card = B.val.2.card then
          (-1 : E) ^ (Finset.univ.filter (fun e : ↥P.val × ↥P.val =>
            r e.1 < r e.2 ∧ r (τ e.2) < r (τ e.1) ∧
            Even (e.1.val.1.card + e.1.val.2.card) ∧ Even (e.2.val.1.card + e.2.val.2.card))).card *
          ∑ α : (∀ B : ↥P.val, Fin (d B.val.1.card B.val.2.card)),
            ∏ B : ↥P.val,
              ((fac B.val.1.card B.val.2.card : E) *
                reynoldsMat ρ B.val.1.card B.val.2.card
                  (cast (by rw [(hτ B).1, (hτ B).2]) (α (τ B))) (α B))
        else 0 := by
    refine Finset.sum_bij (fun τ _ => τ.val) ?_ ?_ ?_ ?_
    · intro τ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.property⟩
    · intro τ₁ _ τ₂ _ h; exact Subtype.ext h
    · intro τ hτ; exact ⟨⟨τ, (Finset.mem_filter.mp hτ).2⟩, Finset.mem_univ _, rfl⟩
    · intro τ _
      have hprop := τ.property
      split_ifs
      rfl
  rw [hsub]
  symm
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs <;> rfl

private noncomputable def fibEquiv {m l : ℕ} (P : PartAll m l) (z : ↥(rectPos m l)) :
    ↥(blkFiber P z.val) ≃ Fin (typeOf P z.val) :=
  Fintype.equivFinOfCardEq (by simp [typeOf])

private def fibBlockPerm {m l : ℕ} (P : PartAll m l) (τ : AutType P) (z : ℕ × ℕ) :
    Equiv.Perm ↥(blkFiber P z) :=
  { toFun := fun ⟨B, hB⟩ => ⟨τ.val B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h1 := (Finset.mem_filter.mp hB).2
      rw [(τ.property B).1, (τ.property B).2]; exact h1⟩⟩
    invFun := fun ⟨B, hB⟩ => ⟨τ.val.symm B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h1 := (Finset.mem_filter.mp hB).2
      have ha := (τ.property (τ.val.symm B)).1
      have hb := (τ.property (τ.val.symm B)).2
      simp only [Equiv.apply_symm_apply] at ha hb
      rw [← ha, ← hb]; exact h1⟩⟩
    left_inv := fun ⟨B, _⟩ => Subtype.ext (τ.val.symm_apply_apply B)
    right_inv := fun ⟨B, _⟩ => Subtype.ext (τ.val.apply_symm_apply B) }

private noncomputable def autEquiv {m l : ℕ} (P : PartAll m l) :
    AutType P ≃ (∀ z : ↥(rectPos m l), Equiv.Perm (Fin (typeOf P z.val))) :=
  { toFun := fun τ z => Equiv.permCongr (fibEquiv P z) (fibBlockPerm P τ z.val)
    invFun := fun σ =>
      ⟨{ toFun := fun B =>
           let z : ↥(rectPos m l) := ⟨(B.val.1.card, B.val.2.card), partAll_blk_mem_rectPos P B⟩
           ((fibEquiv P z).symm (σ z (fibEquiv P z ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩))).val
         invFun := fun B =>
           let z : ↥(rectPos m l) := ⟨(B.val.1.card, B.val.2.card), partAll_blk_mem_rectPos P B⟩
           ((fibEquiv P z).symm ((σ z).symm (fibEquiv P z ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩))).val
         left_inv := fun B => by
           dsimp only
           let z : ↥(rectPos m l) := ⟨(B.val.1.card, B.val.2.card), partAll_blk_mem_rectPos P B⟩
           let B' := (fibEquiv P z).symm (σ z (fibEquiv P z ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩))
           have hz' : (⟨(B'.val.val.1.card, B'.val.val.2.card), partAll_blk_mem_rectPos P B'.val⟩ : ↥(rectPos m l)) = z :=
             Subtype.ext (Finset.mem_filter.mp B'.property).2
           have hcast : ∀ (z' : ↥(rectPos m l)) (heq : z' = z) (hB' : B'.val ∈ blkFiber P z'.val),
               ((fibEquiv P z').symm ((σ z').symm (fibEquiv P z' ⟨B'.val, hB'⟩))).val = B := by
             intro z' heq hB'
             subst z'
             have hsub : (⟨B'.val, hB'⟩ : ↥(blkFiber P z.val)) = B' := Subtype.ext rfl
             rw [hsub]; simp [B']
           exact hcast _ hz' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
         right_inv := fun B => by
           dsimp only
           let z : ↥(rectPos m l) := ⟨(B.val.1.card, B.val.2.card), partAll_blk_mem_rectPos P B⟩
           let B' := (fibEquiv P z).symm ((σ z).symm (fibEquiv P z ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩))
           have hz' : (⟨(B'.val.val.1.card, B'.val.val.2.card), partAll_blk_mem_rectPos P B'.val⟩ : ↥(rectPos m l)) = z :=
             Subtype.ext (Finset.mem_filter.mp B'.property).2
           have hcast : ∀ (z' : ↥(rectPos m l)) (heq : z' = z) (hB' : B'.val ∈ blkFiber P z'.val),
               ((fibEquiv P z').symm (σ z' (fibEquiv P z' ⟨B'.val, hB'⟩))).val = B := by
             intro z' heq hB'
             subst z'
             have hsub : (⟨B'.val, hB'⟩ : ↥(blkFiber P z.val)) = B' := Subtype.ext rfl
             rw [hsub]; simp [B']
           exact hcast _ hz' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) },
       fun B => by
         let z : ↥(rectPos m l) := ⟨(B.val.1.card, B.val.2.card), partAll_blk_mem_rectPos P B⟩
         have hmem := ((fibEquiv P z).symm (σ z (fibEquiv P z ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩))).property
         exact Prod.mk.inj (Finset.mem_filter.mp hmem).2⟩
    left_inv := fun τ => by
      apply Subtype.ext; apply Equiv.ext; intro B
      simp [Equiv.permCongr, fibBlockPerm]
    right_inv := fun σ => by
      funext z; apply Equiv.ext; intro k
      dsimp only [Equiv.permCongr, fibBlockPerm]
      let B := (fibEquiv P z).symm k
      have hz : (⟨(B.val.val.1.card, B.val.val.2.card), partAll_blk_mem_rectPos P B.val⟩ : ↥(rectPos m l)) = z :=
        Subtype.ext (Finset.mem_filter.mp B.property).2
      have hcast : ∀ (z' : ↥(rectPos m l)) (heq : z' = z) (hB : B.val ∈ blkFiber P z'.val),
          fibEquiv P z ⟨((fibEquiv P z').symm (σ z' (fibEquiv P z' ⟨B.val, hB⟩))).val,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h1 := (Finset.mem_filter.mp ((fibEquiv P z').symm (σ z' (fibEquiv P z' ⟨B.val, hB⟩))).property).2
              exact h1.trans (congrArg Subtype.val heq)⟩⟩ = σ z k := by
        intro z' heq hB
        subst z'
        have hsub : (⟨B.val, hB⟩ : ↥(blkFiber P z.val)) = B := Subtype.ext rfl
        rw [hsub]
        simp [B]
      exact hcast _ hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) }

private lemma autEquiv_symm_apply {m l : ℕ} (P : PartAll m l) (τ : AutType P)
    (z : ↥(rectPos m l)) (B : ↥(blkFiber P z.val)) :
    ((fibEquiv P z).symm (autEquiv P τ z (fibEquiv P z B))).val = τ.val B.val := by
  have h1 : autEquiv P τ z (fibEquiv P z B) =
      fibEquiv P z (fibBlockPerm P τ z.val ((fibEquiv P z).symm (fibEquiv P z B))) := rfl
  rw [h1, (fibEquiv P z).symm_apply_apply, (fibEquiv P z).symm_apply_apply]
  rfl

private noncomputable def alphaEquiv {m l : ℕ} (d : ℕ → ℕ → ℕ) (P : PartAll m l) :
    (∀ B : ↥P.val, Fin (d B.val.1.card B.val.2.card)) ≃
      (∀ z : ↥(rectPos m l), Fin (typeOf P z.val) → Fin (d z.val.1 z.val.2)) :=
  { toFun := fun α z k =>
      let B := (fibEquiv P z).symm k
      have hsz := (Finset.mem_filter.mp B.property).2
      have h1 : B.val.val.1.card = z.val.1 := congrArg Prod.fst hsz
      have h2 : B.val.val.2.card = z.val.2 := congrArg Prod.snd hsz
      cast (by rw [h1, h2]) (α B.val)
    invFun := fun β B =>
      let z : ↥(rectPos m l) := ⟨(B.val.1.card, B.val.2.card), partAll_blk_mem_rectPos P B⟩
      β z (fibEquiv P z ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
    left_inv := fun α => by
      funext B
      dsimp only
      let z : ↥(rectPos m l) := ⟨(B.val.1.card, B.val.2.card), partAll_blk_mem_rectPos P B⟩
      have hB : ((fibEquiv P z).symm (fibEquiv P z ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)).val = B := by simp
      have hcast : ∀ (B' : ↥P.val) (hBeq : B' = B)
          (h1 : B'.val.1.card = B.val.1.card) (h2 : B'.val.2.card = B.val.2.card),
          cast (by rw [h1, h2]) (α B') = α B := by
        intro B' hBeq _ _; subst B'; rfl
      exact hcast _ hB (by rw [hB]) (by rw [hB])
    right_inv := fun β => by
      funext z k
      dsimp only
      let B := (fibEquiv P z).symm k
      have hsz := (Finset.mem_filter.mp B.property).2
      have hz : (⟨(B.val.val.1.card, B.val.val.2.card), partAll_blk_mem_rectPos P B.val⟩ : ↥(rectPos m l)) = z :=
        Subtype.ext hsz
      have hcast : ∀ (z' : ↥(rectPos m l)) (heq : z' = z) (hB : B.val ∈ blkFiber P z'.val),
          cast (by rw [heq]) (β z' (fibEquiv P z' ⟨B.val, hB⟩)) = β z k := by
        intro z' heq hB
        subst z'
        have hsub : (⟨B.val, hB⟩ : ↥(blkFiber P z.val)) = B := Subtype.ext rfl
        rw [hsub]; simp [B]
      exact hcast _ hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) }

private lemma part_trace_factor
    {E : Type} [Field E] [CharZero E]
    {d : ℕ → ℕ → ℕ}
    (ρ : ∀ i j : ℕ, (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) →*
      Module.End E (Fin (d i j) → E))
    {m l : ℕ} (P : PartAll m l) :
    let r := Fintype.equivFin ↥P.val
    let h := fun i j : ℕ => Module.finrank E
      (⨅ g, LinearMap.ker (ρ i j g - 1) : Submodule E (Fin (d i j) → E))
    (∑ τ : AutType P,
      (-1 : E) ^ (Finset.univ.filter (fun e : ↥P.val × ↥P.val =>
        r e.1 < r e.2 ∧ r (τ.val e.2) < r (τ.val e.1) ∧
        Even (e.1.val.1.card + e.1.val.2.card) ∧ Even (e.2.val.1.card + e.2.val.2.card))).card *
      ∑ α : (∀ B : ↥P.val, Fin (d B.val.1.card B.val.2.card)),
        ∏ B : ↥P.val,
          ((fac B.val.1.card B.val.2.card : E) *
            reynoldsMat ρ B.val.1.card B.val.2.card
              (cast (by rw [(τ.property B).1, (τ.property B).2]) (α (τ.val B))) (α B))) =
    ∏ z ∈ rectPos m l, (fac z.1 z.2 : E) ^ (typeOf P z) *
      (if (z.1 + z.2) % 2 = 0
       then ∏ r ∈ Finset.range (typeOf P z), ((h z.1 z.2 : E) - (r : E))
       else ∏ r ∈ Finset.range (typeOf P z), ((h z.1 z.2 : E) + (r : E))) := by
  intro r h
  let I := rectPos m l
  have hterm_τ : ∀ τ : AutType P,
      (-1 : E) ^ (Finset.univ.filter (fun e : ↥P.val × ↥P.val =>
        r e.1 < r e.2 ∧ r (τ.val e.2) < r (τ.val e.1) ∧
        Even (e.1.val.1.card + e.1.val.2.card) ∧ Even (e.2.val.1.card + e.2.val.2.card))).card *
      (∑ α : (∀ B : ↥P.val, Fin (d B.val.1.card B.val.2.card)),
        ∏ B : ↥P.val,
          ((fac B.val.1.card B.val.2.card : E) *
            reynoldsMat ρ B.val.1.card B.val.2.card
              (cast (by rw [(τ.property B).1, (τ.property B).2]) (α (τ.val B))) (α B))) =
      ∏ z : ↥I,
        ((fac z.val.1 z.val.2 : E) ^ (typeOf P z.val) *
          (if (z.val.1 + z.val.2) % 2 = 0 then (Equiv.Perm.sign (autEquiv P τ z) : E) else 1) *
          ∑ βz : Fin (typeOf P z.val) → Fin (d z.val.1 z.val.2),
            ∏ k : Fin (typeOf P z.val),
              reynoldsMat ρ z.val.1 z.val.2 (βz (autEquiv P τ z k)) (βz k)) := by
    intro τ
    rw [inv_even_eq_prod_sign P τ r]
    have hα_fact :
        (∑ α : (∀ B : ↥P.val, Fin (d B.val.1.card B.val.2.card)),
          ∏ B : ↥P.val,
            ((fac B.val.1.card B.val.2.card : E) *
              reynoldsMat ρ B.val.1.card B.val.2.card
                (cast (by rw [(τ.property B).1, (τ.property B).2]) (α (τ.val B))) (α B))) =
        ∏ z : ↥I, ((fac z.val.1 z.val.2 : E) ^ (typeOf P z.val) *
          ∑ βz : Fin (typeOf P z.val) → Fin (d z.val.1 z.val.2),
            ∏ k : Fin (typeOf P z.val),
              reynoldsMat ρ z.val.1 z.val.2 (βz (autEquiv P τ z k)) (βz k)) := by
      rw [Fintype.sum_equiv (alphaEquiv d P) _
        (fun β => ∏ z : ↥I, ((fac z.val.1 z.val.2 : E) ^ (typeOf P z.val) *
          ∏ k : Fin (typeOf P z.val),
            reynoldsMat ρ z.val.1 z.val.2 (β z (autEquiv P τ z k)) (β z k)))
        (fun α => ?_)]
      · rw [Finset.prod_mul_distrib, Fintype.prod_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.prod_mul_distrib]
      · rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := I)
            (g := fun B : ↥P.val => (B.val.1.card, B.val.2.card))
            (fun B _ => partAll_blk_mem_rectPos P B)]
        rw [← Finset.prod_coe_sort I]
        refine Finset.prod_congr rfl fun z _ => ?_
        have hfac_const : ∀ B ∈ blkFiber P z.val,
            (fac B.val.1.card B.val.2.card : E) = (fac z.val.1 z.val.2 : E) := by
          intro B hB
          have h1 := (Finset.mem_filter.mp hB).2
          have ha : B.val.1.card = z.val.1 := congrArg Prod.fst h1
          have hb : B.val.2.card = z.val.2 := congrArg Prod.snd h1
          rw [ha, hb]
        change (∏ B ∈ blkFiber P z.val, _) =
            (fac z.val.1 z.val.2 : E) ^ (typeOf P z.val) *
              ∏ k : Fin (typeOf P z.val),
                reynoldsMat ρ z.val.1 z.val.2 (alphaEquiv d P α z (autEquiv P τ z k)) (alphaEquiv d P α z k)
        rw [Finset.prod_mul_distrib, Finset.prod_congr rfl hfac_const, Finset.prod_const]
        congr 1
        rw [← Finset.prod_coe_sort (blkFiber P z.val)]
        refine Fintype.prod_equiv (fibEquiv P z) _ _ fun B => ?_
        have hsz := (Finset.mem_filter.mp B.property).2
        have hcastM : ∀ (i₁ j₁ i₂ j₂ : ℕ) (hi : i₁ = i₂) (hj : j₁ = j₂)
            (a : Fin (d i₁ j₁)) (b : Fin (d i₁ j₁)),
            reynoldsMat ρ i₁ j₁ a b =
            reynoldsMat ρ i₂ j₂ (cast (by rw [hi, hj]) a) (cast (by rw [hi, hj]) b) := by
          rintro i₁ j₁ _ _ rfl rfl a b; rfl
        have hcast_alpha : ∀ (B₁ B₂ : ↥P.val) (hB : B₁ = B₂)
            (h₁ : Fin (d B₁.val.1.card B₁.val.2.card) = Fin (d z.val.1 z.val.2))
            (h₂ : Fin (d B₂.val.1.card B₂.val.2.card) = Fin (d z.val.1 z.val.2)),
            cast h₁ (α B₁) = cast h₂ (α B₂) := by
          intro B₁ B₂ hB h₁ h₂; subst hB; rfl
        rw [hcastM _ _ z.val.1 z.val.2 (congrArg Prod.fst hsz) (congrArg Prod.snd hsz)]
        congr 1
        · dsimp only [alphaEquiv, Equiv.coe_fn_mk]
          have hcc : ∀ {α β γ : Type} (h1 : α = β) (h2 : β = γ) (x : α),
              cast h2 (cast h1 x) = cast (h1.trans h2) x := by
            rintro α _ _ rfl rfl x; rfl
          rw [hcc _ _ (α (τ.val B.val))]
          exact hcast_alpha (τ.val B.val) _ (autEquiv_symm_apply P τ z B).symm _ _
        · dsimp only [alphaEquiv, Equiv.coe_fn_mk]
          exact hcast_alpha B.val _ (congrArg Subtype.val ((fibEquiv P z).symm_apply_apply B).symm) _ _
    rw [hα_fact, ← Finset.prod_coe_sort I, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z _ => ?_
    split_ifs
    · have hc : Equiv.Perm.sign (autEquiv P τ z) = Equiv.Perm.sign (fibBlockPerm P τ z.val) :=
        Equiv.Perm.sign_permCongr (fibEquiv P z) (fibBlockPerm P τ z.val)
      rw [hc]
      have hpeq : ∀ (p : Equiv.Perm ↥(blkFiber P z.val)),
          p = fibBlockPerm P τ z.val →
          ∀ (A B : E),
            (Equiv.Perm.sign p : E) * (A * B) =
            A * (Equiv.Perm.sign (fibBlockPerm P τ z.val) : E) * B := by
        rintro _ rfl A B; ring
      exact hpeq _ (by apply Equiv.ext; rintro ⟨B, hB⟩; rfl) _ _
    · ring
  simp_rw [hterm_τ]
  rw [Fintype.sum_equiv (autEquiv P) _
    (fun σ => ∏ z : ↥I,
      ((fac z.val.1 z.val.2 : E) ^ (typeOf P z.val) *
        (if (z.val.1 + z.val.2) % 2 = 0 then (Equiv.Perm.sign (σ z) : E) else 1) *
        ∑ βz : Fin (typeOf P z.val) → Fin (d z.val.1 z.val.2),
          ∏ k : Fin (typeOf P z.val),
            reynoldsMat ρ z.val.1 z.val.2 (βz (σ z k)) (βz k)))
    (fun _ => rfl)]
  rw [← Fintype.prod_sum (f := fun (z : ↥I) (σz : Equiv.Perm (Fin (typeOf P z.val))) =>
    (fac z.val.1 z.val.2 : E) ^ (typeOf P z.val) *
      (if (z.val.1 + z.val.2) % 2 = 0 then (Equiv.Perm.sign σz : E) else 1) *
      ∑ βz : Fin (typeOf P z.val) → Fin (d z.val.1 z.val.2),
        ∏ k : Fin (typeOf P z.val),
          reynoldsMat ρ z.val.1 z.val.2 (βz (σz k)) (βz k))]
  rw [← Finset.prod_coe_sort I]
  refine Finset.prod_congr rfl fun z _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  split_ifs
  · rw [sum_perm_sign_idemp_trace (reynoldsMat ρ z.val.1 z.val.2) (reynoldsMat_mul ρ z.val.1 z.val.2) (typeOf P z.val)]
    rw [reynoldsMat_trace ρ z.val.1 z.val.2]
  · simp_rw [one_mul]
    rw [sum_perm_idemp_trace (reynoldsMat ρ z.val.1 z.val.2) (reynoldsMat_mul ρ z.val.1 z.val.2) (typeOf P z.val)]
    rw [reynoldsMat_trace ρ z.val.1 z.val.2]

private lemma trace_eq_of_equiv
    {E : Type} [Field E] {α β : Type} [Fintype α] [Fintype β] {c : ℕ}
    (M0 : α → α → E) (M1 : β → β → E)
    (f : (α → E) ≃ₗ[E] ((β → E) × (Fin c → E)))
    (hf : ∀ v : α → E,
      f (fun y => ∑ x : α, v x * M0 x y) =
        ((fun y => ∑ x : β, (f v).1 x * M1 x y), (f v).2)) :
    (∑ x : α, M0 x x) = (∑ x : β, M1 x x) + (c : E) := by
  let L0 : Module.End E (α → E) :=
    { toFun := fun v y => ∑ x : α, v x * M0 x y
      map_add' := fun v w => by funext y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by funext y; simp [mul_assoc, Finset.mul_sum] }
  let L1 : Module.End E (β → E) :=
    { toFun := fun v y => ∑ x : β, v x * M1 x y
      map_add' := fun v w => by funext y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by funext y; simp [mul_assoc, Finset.mul_sum] }
  have hconj : f.conj L0 = LinearMap.prodMap L1 LinearMap.id := by
    apply LinearMap.ext
    intro v
    have h := hf (f.symm v)
    rw [f.apply_symm_apply] at h
    exact h
  have htr := (LinearMap.trace_conj' L0 f).symm
  rw [hconj] at htr
  have hpm := LinearMap.congr_fun
    (LinearMap.trace_prodMap E (β → E) (Fin c → E))
    (L1, LinearMap.id)
  simp only [LinearMap.comp_apply, LinearMap.prodMapLinear_apply, LinearMap.prodMap_apply,
    LinearMap.coprod_apply, LinearMap.id_apply] at hpm
  rw [hpm, LinearMap.trace_id, Module.finrank_pi, Fintype.card_fin] at htr
  have htr0 : LinearMap.trace E (α → E) L0 = ∑ x : α, M0 x x := by
    rw [LinearMap.trace_eq_matrix_trace E (Pi.basisFun E α), Matrix.trace]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    change (∑ x' : α, (Pi.single x (1 : E) : α → E) x' * M0 x' x) = M0 x x
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hnot; exfalso; exact hnot (Finset.mem_univ x)
  have htr1 : LinearMap.trace E (β → E) L1 = ∑ x : β, M1 x x := by
    rw [LinearMap.trace_eq_matrix_trace E (Pi.basisFun E β), Matrix.trace]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    change (∑ x' : β, (Pi.single x (1 : E) : β → E) x' * M1 x' x) = M1 x x
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hnot; exfalso; exact hnot (Finset.mem_univ x)
  rw [htr0, htr1] at htr
  exact htr

private noncomputable def entryT
    {E : Type} [Field E]
    {d : ℕ → ℕ → ℕ}
    (ρ : ∀ i j : ℕ, (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) →*
      Module.End E (Fin (d i j) → E))
    (m l t : ℕ) (g : Equiv.Perm (Fin m) × Equiv.Perm (Fin l))
    (x y : IdxT d m l t) : E :=
  let r := Fintype.equivFin ↥(x.1.val)
  let s := Fintype.equivFin ↥(y.1.val)
  let size := fun B : ↥(x.1.val) => B.val.1.card + B.val.2.card
  ∑ τ : ↥(x.1.val) ≃ ↥(y.1.val),
    let inv := (Finset.univ.filter (fun e : ↥(x.1.val) × ↥(x.1.val) =>
      r e.1 < r e.2 ∧ s (τ e.2) < s (τ e.1) ∧
      Even (size e.1) ∧ Even (size e.2))).card
    (-1 : E) ^ inv *
      ∏ B : ↥(x.1.val),
        ∑ a : Equiv.Perm (Fin B.val.1.card),
          ∑ b : Equiv.Perm (Fin B.val.2.card),
            if moved m B.val.1 (τ B).val.1 g.1 a ∧
               moved l B.val.2 (τ B).val.2 g.2 b then
              ∑ k : Fin (d B.val.1.card B.val.2.card),
                if k.val = (y.2 (τ B)).val then
                  ρ B.val.1.card B.val.2.card (a, b) (Pi.single (x.2 B) 1) k
                else 0
            else 0

private lemma main_proof
    (E : Type) [Field E] [CharZero E]
    (c d : ℕ → ℕ → ℕ)
    (ρ : ∀ i j : ℕ, (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) →*
      Module.End E (Fin (d i j) → E))
    (hc00 : c 0 0 = 1)
    (hiso : ∀ m l : ℕ,
      ∃ f : (IdxT d m l 0 → E) ≃ₗ[E] ((IdxT d m l 1 → E) × (Fin (c m l) → E)),
        ∀ g v, f (fun y => ∑ x : IdxT d m l 0, v x * entryT ρ m l 0 g x y) =
          ((fun y => ∑ x : IdxT d m l 1, (f v).1 x * entryT ρ m l 1 g x y), (f v).2)) :
    ∀ m l : ℕ, 0 < m + l →
      let h := fun i j : ℕ => Module.finrank E
        (⨅ g, LinearMap.ker (ρ i j g - 1) : Submodule E (Fin (d i j) → E))
      let I := rectPos m l
      let A := ∑ z ∈ I, MvPolynomial.C ((c z.1 z.2 : ℚ) / fac z.1 z.2) * mon z.1 z.2
      let B := 1 + ∑ z ∈ I, MvPolynomial.C (c z.1 z.2 : ℚ) * mon z.1 z.2
      let logA := ∑ k ∈ Finset.range (m + l),
        MvPolynomial.C ((-1 : ℚ) ^ k / ((k : ℚ) + 1)) * A ^ (k + 1)
      let factors := fun t : ℕ => ∏ z ∈ I,
        if (z.1 + z.2) % 2 = t then (1 - mon z.1 z.2) ^ (h z.1 z.2) else 1
      MvPolynomial.lcoeff ℚ (ix m l) logA = (-1 : ℚ) ^ (m + l - 1) * (d m l : ℚ) / fac m l ∧
      MvPolynomial.lcoeff ℚ (ix m l) (B * factors 1) = MvPolynomial.lcoeff ℚ (ix m l) (factors 0) := by
  let h := fun i j : ℕ => Module.finrank E
    (⨅ g, LinearMap.ker (ρ i j g - 1) : Submodule E (Fin (d i j) → E))
  have hcard : ∀ m l : ℕ, (c m l : ℚ) =
      ∑ P : PartAll m l, (-1 : ℚ) ^ (m + l - P.val.card) *
        ∏ B : ↥P.val, (d B.val.1.card B.val.2.card : ℚ) := by
    intro m l
    obtain ⟨f, _⟩ := hiso m l
    have hfr := LinearEquiv.finrank_eq f
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_sigma, Fintype.card_sigma, Fintype.card_fin] at hfr
    simp only [Fintype.card_pi, Fintype.card_fin] at hfr
    have hq : (∑ P : PartT m l 0, ∏ B : ↥(toPartAll P).val, (d B.val.1.card B.val.2.card : ℚ)) =
        (∑ P : PartT m l 1, ∏ B : ↥(toPartAll P).val, (d B.val.1.card B.val.2.card : ℚ)) + (c m l : ℚ) := by
      exact_mod_cast hfr
    rw [splitPart_sum m l (fun P => ∏ B : ↥P.val, (d B.val.1.card B.val.2.card : ℚ)), hq]
    ring
  have havg : ∀ m l : ℕ, (c m l : ℚ) =
      ∑ P : PartAll m l,
        (∏ z ∈ rectPos m l, (fac z.1 z.2) ^ (typeOf P z) *
          (if (z.1 + z.2) % 2 = 0
           then (-1 : ℚ) ^ (typeOf P z) * ∏ r ∈ Finset.range (typeOf P z), ((h z.1 z.2 : ℚ) - (r : ℚ))
           else ∏ r ∈ Finset.range (typeOf P z), ((h z.1 z.2 : ℚ) + (r : ℚ)))) / fac m l := by
    intro m l
    obtain ⟨f, hf⟩ := hiso m l
    have htr_g : ∀ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin l),
        (∑ x : IdxT d m l 0, entryT ρ m l 0 g x x) =
        (∑ x : IdxT d m l 1, entryT ρ m l 1 g x x) + (c m l : E) :=
      fun g => trace_eq_of_equiv (entryT ρ m l 0 g) (entryT ρ m l 1 g) f (hf g)
    have hsum_g :
        (∑ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin l), ∑ x : IdxT d m l 0, entryT ρ m l 0 g x x) =
        (∑ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin l), ∑ x : IdxT d m l 1, entryT ρ m l 1 g x x) +
          (fac m l : E) * (c m l : E) := by
      have h1 : (∑ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin l),
          ((∑ x : IdxT d m l 1, entryT ρ m l 1 g x x) + (c m l : E))) =
          (∑ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin l), ∑ x : IdxT d m l 1, entryT ρ m l 1 g x x) +
            (fac m l : E) * (c m l : E) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← fac_cast_eq_card]
      rw [← h1]
      exact Finset.sum_congr rfl fun g _ => htr_g g
    have hsum_t : ∀ t : ℕ,
        (∑ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin l), ∑ x : IdxT d m l t, entryT ρ m l t g x x) =
        ∑ P : PartT m l t,
          ∏ z ∈ rectPos m l, (fac z.1 z.2 : E) ^ (typeOf (toPartAll P) z) *
            (if (z.1 + z.2) % 2 = 0
             then ∏ r ∈ Finset.range (typeOf (toPartAll P) z), ((h z.1 z.2 : E) - (r : E))
             else ∏ r ∈ Finset.range (typeOf (toPartAll P) z), ((h z.1 z.2 : E) + (r : E))) := by
      intro t
      simp_rw [Fintype.sum_sigma]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => ?_
      exact (part_trace_swap ρ (toPartAll P)).trans (part_trace_factor ρ (toPartAll P))
    rw [hsum_t 0, hsum_t 1] at hsum_g
    let Fq : PartAll m l → ℚ := fun P =>
      ∏ z ∈ rectPos m l, (fac z.1 z.2) ^ (typeOf P z) *
        (if (z.1 + z.2) % 2 = 0
         then ∏ r ∈ Finset.range (typeOf P z), ((h z.1 z.2 : ℚ) - (r : ℚ))
         else ∏ r ∈ Finset.range (typeOf P z), ((h z.1 z.2 : ℚ) + (r : ℚ)))
    have hE_eq : (((∑ P : PartT m l 0, Fq (toPartAll P)) : ℚ) : E) =
        (((∑ P : PartT m l 1, Fq (toPartAll P)) +
          fac m l * (c m l : ℚ) : ℚ) : E) := by
      have hcastF : ∀ P : PartAll m l, ((Fq P : ℚ) : E) =
          ∏ z ∈ rectPos m l, (fac z.1 z.2 : E) ^ (typeOf P z) *
            (if (z.1 + z.2) % 2 = 0
             then ∏ r ∈ Finset.range (typeOf P z), ((h z.1 z.2 : E) - (r : E))
             else ∏ r ∈ Finset.range (typeOf P z), ((h z.1 z.2 : E) + (r : E))) := by
        intro P
        simp only [Fq, Rat.cast_prod, Rat.cast_mul, Rat.cast_pow]
        refine Finset.prod_congr rfl fun z _ => ?_
        congr 1
        split_ifs <;> simp [Rat.cast_prod]
      push_cast
      simp_rw [hcastF]
      exact hsum_g
    have hq_eq : (∑ P : PartT m l 0, Fq (toPartAll P)) =
        (∑ P : PartT m l 1, Fq (toPartAll P)) +
          fac m l * (c m l : ℚ) := Rat.cast_injective hE_eq
    have hdiff : fac m l * (c m l : ℚ) = ∑ P : PartAll m l, (-1 : ℚ) ^ (m + l - P.val.card) * Fq P := by
      rw [splitPart_sum m l Fq]
      linarith
    have hfac_ne : fac m l ≠ 0 := fac_ne_zero m l
    have hdiv : (c m l : ℚ) = (∑ P : PartAll m l, (-1 : ℚ) ^ (m + l - P.val.card) * Fq P) / fac m l := by
      rw [← hdiff, mul_div_cancel_left₀ _ hfac_ne]
    rw [hdiv, Finset.sum_div]
    refine Finset.sum_congr rfl fun P _ => ?_
    congr 1
    rw [partAll_neg_one_pow_eq_prod P]
    unfold Fq
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z _ => ?_
    split_ifs <;> ring
  intro m l hml
  exact ⟨first_law c d hcard m l hml, second_law c h hc00 havg m l hml⟩

private lemma sum_congr_fintype {α β : Type} [AddCommMonoid β]
    (inst1 inst2 : Fintype α) (F G : α → β) (hFG : ∀ x, F x = G x) :
    @Finset.sum α β _ (@Finset.univ α inst1) F = @Finset.sum α β _ (@Finset.univ α inst2) G := by
  cases Subsingleton.elim inst1 inst2
  exact Finset.sum_congr rfl fun x _ => hFG x

private lemma prod_congr_fintype {α β : Type} [CommMonoid β]
    (inst1 inst2 : Fintype α) (F G : α → β) (hFG : ∀ x, F x = G x) :
    @Finset.prod α β _ (@Finset.univ α inst1) F = @Finset.prod α β _ (@Finset.univ α inst2) G := by
  cases Subsingleton.elim inst1 inst2
  exact Finset.prod_congr rfl fun x _ => hFG x

private lemma filter_congr_dec {α : Type} (s1 s2 : Finset α) (p q : α → Prop)
    (d1 : DecidablePred p) (d2 : DecidablePred q) (hs : s1 = s2) (hpq : ∀ x, p x ↔ q x) :
    @Finset.filter α p d1 s1 = @Finset.filter α q d2 s2 := by
  subst hs
  ext x
  simp only [Finset.mem_filter, hpq]

private lemma ite_congr_dec {α : Type} {p q : Prop} (d1 : Decidable p) (d2 : Decidable q)
    {a1 a2 b1 b2 : α} (hpq : p ↔ q) (ha : p → a1 = a2) (hb : ¬p → b1 = b2) :
    @ite α p d1 a1 b1 = @ite α q d2 a2 b2 := by
  cases d1 with
  | isTrue hp =>
    cases d2 with
    | isTrue _ => exact ha hp
    | isFalse hq => exact absurd (hpq.mp hp) hq
  | isFalse hp =>
    cases d2 with
    | isTrue hq => exact absurd (hpq.mpr hq) hp
    | isFalse _ => exact hb hp

private lemma univ_eq_fintype {α : Type} (i1 i2 : Fintype α) :
    @Finset.univ α i1 = @Finset.univ α i2 := by
  cases Subsingleton.elim i1 i2
  rfl

end MixedCasimirRankSeries

theorem Conjectures.LanglandsBridges.MixedCasimirRankSeries : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E]
      (c d : ℕ → ℕ → ℕ)
      (ρ : ∀ i j : ℕ, (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) →*
        Module.End E (Fin (d i j) → E)),
      let h := fun i j : ℕ => Module.finrank E
        (⨅ g, LinearMap.ker (ρ i j g - 1) : Submodule E (Fin (d i j) → E))
      let moved := fun (n : ℕ) (S T : Finset (Fin n)) (g : Equiv.Perm (Fin n))
          (a : Equiv.Perm (Fin S.card)) =>
        S.map g.toEmbedding = T ∧
        ∀ i ∈ S, ∀ k : Fin S.card, k.val = (S.filter (· < i)).card →
          (a k).val = (T.filter (· < g i)).card
      let Part := fun m l t : ℕ =>
        {P : Finset (Finset (Fin m) × Finset (Fin l)) //
          (∀ B ∈ P, 0 < B.1.card + B.2.card) ∧
          (∀ i : Fin m, ∃! B : ↥P, i ∈ B.val.1) ∧
          (∀ i : Fin l, ∃! B : ↥P, i ∈ B.val.2) ∧
          (m + l - P.card) % 2 = t}
      let Idx := fun m l t : ℕ =>
        Σ P : Part m l t, (∀ B : ↥(P.val), Fin (d B.val.1.card B.val.2.card))
      let act := fun (m l t : ℕ) (g : Equiv.Perm (Fin m) × Equiv.Perm (Fin l))
          (v : Idx m l t → E) (y : Idx m l t) =>
        ∑ x : Idx m l t,
          let r := Fintype.equivFin ↥(x.1.val)
          let s := Fintype.equivFin ↥(y.1.val)
          let size := fun B : ↥(x.1.val) => B.val.1.card + B.val.2.card
          v x * ∑ τ : ↥(x.1.val) ≃ ↥(y.1.val),
            let inv := (Finset.univ.filter (fun e : ↥(x.1.val) × ↥(x.1.val) =>
              r e.1 < r e.2 ∧ s (τ e.2) < s (τ e.1) ∧
              Even (size e.1) ∧ Even (size e.2))).card
            (-1 : E) ^ inv *
              ∏ B : ↥(x.1.val),
                ∑ a : Equiv.Perm (Fin B.val.1.card),
                  ∑ b : Equiv.Perm (Fin B.val.2.card),
                    if moved m B.val.1 (τ B).val.1 g.1 a ∧
                       moved l B.val.2 (τ B).val.2 g.2 b then
                      ∑ k : Fin (d B.val.1.card B.val.2.card),
                        if k.val = (y.2 (τ B)).val then
                          ρ B.val.1.card B.val.2.card (a,b) (Pi.single (x.2 B) 1) k
                        else 0
                    else 0
      let ix := fun i j : ℕ =>
        (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j : Fin 2 →₀ ℕ)
      let mon := fun i j : ℕ => MvPolynomial.monomial (ix i j) (1 : ℚ)
      let fac := fun i j : ℕ => (Nat.factorial i : ℚ) * (Nat.factorial j : ℚ)
      let laws := fun (D H : ℕ → ℕ → ℕ) =>
        ∀ m l : ℕ, 0 < m + l →
          let I := ((Finset.range (m+1)).product (Finset.range (l+1))).filter
            (fun z => 0 < z.1 + z.2)
          let A := ∑ z ∈ I,
            MvPolynomial.C ((c z.1 z.2 : ℚ) / fac z.1 z.2) * mon z.1 z.2
          let B := 1 + ∑ z ∈ I, MvPolynomial.C (c z.1 z.2 : ℚ) * mon z.1 z.2
          let logA := ∑ k ∈ Finset.range (m+l),
            MvPolynomial.C ((-1 : ℚ) ^ k / ((k : ℚ)+1)) * A ^ (k+1)
          let factors := fun t : ℕ => ∏ z ∈ I,
            if (z.1 + z.2) % 2 = t then (1 - mon z.1 z.2) ^ (H z.1 z.2) else 1
          MvPolynomial.lcoeff ℚ (ix m l) logA =
            (-1 : ℚ) ^ (m+l-1) * (D m l : ℚ) / fac m l ∧
          MvPolynomial.lcoeff ℚ (ix m l) (B * factors 1) =
            MvPolynomial.lcoeff ℚ (ix m l) (factors 0)
      c 0 0 = 1 →
      (∀ m l : ℕ, ∃ f : (Idx m l 0 → E) ≃ₗ[E] ((Idx m l 1 → E) × (Fin (c m l) → E)),
        ∀ g v, f (act m l 0 g v) = (act m l 1 g (f v).1, (f v).2)) →
      laws d h ∧
        ∀ D H : ℕ → ℕ → ℕ, laws D H →
          ∀ m l : ℕ, 0 < m + l → D m l = d m l ∧ H m l = h m l) := by
  classical
  intro E _ _ _ c d ρ h moved' Part' Idx' act' ix' mon' fac' laws' hc00 hiso
  have hmoved_eq : ∀ n S T g a, moved' n S T g a ↔ MixedCasimirRankSeries.moved n S T g a := by
    intro n S T g a
    dsimp only [moved', MixedCasimirRankSeries.moved]
    refine and_congr Iff.rfl (forall₂_congr fun i _ => forall_congr' fun k => ?_)
    refine imp_congr ?_ ?_
    · exact iff_of_eq (congrArg (k.val = ·) (congrArg Finset.card
        (MixedCasimirRankSeries.filter_congr_dec S S _ _ _ _ rfl fun _ => Iff.rfl)))
    · exact iff_of_eq (congrArg ((a k).val = ·) (congrArg Finset.card
        (MixedCasimirRankSeries.filter_congr_dec T T _ _ _ _ rfl fun _ => Iff.rfl)))
  have hact_eq : ∀ m l t g v,
      act' m l t g v = fun y => ∑ x : MixedCasimirRankSeries.IdxT d m l t,
        v x * MixedCasimirRankSeries.entryT ρ m l t g x y := by
    intro m l t g v
    funext y
    dsimp only [act', MixedCasimirRankSeries.entryT]
    refine MixedCasimirRankSeries.sum_congr_fintype _ _ _ _ fun x => ?_
    refine congrArg (v x * ·) ?_
    refine MixedCasimirRankSeries.sum_congr_fintype _ _ _ _ fun τ => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg (fun k : ℕ => (-1 : E) ^ k) (congrArg Finset.card ?_)
      exact MixedCasimirRankSeries.filter_congr_dec _ _ _ _ _ _
        (MixedCasimirRankSeries.univ_eq_fintype _ _) (fun _ => Iff.rfl)
    · refine MixedCasimirRankSeries.prod_congr_fintype _ _ _ _ fun B => ?_
      refine MixedCasimirRankSeries.sum_congr_fintype _ _ _ _ fun a => ?_
      refine MixedCasimirRankSeries.sum_congr_fintype _ _ _ _ fun b => ?_
      refine MixedCasimirRankSeries.ite_congr_dec _ _
        (and_congr (hmoved_eq _ _ _ _ _) (hmoved_eq _ _ _ _ _)) (fun _ => ?_) (fun _ => rfl)
      refine MixedCasimirRankSeries.sum_congr_fintype _ _ _ _ fun k => ?_
      exact MixedCasimirRankSeries.ite_congr_dec _ _ Iff.rfl (fun _ => rfl) (fun _ => rfl)
  have hiso' : ∀ m l : ℕ,
      ∃ f : (MixedCasimirRankSeries.IdxT d m l 0 → E) ≃ₗ[E]
          ((MixedCasimirRankSeries.IdxT d m l 1 → E) × (Fin (c m l) → E)),
        ∀ g v, f (fun y => ∑ x : MixedCasimirRankSeries.IdxT d m l 0,
            v x * MixedCasimirRankSeries.entryT ρ m l 0 g x y) =
          ((fun y => ∑ x : MixedCasimirRankSeries.IdxT d m l 1,
            (f v).1 x * MixedCasimirRankSeries.entryT ρ m l 1 g x y), (f v).2) := by
    intro m l
    obtain ⟨f, hf⟩ := hiso m l
    refine ⟨f, fun g v => ?_⟩
    have hfv := hf g v
    rw [hact_eq m l 0 g v, hact_eq m l 1 g (f v).1] at hfv
    exact hfv
  have hmain := MixedCasimirRankSeries.main_proof E c d ρ hc00 hiso'
  have hlaws_iff : ∀ D H : ℕ → ℕ → ℕ, laws' D H ↔
      (∀ m l : ℕ, 0 < m + l →
        let I := MixedCasimirRankSeries.rectPos m l
        let A := ∑ z ∈ I, MvPolynomial.C ((c z.1 z.2 : ℚ) / MixedCasimirRankSeries.fac z.1 z.2) *
          MixedCasimirRankSeries.mon z.1 z.2
        let B := 1 + ∑ z ∈ I, MvPolynomial.C (c z.1 z.2 : ℚ) * MixedCasimirRankSeries.mon z.1 z.2
        let logA := ∑ k ∈ Finset.range (m + l),
          MvPolynomial.C ((-1 : ℚ) ^ k / ((k : ℚ) + 1)) * A ^ (k + 1)
        let factors := fun t : ℕ => ∏ z ∈ I,
          if (z.1 + z.2) % 2 = t then (1 - MixedCasimirRankSeries.mon z.1 z.2) ^ (H z.1 z.2) else 1
        MvPolynomial.lcoeff ℚ (MixedCasimirRankSeries.ix m l) logA =
          (-1 : ℚ) ^ (m + l - 1) * (D m l : ℚ) / MixedCasimirRankSeries.fac m l ∧
        MvPolynomial.lcoeff ℚ (MixedCasimirRankSeries.ix m l) (B * factors 1) =
          MvPolynomial.lcoeff ℚ (MixedCasimirRankSeries.ix m l) (factors 0)) := by
    intro D H
    refine forall₃_congr fun m l _ => ?_
    dsimp only [laws', ix', mon', fac',
      MixedCasimirRankSeries.ix, MixedCasimirRankSeries.mon, MixedCasimirRankSeries.fac]
    have hI : ((Finset.range (m + 1)).product (Finset.range (l + 1))).filter
        (fun z => 0 < z.1 + z.2) = MixedCasimirRankSeries.rectPos m l :=
      MixedCasimirRankSeries.filter_congr_dec _ _ _ _ _ _ rfl (fun _ => Iff.rfl)
    have hfac : ∀ (t : ℕ) (I1 I2 : Finset (ℕ × ℕ))
        (d1 d2 : ∀ z : ℕ × ℕ, Decidable ((z.1 + z.2) % 2 = t)), I1 = I2 →
        (∏ z ∈ I1, @ite (MvPolynomial (Fin 2) ℚ) ((z.1 + z.2) % 2 = t) (d1 z)
          ((1 - MvPolynomial.monomial
            (Finsupp.single (0 : Fin 2) z.1 + Finsupp.single (1 : Fin 2) z.2) (1 : ℚ)) ^ (H z.1 z.2)) 1) =
        (∏ z ∈ I2, @ite (MvPolynomial (Fin 2) ℚ) ((z.1 + z.2) % 2 = t) (d2 z)
          ((1 - MvPolynomial.monomial
            (Finsupp.single (0 : Fin 2) z.1 + Finsupp.single (1 : Fin 2) z.2) (1 : ℚ)) ^ (H z.1 z.2)) 1) := by
      rintro t I1 _ d1 d2 rfl
      refine Finset.prod_congr rfl fun z _ => ?_
      exact MixedCasimirRankSeries.ite_congr_dec (d1 z) (d2 z) Iff.rfl (fun _ => rfl) (fun _ => rfl)
    refine and_congr ?_ ?_
    · rw [hI]
    · refine iff_of_eq (congrArg₂ (· = ·)
        (congrArg (MvPolynomial.lcoeff ℚ _) (congrArg₂ (· * ·) (by rw [hI]) (hfac 1 _ _ _ _ hI)))
        (congrArg (MvPolynomial.lcoeff ℚ _) (hfac 0 _ _ _ _ hI)))
  refine ⟨(hlaws_iff d h).mpr hmain, fun D H hDH =>
    MixedCasimirRankSeries.laws_unique c d h D H ((hlaws_iff D H).mp hDH) hmain⟩
