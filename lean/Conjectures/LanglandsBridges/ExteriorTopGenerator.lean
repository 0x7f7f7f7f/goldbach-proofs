import Mathlib
namespace ExtG
open Finset
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
theorem indep {n : ℕ} (w : Finset (Fin n) → V) (A : Fin n → Module.End K V)
    (hw : w univ ≠ 0)
    (ha : ∀ i S, (i ∈ S → A i (w S) = 0) ∧
      (i ∉ S → ∃ c : K, c ≠ 0 ∧ A i (w S) = c • w (insert i S))) :
    LinearIndependent K w := by
  classical
  have main (k : ℕ) (f : Finset (Fin n) → K) (hf : ∑ S, f S • w S = 0)
      (hs : ∀ S, f S ≠ 0 → n ≤ S.card + k) : ∀ S, f S = 0 := by
    induction k generalizing f with
    | zero =>
      have h (S) (hS : S ≠ univ) : f S = 0 := by
        by_contra hne
        apply hS
        apply eq_univ_of_card
        exact le_antisymm S.card_le_univ (by simpa using hs S hne)
      intro S
      by_cases he : S = univ
      · subst S
        rw [sum_eq_single univ (fun T _ hT => by rw [h T hT,zero_smul]) (by simp)] at hf
        exact (smul_eq_zero.mp hf).resolve_right hw
      exact h S he
    | succ k ih =>
      have h (S) (hS : S ≠ univ) : f S = 0 := by
        obtain ⟨i,hi⟩ : ∃ i, i ∉ S := by
          by_contra! h
          exact hS (eq_univ_iff_forall.mpr h)
        choose! c hc he using fun T => (ha i T).2
        let g := fun T : Finset (Fin n) => if i ∈ T then f (T.erase i) * c (T.erase i) else 0
        have hg : ∑ T, g T • w T = 0 := by
          have eq : ∑ T, A i (f T • w T) = ∑ T, g T • w T := by
            rw [← sum_subset (filter_subset (fun T => i ∉ T) univ) (by
                intro T _ hn
                rw [map_smul,(ha i T).1 (by simpa using hn),smul_zero]),
              ← sum_subset (f := fun T => g T • w T) (filter_subset (fun T => i ∈ T) univ)
                (by intro T _ hn; simp [g,show i ∉ T by simpa using hn])]
            refine sum_bij (fun T _ => insert i T) (by simp) ?_ ?_ ?_
            · intro T hT R hR e
              have t := congrArg (fun U : Finset (Fin n) => U.erase i) e
              simpa only [erase_insert (mem_filter.mp hT).2,erase_insert (mem_filter.mp hR).2] using t
            · intro T hT
              exact ⟨T.erase i,by simp,insert_erase (mem_filter.mp hT).2⟩
            · intro T hT
              have ht := (mem_filter.mp hT).2
              simp [g,erase_insert ht,he T ht,mul_smul]
          rw [← eq,← map_sum,hf,map_zero]
        have hg' : ∀ T, g T ≠ 0 → n ≤ T.card + k := by
          intro T hT
          by_cases ht : i ∈ T
          · have hne : f (T.erase i) ≠ 0 := by intro hn;exact hT (by simp [g,hn])
            have := hs _ hne
            have := card_erase_add_one ht
            omega
          exact (hT (by simp [g,ht])).elim
        have hh := ih g hg hg' (insert i S)
        simpa [g,erase_insert hi,hc S hi] using hh
      intro S
      by_cases he : S = univ
      · subst S
        rw [sum_eq_single univ (fun T _ hT => by rw [h T hT,zero_smul]) (by simp)] at hf
        exact (smul_eq_zero.mp hf).resolve_right hw
      exact h S he
  exact Fintype.linearIndependent_iff.mpr fun f hf => main n f hf (by intros;omega)
end ExtG
namespace ExtG
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
theorem act (n : ℕ) (A : Fin n → Module.End K V) (hz : ∀ i, A i * A i = 0)
    (ha : ∀ i j, i ≠ j → A i * A j = -(A j * A i)) (S : Finset (Fin n)) (i : Fin n) :
    let P := fun T : Finset (Fin n) => (List.ofFn (fun j : Fin n => if j ∈ T then A j else 1)).prod
    (i ∈ S → A i * P S = 0) ∧ (i ∉ S → ∃ c : K, c ≠ 0 ∧ A i * P S = c • P (insert i S)) := by
  let P := fun (l : List (Fin n)) (T : Finset (Fin n)) =>
    (l.map (fun j : Fin n => if j ∈ T then A j else 1)).prod
  have step (j : Fin n) (l : List (Fin n)) (T : Finset (Fin n)) :
      P (j::l) T = (if j ∈ T then A j else 1) * P l T := by simp [P]
  have aux (l : List (Fin n)) (hd : l.Nodup) (hi : i ∈ l) :
      (i ∈ S → A i * P l S = 0) ∧
      (i ∉ S → ∃ c : K, c ≠ 0 ∧ A i * P l S = c • P l (insert i S)) := by
    induction l with
    | nil => simp at hi
    | cons j l ih =>
      obtain ⟨hj,hd⟩ := List.nodup_cons.mp hd
      rw [step,step]
      by_cases h : j = i
      · subst j
        have he : P l (insert i S) = P l S := by
          unfold P
          apply congrArg List.prod
          apply List.map_congr_left
          intro k hk
          have hki : k ≠ i := by rintro rfl;exact hj hk
          simp [hki]
        constructor
        · intro his
          rw [ite_eq_left his, ← mul_assoc, hz, zero_mul]
        · intro his
          exact ⟨1,one_ne_zero,by simp [his,he]⟩
      · have h' := ih hd ((List.mem_cons.mp hi).resolve_left (Ne.symm h))
        by_cases hjs : j ∈ S
        · rw [ite_eq_left hjs, ite_eq_left (Finset.mem_insert_of_mem hjs), ← mul_assoc,
            ha _ _ (Ne.symm h),neg_mul,mul_assoc]
          constructor
          · intro his
            rw [h'.1 his,mul_zero,neg_zero]
          · intro his
            obtain ⟨c,hc,ec⟩ := h'.2 his
            exact ⟨-c,neg_ne_zero.mpr hc,by rw [ec,mul_smul_comm,neg_smul]⟩
        · simpa [hjs,h] using h'
  simp only [List.ofFn_eq_map]
  exact aux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)
end ExtG
namespace ExtG
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
theorem bij {n : ℕ} (w : Finset (Fin n) → V) (hi : LinearIndependent K w)
    (hd : Module.finrank K V ≤ 2^n) :
    Function.Bijective (fun c : Finset (Fin n) → K => ∑ S : Finset (Fin n), c S • w S) := by
  have he : Fintype.card (Finset (Fin n)) = Module.finrank K V :=
    le_antisymm hi.fintype_card_le_finrank (by simpa using hd)
  let b := Module.Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' he).ge
  refine ⟨linearIndependent_iff_injective_fintypeLinearCombination.mp hi, fun y => ?_⟩
  exact ⟨fun i => b.repr y i, by simpa only [b,Module.Basis.mk_apply] using b.sum_repr y⟩
end ExtG

theorem Conjectures.LanglandsBridges.ExteriorTopGenerator : (by
  classical
  exact
    ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (n : ℕ) (A : Fin n → Module.End K V) (v : V),
      (∀ i, A i * A i = 0) →
      (∀ i j, i ≠ j → A i * A j = -(A j * A i)) →
      let P := fun S : Finset (Fin n) =>
        (List.ofFn (fun i : Fin n => if i ∈ S then A i else 1)).prod
      P Finset.univ v ≠ 0 →
      LinearIndependent K (fun S : Finset (Fin n) => P S v) ∧
      (Module.finrank K V ≤ 2 ^ n →
        Function.Bijective (fun c : Finset (Fin n) → K =>
          ∑ S : Finset (Fin n), c S • P S v))) := by
  classical
  intro K V _ _ _ _ n A v hz ha P hp
  have hi : LinearIndependent K (fun S => P S v) := by
    apply ExtG.indep _ A hp
    intro i S
    obtain ⟨h1,h2⟩ := ExtG.act n A hz ha S i
    constructor
    · intro h
      change (A i * P S) v = 0
      have e : A i * P S = 0 := h1 h
      rw [e]
      rfl
    · intro h
      obtain ⟨c,hc,e⟩ := h2 h
      refine ⟨c,hc,?_⟩
      change (A i * P S) v = _
      have eq : A i * P S = c • P (insert i S) := e
      rw [eq]
      rfl
  exact ⟨hi,ExtG.bij _ hi⟩
