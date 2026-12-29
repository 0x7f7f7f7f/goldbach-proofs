import Mathlib
import Conjectures.LanglandsBridges.MixedCasimirRankSeries.Poly

namespace MixedCasimirRankSeries

open scoped BigOperators Classical

def PartAll (m l : ℕ) : Type :=
  {P : Finset (Finset (Fin m) × Finset (Fin l)) //
    (∀ B ∈ P, 0 < B.1.card + B.2.card) ∧
    (∀ i : Fin m, ∃! B : ↥P, i ∈ B.val.1) ∧
    (∀ i : Fin l, ∃! B : ↥P, i ∈ B.val.2)}

noncomputable instance (m l : ℕ) : Fintype (PartAll m l) := by
  unfold PartAll; infer_instance

lemma partAll_sum_cards {m l : ℕ} (P : PartAll m l) :
    (∑ B : ↥P.val, B.val.1.card) = m ∧ (∑ B : ↥P.val, B.val.2.card) = l := by
  constructor
  · have hbij : (∑ B : ↥P.val, B.val.1.card) = Fintype.card (Σ B : ↥P.val, ↥B.val.1) := by
      simp [Fintype.card_sigma]
    rw [hbij]
    have e : (Σ B : ↥P.val, ↥B.val.1) ≃ Fin m :=
      { toFun := fun x => x.2.val
        invFun := fun i => ⟨(P.property.2.1 i).choose, ⟨i, (P.property.2.1 i).choose_spec.1⟩⟩
        left_inv := fun ⟨B, ⟨i, hi⟩⟩ => by
          have hB : (P.property.2.1 i).choose = B :=
            ((P.property.2.1 i).choose_spec.2 B hi).symm
          exact Sigma.ext hB (by subst hB; rfl)
        right_inv := fun i => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  · have hbij : (∑ B : ↥P.val, B.val.2.card) = Fintype.card (Σ B : ↥P.val, ↥B.val.2) := by
      simp [Fintype.card_sigma]
    rw [hbij]
    have e : (Σ B : ↥P.val, ↥B.val.2) ≃ Fin l :=
      { toFun := fun x => x.2.val
        invFun := fun i => ⟨(P.property.2.2 i).choose, ⟨i, (P.property.2.2 i).choose_spec.1⟩⟩
        left_inv := fun ⟨B, ⟨i, hi⟩⟩ => by
          have hB : (P.property.2.2 i).choose = B :=
            ((P.property.2.2 i).choose_spec.2 B hi).symm
          exact Sigma.ext hB (by subst hB; rfl)
        right_inv := fun i => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]

lemma partAll_card_le {m l : ℕ} (P : PartAll m l) : P.val.card ≤ m + l := by
  have ⟨hm, hl⟩ := partAll_sum_cards P
  have hsum : ∑ B : ↥P.val, (B.val.1.card + B.val.2.card) = m + l := by
    rw [Finset.sum_add_distrib, hm, hl]
  have hge : ∑ _B : ↥P.val, 1 ≤ ∑ B : ↥P.val, (B.val.1.card + B.val.2.card) :=
    Finset.sum_le_sum fun B _ => P.property.1 B.val B.property
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one] at hge
  omega

lemma partAll_block_sum_sub_one {m l : ℕ} (P : PartAll m l) :
    ∑ B : ↥P.val, (B.val.1.card + B.val.2.card - 1) = m + l - P.val.card := by
  have ⟨hm, hl⟩ := partAll_sum_cards P
  have hle : ∀ B : ↥P.val, 1 ≤ B.val.1.card + B.val.2.card := fun B => P.property.1 B.val B.property
  have hadd : (∑ B : ↥P.val, (B.val.1.card + B.val.2.card - 1)) + P.val.card = m + l := by
    have h1 : (∑ B : ↥P.val, (B.val.1.card + B.val.2.card - 1)) + (∑ _B : ↥P.val, 1) =
        ∑ B : ↥P.val, ((B.val.1.card + B.val.2.card - 1) + 1) := by
      rw [Finset.sum_add_distrib]
    have h2 : ∑ B : ↥P.val, ((B.val.1.card + B.val.2.card - 1) + 1) =
        ∑ B : ↥P.val, (B.val.1.card + B.val.2.card) :=
      Finset.sum_congr rfl fun B _ => Nat.sub_add_cancel (hle B)
    have h3 : (∑ _B : ↥P.val, (1 : ℕ)) = P.val.card := by simp
    rw [h3] at h1
    rw [h1, h2, Finset.sum_add_distrib, hm, hl]
  omega

def FiberSet (n k : ℕ) (a : Fin k → ℕ) : Finset (Fin n → Fin k) :=
  Finset.univ.filter (fun f => ∀ r : Fin k, (Finset.univ.filter (fun i => f i = r)).card = a r)

lemma card_fiberSet_mul_fac : ∀ (k : ℕ) (n : ℕ) (a : Fin k → ℕ),
    (∑ r : Fin k, a r) = n →
    (FiberSet n k a).card * (∏ r : Fin k, Nat.factorial (a r)) = Nat.factorial n := by
  intro k
  induction k with
  | zero =>
    intro n a hsum
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    subst hsum
    simp [FiberSet]
  | succ k ih =>
    intro n a hsum
    have ha0 : a 0 ≤ n := by
      have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (k + 1)))
      omega
    let m := n - a 0
    have hsum' : (∑ r : Fin k, a r.succ) = m := by
      rw [Fin.sum_univ_succ] at hsum
      omega
    have hcard : (FiberSet n (k + 1) a).card =
        Nat.choose n (a 0) * (FiberSet m k (fun r => a r.succ)).card := by
      have hfib : (FiberSet n (k + 1) a).card =
          ∑ S ∈ Finset.powersetCard (a 0) (Finset.univ : Finset (Fin n)),
            ((FiberSet n (k + 1) a).filter (fun f => Finset.univ.filter (fun i => f i = 0) = S)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise]
        intro f hf
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2 0⟩
      rw [hfib]
      have heach : ∀ S ∈ Finset.powersetCard (a 0) (Finset.univ : Finset (Fin n)),
          ((FiberSet n (k + 1) a).filter (fun f => Finset.univ.filter (fun i => f i = 0) = S)).card =
          (FiberSet m k (fun r => a r.succ)).card := by
        intro S hS
        have hSc0 : S.card = a 0 := (Finset.mem_powersetCard.mp hS).2
        have hSc : (Finset.univ \ S).card = m := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hSc0]
        let e : Fin m ≃o ↥(Finset.univ \ S) := (Finset.univ \ S).orderIsoOfFin hSc
        have hne0 : ∀ (f : Fin n → Fin (k + 1)), Finset.univ.filter (fun i : Fin n => f i = 0) = S →
            ∀ j : Fin m, f (e j).val ≠ 0 := by
          intro f hS' j h0
          have hmem : (e j).val ∈ Finset.univ.filter (fun i : Fin n => f i = 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
          rw [hS'] at hmem
          exact (Finset.mem_sdiff.mp (e j).property).2 hmem
        refine Finset.card_bij
          (fun f hf => fun j : Fin m =>
            (f (e j).val).pred (hne0 f (Finset.mem_filter.mp hf).2 j))
          ?_ ?_ ?_
        · intro f hf
          have hfF := (Finset.mem_filter.mp hf).1
          have hS' := (Finset.mem_filter.mp hf).2
          rw [FiberSet, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun r => ?_⟩
          have heq : (Finset.univ.filter (fun j : Fin m =>
              (f (e j).val).pred (hne0 f hS' j) = r)).card =
              (Finset.univ.filter (fun i : Fin n => f i = r.succ)).card := by
            refine Finset.card_bij (fun j _ => (e j).val) ?_ ?_ ?_
            · intro j hj
              have hgj := (Finset.mem_filter.mp hj).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have := congrArg Fin.succ hgj
              simpa using this
            · intro j₁ _ j₂ _ h
              exact e.injective (Subtype.ext h)
            · intro i hi
              have hfi := (Finset.mem_filter.mp hi).2
              have hnotS : i ∈ Finset.univ \ S := by
                rw [Finset.mem_sdiff]
                refine ⟨Finset.mem_univ _, fun hiS => ?_⟩
                rw [← hS'] at hiS
                have := (Finset.mem_filter.mp hiS).2
                rw [hfi] at this
                exact Fin.succ_ne_zero r this
              refine ⟨e.symm ⟨i, hnotS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · simp [hfi]
              · simp
          rw [heq]
          exact (Finset.mem_filter.mp hfF).2 r.succ
        · intro f₁ hf₁ f₂ hf₂ heq
          have hS₁ := (Finset.mem_filter.mp hf₁).2
          have hS₂ := (Finset.mem_filter.mp hf₂).2
          funext i
          by_cases hi : i ∈ S
          · have h1 : f₁ i = 0 := by rw [← hS₁] at hi; exact (Finset.mem_filter.mp hi).2
            have h2 : f₂ i = 0 := by rw [← hS₂] at hi; exact (Finset.mem_filter.mp hi).2
            rw [h1, h2]
          · have hnotS : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
            have hval := congrFun heq (e.symm ⟨i, hnotS⟩)
            have hsucc := congrArg Fin.succ hval
            have heval : (e (e.symm ⟨i, hnotS⟩)).val = i := by simp
            simpa [heval] using hsucc
        · intro g hg
          let f : Fin n → Fin (k + 1) := fun i =>
            if hi : i ∈ S then 0
            else (g (e.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)).succ
          have hfilt0 : Finset.univ.filter (fun i : Fin n => f i = 0) = S := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
            split_ifs with hi
            · simp [hi]
            · simp [hi, Fin.succ_ne_zero]
          have hfmem : f ∈ (FiberSet n (k + 1) a).filter
              (fun f => Finset.univ.filter (fun i => f i = 0) = S) := by
            rw [Finset.mem_filter, FiberSet, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, fun r => ?_⟩, hfilt0⟩
            refine Fin.cases ?_ ?_ r
            · rw [hfilt0, hSc0]
            · intro r'
              have hcard_eq : (Finset.univ.filter (fun i : Fin n => f i = r'.succ)).card =
                  (Finset.univ.filter (fun j : Fin m => g j = r')).card := by
                refine Finset.card_bij
                  (fun i hi => e.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiS => by
                    have hfi := (Finset.mem_filter.mp hi).2
                    simp only [f, hiS, ↓reduceDIte] at hfi
                    exact (Fin.succ_ne_zero r' hfi.symm).elim⟩⟩)
                  ?_ ?_ ?_
                · intro i hi
                  have hfi := (Finset.mem_filter.mp hi).2
                  have hiS : i ∉ S := fun h => by
                    simp only [f, h, ↓reduceDIte] at hfi
                    exact Fin.succ_ne_zero r' hfi.symm
                  simp only [f, hiS, ↓reduceDIte, Fin.succ_inj] at hfi
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩
                · intro i₁ _ i₂ _ h
                  have h' := congrArg (fun x => (e x).val) h
                  simpa using h'
                · intro j hj
                  have hgj := (Finset.mem_filter.mp hj).2
                  have hnotS : (e j).val ∉ S := (Finset.mem_sdiff.mp (e j).property).2
                  refine ⟨(e j).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                  · simp only [f, hnotS, ↓reduceDIte, Fin.succ_inj]
                    have : e.symm ⟨(e j).val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS⟩⟩ = j := by simp
                    rw [this, hgj]
                  · simp
              rw [hcard_eq]
              exact (Finset.mem_filter.mp hg).2 r'
          refine ⟨f, hfmem, ?_⟩
          funext j
          have hnotS : (e j).val ∉ S := (Finset.mem_sdiff.mp (e j).property).2
          simp only [f, hnotS, ↓reduceDIte, Fin.pred_succ]
          have : e.symm ⟨(e j).val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS⟩⟩ = j := by simp
          rw [this]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hcard, Fin.prod_univ_succ]
    calc Nat.choose n (a 0) * (FiberSet m k (fun r => a r.succ)).card *
          (Nat.factorial (a 0) * ∏ r : Fin k, Nat.factorial (a r.succ))
        = Nat.choose n (a 0) * Nat.factorial (a 0) *
          ((FiberSet m k (fun r => a r.succ)).card * ∏ r : Fin k, Nat.factorial (a r.succ)) := by ring
      _ = Nat.choose n (a 0) * Nat.factorial (a 0) * Nat.factorial m := by rw [ih m _ hsum']
      _ = Nat.factorial n := by
          have := Nat.choose_mul_factorial_mul_factorial ha0
          simpa [m] using this

def OrdPart (m l k : ℕ) : Type :=
  {B : Fin k → Finset (Fin m) × Finset (Fin l) //
    (∀ r : Fin k, 0 < (B r).1.card + (B r).2.card) ∧
    (∀ i : Fin m, ∃! r : Fin k, i ∈ (B r).1) ∧
    (∀ i : Fin l, ∃! r : Fin k, i ∈ (B r).2)}

noncomputable instance (m l k : ℕ) : Fintype (OrdPart m l k) := by
  unfold OrdPart; infer_instance

lemma ordPart_injective {m l k : ℕ} (B : OrdPart m l k) : Function.Injective B.val := by
  intro r₁ r₂ heq
  have hpos := B.property.1 r₁
  by_cases h1 : 0 < (B.val r₁).1.card
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp h1
    have hi2 : i ∈ (B.val r₂).1 := by rw [← heq]; exact hi
    exact (B.property.2.1 i).unique hi hi2
  · have h2 : 0 < (B.val r₁).2.card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h2
    have hj2 : j ∈ (B.val r₂).2 := by rw [← heq]; exact hj
    exact (B.property.2.2 j).unique hj hj2

noncomputable def ordToPartAll {m l k : ℕ} (B : OrdPart m l k) : PartAll m l :=
  ⟨Finset.univ.image B.val,
    by
      intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact B.property.1 r,
    by
      intro i
      obtain ⟨r, hr, huniq⟩ := B.property.2.1 i
      refine ⟨⟨B.val r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩, hr, ?_⟩
      rintro ⟨x, hx⟩ hix
      obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hx
      have hr' : r' = r := huniq r' hix
      subst hr'
      rfl,
    by
      intro j
      obtain ⟨r, hr, huniq⟩ := B.property.2.2 j
      refine ⟨⟨B.val r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩, hr, ?_⟩
      rintro ⟨x, hx⟩ hjx
      obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hx
      have hr' : r' = r := huniq r' hjx
      subst hr'
      rfl⟩

lemma ordToPartAll_card {m l k : ℕ} (B : OrdPart m l k) :
    (ordToPartAll B).val.card = k := by
  unfold ordToPartAll
  rw [Finset.card_image_of_injective _ (ordPart_injective B), Finset.card_univ, Fintype.card_fin]

lemma card_ordPart_of_sizes (m l k : ℕ) (s : Fin k → ℕ × ℕ)
    (hs : ∀ r : Fin k, 0 < (s r).1 + (s r).2)
    (hm : (∑ r : Fin k, (s r).1) = m) (hl : (∑ r : Fin k, (s r).2) = l) :
    ((Finset.univ.filter (fun B : OrdPart m l k =>
        ∀ r, ((B.val r).1.card, (B.val r).2.card) = s r)).card : ℚ) *
      (∏ r : Fin k, fac (s r).1 (s r).2) = fac m l := by
  have hbij : (Finset.univ.filter (fun B : OrdPart m l k =>
        ∀ r, ((B.val r).1.card, (B.val r).2.card) = s r)).card =
      (FiberSet m k (fun r => (s r).1)).card * (FiberSet l k (fun r => (s r).2)).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun B _ => (fun i => (B.property.2.1 i).choose, fun j => (B.property.2.2 j).choose))
      ?_ ?_ ?_
    · intro B hB
      have hBs := (Finset.mem_filter.mp hB).2
      rw [Finset.mem_product, FiberSet, FiberSet, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun r => ?_⟩, ⟨Finset.mem_univ _, fun r => ?_⟩⟩
      · have hfilt : Finset.univ.filter (fun i : Fin m => (B.property.2.1 i).choose = r) = (B.val r).1 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; rw [← h]; exact (B.property.2.1 i).choose_spec.1
          · intro hi; exact ((B.property.2.1 i).choose_spec.2 r hi).symm
        rw [hfilt]
        exact congrArg Prod.fst (hBs r)
      · have hfilt : Finset.univ.filter (fun j : Fin l => (B.property.2.2 j).choose = r) = (B.val r).2 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; rw [← h]; exact (B.property.2.2 j).choose_spec.1
          · intro hj; exact ((B.property.2.2 j).choose_spec.2 r hj).symm
        rw [hfilt]
        exact congrArg Prod.snd (hBs r)
    · intro B₁ _ B₂ _ heq
      have h1 : (fun i => (B₁.property.2.1 i).choose) = (fun i => (B₂.property.2.1 i).choose) :=
        congrArg Prod.fst heq
      have h2 : (fun j => (B₁.property.2.2 j).choose) = (fun j => (B₂.property.2.2 j).choose) :=
        congrArg Prod.snd heq
      apply Subtype.ext
      funext r
      apply Prod.ext
      · ext i
        constructor
        · intro hi
          have hr : (B₁.property.2.1 i).choose = r := ((B₁.property.2.1 i).choose_spec.2 r hi).symm
          have hr2 : (B₂.property.2.1 i).choose = r := (congrFun h1 i).symm.trans hr
          rw [← hr2]; exact (B₂.property.2.1 i).choose_spec.1
        · intro hi
          have hr : (B₂.property.2.1 i).choose = r := ((B₂.property.2.1 i).choose_spec.2 r hi).symm
          have hr1 : (B₁.property.2.1 i).choose = r := (congrFun h1 i).trans hr
          rw [← hr1]; exact (B₁.property.2.1 i).choose_spec.1
      · ext j
        constructor
        · intro hj
          have hr : (B₁.property.2.2 j).choose = r := ((B₁.property.2.2 j).choose_spec.2 r hj).symm
          have hr2 : (B₂.property.2.2 j).choose = r := (congrFun h2 j).symm.trans hr
          rw [← hr2]; exact (B₂.property.2.2 j).choose_spec.1
        · intro hj
          have hr : (B₂.property.2.2 j).choose = r := ((B₂.property.2.2 j).choose_spec.2 r hj).symm
          have hr1 : (B₁.property.2.2 j).choose = r := (congrFun h2 j).trans hr
          rw [← hr1]; exact (B₁.property.2.2 j).choose_spec.1
    · rintro ⟨f, g⟩ hfg
      rw [Finset.mem_product, FiberSet, FiberSet, Finset.mem_filter, Finset.mem_filter] at hfg
      let Bfun : Fin k → Finset (Fin m) × Finset (Fin l) := fun r =>
        (Finset.univ.filter (fun i => f i = r), Finset.univ.filter (fun j => g j = r))
      let B : OrdPart m l k := ⟨Bfun,
        by
          intro r
          have h1 := hfg.1.2 r
          have h2 := hfg.2.2 r
          dsimp only [Bfun]
          rw [h1, h2]
          exact hs r,
        by
          intro i
          refine ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
          intro r hr; exact (Finset.mem_filter.mp hr).2.symm,
        by
          intro j
          refine ⟨g j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
          intro r hr; exact (Finset.mem_filter.mp hr).2.symm⟩
      refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩, ?_⟩
      · exact Prod.ext (hfg.1.2 r) (hfg.2.2 r)
      · apply Prod.ext
        · funext i
          exact (Finset.mem_filter.mp (B.property.2.1 i).choose_spec.1).2.symm
        · funext j
          exact (Finset.mem_filter.mp (B.property.2.2 j).choose_spec.1).2.symm
  have h1 := card_fiberSet_mul_fac k m (fun r => (s r).1) hm
  have h2 := card_fiberSet_mul_fac k l (fun r => (s r).2) hl
  have hnat : ((FiberSet m k (fun r => (s r).1)).card * (FiberSet l k (fun r => (s r).2)).card) *
      (∏ r : Fin k, (Nat.factorial (s r).1 * Nat.factorial (s r).2)) =
      Nat.factorial m * Nat.factorial l := by
    rw [Finset.prod_mul_distrib]
    calc ((FiberSet m k (fun r => (s r).1)).card * (FiberSet l k (fun r => (s r).2)).card) *
          ((∏ r : Fin k, Nat.factorial (s r).1) * (∏ r : Fin k, Nat.factorial (s r).2))
        = ((FiberSet m k (fun r => (s r).1)).card * ∏ r : Fin k, Nat.factorial (s r).1) *
          ((FiberSet l k (fun r => (s r).2)).card * ∏ r : Fin k, Nat.factorial (s r).2) := by ring
      _ = Nat.factorial m * Nat.factorial l := by rw [h1, h2]
  rw [hbij]
  unfold fac
  have hq := congrArg (fun n : ℕ => (n : ℚ)) hnat
  push_cast at hq ⊢
  exact hq

def blkFiber {m l : ℕ} (P : PartAll m l) (z : ℕ × ℕ) : Finset ↥P.val :=
  Finset.univ.filter (fun B : ↥P.val => (B.val.1.card, B.val.2.card) = z)

def typeOf {m l : ℕ} (P : PartAll m l) (z : ℕ × ℕ) : ℕ :=
  (blkFiber P z).card

lemma partAll_blk_mem_rectPos {m l : ℕ} (P : PartAll m l) (B : ↥P.val) :
    (B.val.1.card, B.val.2.card) ∈ rectPos m l := by
  rw [mem_rectPos_iff]
  refine ⟨?_, ?_, P.property.1 B.val B.property⟩
  · simpa using Finset.card_le_univ B.val.1
  · simpa using Finset.card_le_univ B.val.2

lemma typeOf_sum_mul {m l : ℕ} (P : PartAll m l) :
    (∑ z ∈ rectPos m l, typeOf P z * z.1) = m ∧
    (∑ z ∈ rectPos m l, typeOf P z * z.2) = l := by
  have ⟨hm, hl⟩ := partAll_sum_cards P
  constructor
  · have h1 : (∑ z ∈ rectPos m l, typeOf P z * z.1) = ∑ B : ↥P.val, B.val.1.card := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := rectPos m l)
        (g := fun B : ↥P.val => (B.val.1.card, B.val.2.card))
        (fun B _ => partAll_blk_mem_rectPos P B)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have heq : ∀ B ∈ Finset.univ.filter (fun B : ↥P.val => (B.val.1.card, B.val.2.card) = z),
          B.val.1.card = z.1 := fun B hB => congrArg Prod.fst (Finset.mem_filter.mp hB).2
      rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
      rfl
    exact h1.trans hm
  · have h2 : (∑ z ∈ rectPos m l, typeOf P z * z.2) = ∑ B : ↥P.val, B.val.2.card := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := rectPos m l)
        (g := fun B : ↥P.val => (B.val.1.card, B.val.2.card))
        (fun B _ => partAll_blk_mem_rectPos P B)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have heq : ∀ B ∈ Finset.univ.filter (fun B : ↥P.val => (B.val.1.card, B.val.2.card) = z),
          B.val.2.card = z.2 := fun B hB => congrArg Prod.snd (Finset.mem_filter.mp hB).2
      rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
      rfl
    exact h2.trans hl

lemma partAll_neg_one_pow_eq_prod {E : Type*} [Field E] {m l : ℕ} (P : PartAll m l) :
    (-1 : E) ^ (m + l - P.val.card) =
      ∏ z ∈ rectPos m l, if (z.1 + z.2) % 2 = 0 then (-1 : E) ^ (typeOf P z) else 1 := by
  rw [← partAll_block_sum_sub_one P, ← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := rectPos m l)
    (g := fun B : ↥P.val => (B.val.1.card, B.val.2.card))
    (fun B _ => partAll_blk_mem_rectPos P B)]
  refine Finset.prod_congr rfl fun z _ => ?_
  have h1 : ∀ B ∈ blkFiber P z, (-1 : E) ^ (B.val.1.card + B.val.2.card - 1) =
      if (z.1 + z.2) % 2 = 0 then (-1 : E) else 1 := by
    intro B hB
    have hz : B.val.1.card = z.1 ∧ B.val.2.card = z.2 :=
      Prod.mk.inj (Finset.mem_filter.mp hB).2
    rw [hz.1, hz.2]
    have hpos : 0 < z.1 + z.2 := by
      have := P.property.1 B.val B.property
      omega
    rcases Nat.mod_two_eq_zero_or_one (z.1 + z.2) with hpar | hpar
    · simp only [hpar, ↓reduceIte]
      have hodd : Odd (z.1 + z.2 - 1) := by
        rw [Nat.odd_iff]; omega
      exact Odd.neg_one_pow hodd
    · simp only [hpar, one_ne_zero, ↓reduceIte]
      have hev : Even (z.1 + z.2 - 1) := by
        rw [Nat.even_iff]; omega
      exact Even.neg_one_pow hev
  change (∏ B ∈ blkFiber P z, (-1 : E) ^ (B.val.1.card + B.val.2.card - 1)) = _
  rw [Finset.prod_congr rfl h1, Finset.prod_const]
  unfold typeOf
  split_ifs
  · rfl
  · simp

lemma card_partAll_of_type (m l : ℕ) (κ : ℕ × ℕ → ℕ)
    (hm : (∑ z ∈ rectPos m l, κ z * z.1) = m)
    (hl : (∑ z ∈ rectPos m l, κ z * z.2) = l) :
    ((Finset.univ.filter (fun P : PartAll m l => ∀ z ∈ rectPos m l, typeOf P z = κ z)).card : ℚ) *
      (∏ z ∈ rectPos m l, (Nat.factorial (κ z) : ℚ) * (fac z.1 z.2) ^ (κ z)) = fac m l := by
  let I := rectPos m l
  let K := ∑ z ∈ I, κ z
  have hcardSig : Fintype.card (Σ z : ↥I, Fin (κ z.val)) = K := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort I κ
  let eSig : Fin K ≃ (Σ z : ↥I, Fin (κ z.val)) := (Fintype.equivFinOfCardEq hcardSig).symm
  let s : Fin K → ℕ × ℕ := fun r => (eSig r).1.val
  have hs_pos : ∀ r : Fin K, 0 < (s r).1 + (s r).2 := fun r =>
    (Finset.mem_filter.mp (eSig r).1.property).2
  have hs_cnt : ∀ z ∈ I, (Finset.univ.filter (fun r : Fin K => s r = z)).card = κ z := by
    intro z hz
    have hbij : (Finset.univ.filter (fun r : Fin K => s r = z)).card = Fintype.card (Fin (κ z)) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨r, hr⟩ =>
            have h1 : (eSig r).1 = ⟨z, hz⟩ := Subtype.ext (Finset.mem_filter.mp hr).2
            cast (by rw [h1]) (eSig r).2
          invFun := fun j =>
            ⟨eSig.symm ⟨⟨z, hz⟩, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [s]⟩⟩
          left_inv := fun ⟨r, hr⟩ => by
            apply Subtype.ext
            have h1 : (eSig r).1 = ⟨z, hz⟩ := Subtype.ext (Finset.mem_filter.mp hr).2
            have heq : (⟨⟨z, hz⟩, cast (by rw [h1]) (eSig r).2⟩ : Σ w : ↥I, Fin (κ w.val)) = eSig r := by
              refine Sigma.ext h1.symm ?_
              exact cast_heq _ _
            change eSig.symm (⟨⟨z, hz⟩, cast (by rw [h1]) (eSig r).2⟩ : Σ w : ↥I, Fin (κ w.val)) = r
            rw [heq]; simp
          right_inv := fun j => by
            dsimp only
            have h1 : (eSig (eSig.symm ⟨⟨z, hz⟩, j⟩)).1 = ⟨z, hz⟩ := by simp
            have h2 : eSig (eSig.symm ⟨⟨z, hz⟩, j⟩) = ⟨⟨z, hz⟩, j⟩ := by simp
            have hcast : ∀ (p : Σ w : ↥I, Fin (κ w.val)) (hp : p = ⟨⟨z, hz⟩, j⟩) (h1' : p.1 = ⟨z, hz⟩),
                cast (by rw [h1']) p.2 = j := by
              rintro _ rfl _; rfl
            exact hcast _ h2 h1 }
    rw [hbij, Fintype.card_fin]
  have hsm : (∑ r : Fin K, (s r).1) = m := by
    have h1 : (∑ r : Fin K, (s r).1) = ∑ z ∈ I, ∑ r ∈ Finset.univ.filter (fun r : Fin K => s r = z), (s r).1 :=
      (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := I) (g := s)
        (fun r _ => (eSig r).1.property) (fun r => (s r).1)).symm
    rw [h1, ← hm]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hconst : ∀ r ∈ Finset.univ.filter (fun r : Fin K => s r = z), (s r).1 = z.1 :=
      fun r hr => congrArg Prod.fst (Finset.mem_filter.mp hr).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hs_cnt z hz]
  have hsl : (∑ r : Fin K, (s r).2) = l := by
    have h1 : (∑ r : Fin K, (s r).2) = ∑ z ∈ I, ∑ r ∈ Finset.univ.filter (fun r : Fin K => s r = z), (s r).2 :=
      (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := I) (g := s)
        (fun r _ => (eSig r).1.property) (fun r => (s r).2)).symm
    rw [h1, ← hl]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hconst : ∀ r ∈ Finset.univ.filter (fun r : Fin K => s r = z), (s r).2 = z.2 :=
      fun r hr => congrArg Prod.snd (Finset.mem_filter.mp hr).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hs_cnt z hz]
  have hfac_prod : (∏ r : Fin K, fac (s r).1 (s r).2) = ∏ z ∈ I, (fac z.1 z.2) ^ (κ z) := by
    have h1 : (∏ r : Fin K, fac (s r).1 (s r).2) =
        ∏ z ∈ I, ∏ r ∈ Finset.univ.filter (fun r : Fin K => s r = z), fac (s r).1 (s r).2 :=
      (Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := I) (g := s)
        (fun r _ => (eSig r).1.property) (fun r => fac (s r).1 (s r).2)).symm
    rw [h1]
    refine Finset.prod_congr rfl fun z hz => ?_
    have hconst : ∀ r ∈ Finset.univ.filter (fun r : Fin K => s r = z),
        fac (s r).1 (s r).2 = fac z.1 z.2 := fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hs_cnt z hz]
  have hord := card_ordPart_of_sizes m l K s hs_pos hsm hsl
  rw [hfac_prod] at hord
  let OrdS := Finset.univ.filter (fun B : OrdPart m l K => ∀ r, ((B.val r).1.card, (B.val r).2.card) = s r)
  let PartK := Finset.univ.filter (fun P : PartAll m l => ∀ z ∈ I, typeOf P z = κ z)
  have hfib : OrdS.card = PartK.card * ∏ z ∈ I, Nat.factorial (κ z) := by
    have hmaps : ∀ B ∈ OrdS, ordToPartAll B ∈ PartK := by
      intro B hB
      have hBs := (Finset.mem_filter.mp hB).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun z hz => ?_⟩
      unfold typeOf blkFiber
      have hbij : (Finset.univ.filter (fun x : ↥(ordToPartAll B).val => (x.val.1.card, x.val.2.card) = z)).card =
          (Finset.univ.filter (fun r : Fin K => s r = z)).card := by
        symm
        refine Finset.card_bij
          (fun r _ => ⟨B.val r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
          ?_ ?_ ?_
        · intro r hr
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hBs r]
          exact (Finset.mem_filter.mp hr).2
        · intro r₁ _ r₂ _ heq
          exact ordPart_injective B (congrArg Subtype.val heq)
        · intro x hx
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp x.property
          refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext hr⟩
          rw [← hBs r, hr]
          exact (Finset.mem_filter.mp hx).2
      rw [hbij, hs_cnt z hz]
    rw [Finset.card_eq_sum_card_fiberwise (f := ordToPartAll) (t := PartK) (fun B hB =>
      Finset.mem_coe.mpr (hmaps B (Finset.mem_coe.mp hB)))]
    have heach : ∀ P ∈ PartK, (OrdS.filter (fun B => ordToPartAll B = P)).card =
        ∏ z ∈ I, Nat.factorial (κ z) := by
      intro P hP
      have hPtype := (Finset.mem_filter.mp hP).2
      have hcard_prod : (∏ z ∈ I, Nat.factorial (κ z)) =
          Fintype.card (∀ z : ↥I,
            ↥(Finset.univ.filter (fun r : Fin K => s r = z.val)) ≃ ↥(blkFiber P z.val)) := by
        rw [Fintype.card_pi]
        rw [← Finset.prod_coe_sort I (fun z => Nat.factorial (κ z))]
        refine Finset.prod_congr rfl fun z _ => ?_
        have hc1 : Fintype.card ↥(Finset.univ.filter (fun r : Fin K => s r = z.val)) = κ z.val := by
          rw [Fintype.card_coe, hs_cnt z.val z.property]
        have hc2 : Fintype.card ↥(blkFiber P z.val) = κ z.val := by
          rw [Fintype.card_coe]; exact hPtype z.val z.property
        have heq_type : ↥(Finset.univ.filter (fun r : Fin K => s r = z.val)) ≃ ↥(blkFiber P z.val) :=
          Fintype.equivOfCardEq (hc1.trans hc2.symm)
        have hperm_eq : (↥(Finset.univ.filter (fun r : Fin K => s r = z.val)) ≃ ↥(blkFiber P z.val)) ≃
            Equiv.Perm ↥(blkFiber P z.val) :=
          Equiv.equivCongr heq_type (Equiv.refl _)
        rw [Fintype.card_congr hperm_eq, Fintype.card_perm, hc2]
      rw [hcard_prod, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨B, hB⟩ z =>
            have hBs := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
            have hBP : (ordToPartAll B).val = P.val := congrArg Subtype.val (Finset.mem_filter.mp hB).2
            Equiv.ofBijective
              (fun ⟨r, hr⟩ =>
                ⟨⟨B.val r, by rw [← hBP]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    rw [hBs r]; exact (Finset.mem_filter.mp hr).2⟩⟩)
              ((Fintype.bijective_iff_injective_and_card _).mpr
                ⟨fun ⟨r₁, _⟩ ⟨r₂, _⟩ heq =>
                  Subtype.ext (ordPart_injective B (congrArg (fun u : ↥(blkFiber P z.val) => u.val.val) heq)),
                 by
                  rw [Fintype.card_coe, Fintype.card_coe, hs_cnt z.val z.property]
                  exact (hPtype z.val z.property).symm⟩)
          invFun := fun φ =>
            let Bfun : Fin K → Finset (Fin m) × Finset (Fin l) := fun r =>
              let z : ↥I := (eSig r).1
              (φ z ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val.val
            have hBmem : ∀ r, Bfun r ∈ P.val := fun r =>
              (φ (eSig r).1 ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val.property
            have hBsize : ∀ r, ((Bfun r).1.card, (Bfun r).2.card) = s r := fun r =>
              (Finset.mem_filter.mp (φ (eSig r).1 ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).property).2
            have hBbij : Function.Bijective (fun r : Fin K => (⟨Bfun r, hBmem r⟩ : ↥P.val)) := by
              constructor
              · intro r₁ r₂ heq
                have hs12 : s r₁ = s r₂ := by
                  rw [← hBsize r₁, ← hBsize r₂]
                  exact congrArg (fun x : ↥P.val => (x.val.1.card, x.val.2.card)) heq
                have hz12 : (eSig r₁).1 = (eSig r₂).1 := Subtype.ext hs12
                have hcast : ∀ (z₁ z₂ : ↥I) (hz : z₁ = z₂) (hr₁ : s r₁ = z₁.val) (hr₂ : s r₂ = z₂.val),
                    (φ z₁ ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₁⟩⟩).val =
                    (φ z₂ ⟨r₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₂⟩⟩).val → r₁ = r₂ := by
                  rintro z₁ _ rfl hr₁ hr₂ h
                  exact congrArg Subtype.val ((φ z₁).injective (Subtype.ext h))
                exact hcast (eSig r₁).1 (eSig r₂).1 hz12 rfl rfl heq
              · intro x
                let z : ↥I := ⟨(x.val.1.card, x.val.2.card), partAll_blk_mem_rectPos P x⟩
                have hx : x ∈ blkFiber P z.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                let r := ((φ z).symm ⟨x, hx⟩).val
                have hrs : s r = z.val := (Finset.mem_filter.mp ((φ z).symm ⟨x, hx⟩).property).2
                have hzEq : (eSig r).1 = z := Subtype.ext hrs
                refine ⟨r, ?_⟩
                have hcast : ∀ (z' : ↥I) (hz' : z' = z) (hr' : s r = z'.val),
                    (φ z' ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩⟩).val = x := by
                  rintro _ rfl hr'
                  have hsub : (⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩⟩ :
                      ↥(Finset.univ.filter (fun u : Fin K => s u = z.val))) = (φ z).symm ⟨x, hx⟩ :=
                    Subtype.ext rfl
                  rw [hsub, Equiv.apply_symm_apply]
                exact hcast (eSig r).1 hzEq rfl
            let B : OrdPart m l K := ⟨Bfun,
              fun r => P.property.1 (Bfun r) (hBmem r),
              fun i => by
                obtain ⟨x, hx, huniq⟩ := P.property.2.1 i
                obtain ⟨r, hr⟩ := hBbij.2 x
                have hval : Bfun r = x.val := congrArg Subtype.val hr
                refine ⟨r, by dsimp only; rw [hval]; exact hx, fun r' hr' => ?_⟩
                have hx' : (⟨Bfun r', hBmem r'⟩ : ↥P.val) = x := huniq ⟨Bfun r', hBmem r'⟩ hr'
                exact hBbij.1 (hx'.trans hr.symm),
              fun j => by
                obtain ⟨x, hx, huniq⟩ := P.property.2.2 j
                obtain ⟨r, hr⟩ := hBbij.2 x
                have hval : Bfun r = x.val := congrArg Subtype.val hr
                refine ⟨r, by dsimp only; rw [hval]; exact hx, fun r' hr' => ?_⟩
                have hx' : (⟨Bfun r', hBmem r'⟩ : ↥P.val) = x := huniq ⟨Bfun r', hBmem r'⟩ hr'
                exact hBbij.1 (hx'.trans hr.symm)⟩
            ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBsize⟩, by
              apply Subtype.ext
              ext y
              simp only [ordToPartAll, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨r, rfl⟩; exact hBmem r
              · intro hy
                obtain ⟨r, hr⟩ := hBbij.2 ⟨y, hy⟩
                exact ⟨r, congrArg Subtype.val hr⟩⟩⟩
          left_inv := fun ⟨B, _⟩ => by
            apply Subtype.ext; apply Subtype.ext; funext r; rfl
          right_inv := fun φ => by
            funext z
            apply Equiv.ext
            rintro ⟨r, hr⟩
            apply Subtype.ext
            apply Subtype.ext
            have hsr : s r = z.val := (Finset.mem_filter.mp hr).2
            have hzEq : (eSig r).1 = z := Subtype.ext hsr
            have hcast : ∀ (z' : ↥I) (hz' : z' = z) (hr' : s r = z'.val),
                (φ z' ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩⟩).val.val =
                (φ z ⟨r, hr⟩).val.val := by
              rintro _ rfl hr'; rfl
            exact hcast (eSig r).1 hzEq rfl }
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  have hfib_q : (OrdS.card : ℚ) = (PartK.card : ℚ) * ∏ z ∈ I, (Nat.factorial (κ z) : ℚ) := by
    have := congrArg (fun n : ℕ => (n : ℚ)) hfib
    push_cast at this
    exact this
  rw [← hord, hfib_q, Finset.prod_mul_distrib]
  ring

end MixedCasimirRankSeries
