import Conjectures.SampleCompression.PentagonSeparation.Part5

-- Sample compression project, local proof sources, adapted for v4.36.

-- SampleCompressionExchangeSplit
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {D U : Finset X} {H J : Set (X → Bool)} {x : X}

def either (H : Set (X → Bool)) (D : Finset X) (x : X) :=
  {g | g ∈ H ∧ ∀ b : Bool, ∃ h ∈ H, h x = b ∧ label D h = label D g}

noncomputable def tr (H : Set (X → Bool)) (D : Finset X) :=
  (patterns D H).card

lemma realizes : U ∈ patterns D H ↔ ∃ g ∈ H, label D g = U := by
  refine ⟨fun hu => (Finset.mem_filter.mp hu).2,?_⟩
  rintro ⟨_,hg,rfl⟩
  exact mem_patterns _ hg

lemma tr_mono (D : Finset X) (h : H ⊆ J) : tr H D ≤ tr J D := by
  apply Finset.card_le_card
  intro U hu
  obtain ⟨g,hg,rfl⟩ := realizes.mp hu
  exact mem_patterns _ (h hg)

lemma either_mono (H : Set (X → Bool)) (x : X) (hu : U ⊆ D) :
    either H D x ⊆ either H U x := by
  rintro g ⟨hg,h⟩
  refine ⟨hg,fun b => ?_⟩
  obtain ⟨f,hf,hb,eq⟩ := h b
  exact ⟨f,hf,hb,label_eq.mpr fun y hy => label_eq.mp eq y (hu hy)⟩

lemma tr_step (H : Set (X → Bool)) (hx : x ∉ D) :
    tr H (insert x D) = tr H D + tr (either H D x) D := by
  let F (b : Bool) := patterns D {g | g ∈ H ∧ g x = b}
  have un : F false ∪ F true = patterns D H := by
    ext U
    simp only [F,Finset.mem_union,realizes,Set.mem_ofPred_eq]
    constructor
    · rintro (⟨g,⟨hg,_⟩,rfl⟩ | ⟨g,⟨hg,_⟩,rfl⟩) <;> exact ⟨g,hg,rfl⟩
    rintro ⟨g,hg,rfl⟩
    cases h : g x
    · exact Or.inl ⟨g,⟨hg,h⟩,rfl⟩
    exact Or.inr ⟨g,⟨hg,h⟩,rfl⟩
  have inter : F false ∩ F true = patterns D (either H D x) := by
    ext U
    simp only [F,Finset.mem_inter,realizes,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨f,⟨hf,h0⟩,rfl⟩,⟨g,⟨hg,h1⟩,eq⟩⟩
      refine ⟨f,⟨hf,fun b => ?_⟩,rfl⟩
      cases b
      · exact ⟨f,hf,h0,rfl⟩
      exact ⟨g,hg,h1,eq⟩
    rintro ⟨g,⟨_,h⟩,rfl⟩
    obtain ⟨f,hf,h0,e0⟩ := h false
    obtain ⟨u,hu,h1,e1⟩ := h true
    exact ⟨⟨f,⟨hf,h0⟩,e0⟩,⟨u,⟨hu,h1⟩,e1⟩⟩
  have ne (b) (U) (h : U ∈ F b) : x ∉ U := fun hu => hx (sub_patterns h hu)
  have eq : patterns (insert x D) H = F false ∪ (F true).image (insert x) := by
    ext U
    simp only [F,realizes,Finset.mem_union,Finset.mem_image,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g,hg,rfl⟩
      cases e : g x
      · exact Or.inl ⟨g,⟨hg,e⟩,by simp [label,Finset.filter_insert,e]⟩
      exact Or.inr ⟨_,⟨g,⟨hg,e⟩,rfl⟩,by simp [label,Finset.filter_insert,e]⟩
    rintro (⟨g,⟨hg,e⟩,rfl⟩ | ⟨_,⟨g,⟨hg,e⟩,rfl⟩,rfl⟩) <;>
      exact ⟨g,hg,by simp [label,Finset.filter_insert,e]⟩
  have dis : Disjoint (F false) ((F true).image (insert x)) := by
    apply Finset.disjoint_left.mpr
    intro U hu he
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp he
    exact ne _ _ hu (Finset.mem_insert_self _ _)
  have inj : Set.InjOn (insert x) (↑(F true) : Set (Finset X)) := by
    intro U hu V hv he
    simpa only [Finset.erase_insert (ne _ _ hu),Finset.erase_insert (ne _ _ hv)] using
      congrArg (fun W : Finset X => W.erase x) he
  rw [tr,eq,Finset.card_union_of_disjoint dis,Finset.card_image_of_injOn inj,
    ← Finset.card_union_add_card_inter,un,inter]
  rfl

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeEdges
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {D U : Finset X} {H : Set (X → Bool)} {x : X} {d : ℕ}

def Within (H : Set (X → Bool)) (D : Finset X) (d : ℕ) :=
  ∀ U ⊆ D, Shatters H U → U.card ≤ d

lemma lift_split (hu : U ⊆ D) (hs : Shatters (either H D x) U) :
    Shatters H (insert x U) := by
  intro b
  obtain ⟨g,⟨_,he⟩,fit⟩ := hs b
  obtain ⟨f,hf,hb,eq⟩ := he (b x)
  refine ⟨f,hf,fun y hy => ?_⟩
  rcases Finset.mem_insert.mp hy with h|h
  · exact h.symm ▸ hb
  exact (label_eq.mp eq y (hu h)).trans (fit y h)

theorem delete_count (hd : Within H D d) :
    D.card * tr H D ≤ d * tr H D + ∑ y ∈ D, tr H (D.erase y) := by
  induction D using Finset.induction_on generalizing H d with
  | empty => simp
  | @insert x D hx ih =>
    have hv : Within H D d := fun U hu => hd U (hu.trans (Finset.subset_insert _ _))
    have first := ih hv
    let J := either H D x
    have low (U : Finset X) (hu : U ⊆ D) (hs : Shatters J U) : U.card+1 ≤ d := by
      have he := hd (insert x U) (Finset.insert_subset_insert x hu) (lift_split hu hs)
      rwa [Finset.card_insert_of_notMem (fun h => hx (hu h))] at he
    have second : D.card * tr J D + tr J D ≤ d * tr J D + ∑ y ∈ D, tr J (D.erase y) := by
      cases d with
      | zero =>
        have e : tr J D = 0 := by
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro W hw
          obtain ⟨g,hg,_⟩ := realizes.mp hw
          have h0 := low ∅ (Finset.empty_subset _)
            (fun _ => ⟨g,hg,by simp⟩)
          omega
        simp [e]
      | succ a =>
        have ha : Within J D a := fun U hu hs => Nat.le_of_succ_le_succ (low U hu hs)
        have hh := ih ha
        rw [Nat.succ_mul]
        omega
    have sub : (∑ y ∈ D, tr H (D.erase y)) + (∑ y ∈ D, tr J (D.erase y)) ≤
        ∑ y ∈ D, tr H ((insert x D).erase y) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro y hy
      have ne : x ≠ y := fun h => hx (h.symm ▸ hy)
      rw [Finset.erase_insert_of_ne ne, tr_step H (fun h => hx (Finset.mem_of_mem_erase h))]
      exact Nat.add_le_add_left (tr_mono _ (either_mono H x (Finset.erase_subset y D))) _
    rw [Finset.sum_insert hx,Finset.erase_insert hx,Finset.card_insert_of_notMem hx,tr_step H hx]
    change (D.card+1)*(tr H D + tr J D) ≤ d*(tr H D + tr J D) + _
    rw [Nat.succ_mul,Nat.mul_add,Nat.mul_add d]
    omega

theorem split_bound (hd : VCAtMost H d) (hx : x ∉ D)
    (hm : ∀ y ∈ D, tr H (insert x (D.erase y)) ≤ tr H D) :
    (D.card+1-d)*tr (either H D x) D ≤ d*tr H D := by
  have h := delete_count (D := insert x D) (fun U _ => hd U)
  have le : ∑ y ∈ insert x D, tr H ((insert x D).erase y) ≤
      ∑ _y ∈ insert x D, tr H D := by
    apply Finset.sum_le_sum
    intro y hy
    rcases Finset.mem_insert.mp hy with h|h
    · subst y; rw [Finset.erase_insert hx]
    have ne : x ≠ y := fun he => hx (he.symm ▸ h)
    rw [Finset.erase_insert_of_ne ne]
    exact hm y h
  have hv := h.trans (Nat.add_le_add_left le _)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_insert_of_notMem hx,tr_step H hx,
    Nat.mul_add,Nat.mul_add d] at hv
  rw [Nat.sub_mul]
  omega

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeWindow
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H : Set (X → Bool)} {k t d : ℕ} {F : Finset (Sample X)}
variable {A T : Sample X}

noncomputable def dom (T : Sample X) : Finset X := T.image Prod.fst

lemma dom_card (hr : Realizable H T) : (dom T).card = T.card :=
  Finset.card_image_of_injOn (fun _ hp _ hq he => unique hr hp hq he)

def Peak (H : Set (X → Bool)) (F : Finset (Sample X)) (A : Sample X) :=
  ∀ V ∈ F, ∀ D ⊆ dom V, D.card = A.card → tr H D ≤ tr H (dom A)

lemma dom_sub (h : A ⊆ T) : dom A ⊆ dom T := Finset.image_mono Prod.fst h

lemma peak (h : Core H k F) (ht : t ≤ k) :
    ∃ V ∈ F, ∃ A ⊆ V, A.card = t ∧ Peak H F A := by
  let D := F.biUnion fun V => (dom V).powersetCard t
  obtain ⟨U,hu⟩ := h.nonempty
  have e := (dom_card (h.legal U hu).1).trans (h.legal U hu).2
  obtain ⟨W,hw,hc⟩ := Finset.exists_subset_card_eq (show t ≤ (dom U).card by omega)
  have nd : D.Nonempty :=
    ⟨W,Finset.mem_biUnion.mpr ⟨U,hu,Finset.mem_powersetCard.mpr ⟨hw,hc⟩⟩⟩
  obtain ⟨B,hb,hm⟩ := Finset.exists_max_image D (tr H) nd
  obtain ⟨V,hv,hb⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨bs,bc⟩ := Finset.mem_powersetCard.mp hb
  let A := V.filter (fun p => p.1 ∈ B)
  have av : A ⊆ V := Finset.filter_subset _ _
  have ha : dom A = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hp).2
    intro hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (bs hx)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hx⟩,rfl⟩
  have ac := (dom_card (below (h.legal V hv).1 av)).symm.trans
    ((congrArg Finset.card ha).trans bc)
  refine ⟨V,hv,A,av,ac,fun Z hz R hr he => ?_⟩
  rw [ha]
  exact hm _ (Finset.mem_biUnion.mpr
    ⟨Z,hz,Finset.mem_powersetCard.mpr ⟨hr,he.trans ac⟩⟩)

lemma disjoint_residual (h : Core H k F) (ht : T ∈ residual F A) :
    Disjoint (dom A) (dom T) := by
  obtain ⟨V,hv,ha,rfl⟩ := mem_residual.mp ht
  apply Finset.disjoint_left.mpr
  intro x hx he
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp he
  obtain ⟨hq,out⟩ := Finset.mem_sdiff.mp hq
  exact out ((unique (h.legal _ hv).1 hq (ha hp) eq).symm ▸ hp)

theorem peak_split (h : Core H k F) (hd : VCAtMost H d) (hm : Peak H F A)
    (ht : T ∈ residual F A) {p : X × Bool} (hp : p ∈ T) :
    (A.card+1-d)*tr (either H (dom A) p.1) (dom A) ≤ d*tr H (dom A) := by
  have out : p.1 ∉ dom A := fun hx => Finset.disjoint_left.mp (disjoint_residual h ht)
    hx (Finset.mem_image_of_mem Prod.fst hp)
  obtain ⟨V,hv,ha,rfl⟩ := mem_residual.mp ht
  have hc := dom_card (below (h.legal _ hv).1 ha)
  rw [← hc]
  apply split_bound hd out
  intro y hy
  refine hm V hv _ (Finset.insert_subset
    (Finset.mem_image_of_mem Prod.fst (Finset.mem_sdiff.mp hp).1)
    ((Finset.erase_subset _ _).trans (dom_sub ha))) ?_
  rw [Finset.card_insert_of_notMem (fun e => out (Finset.mem_of_mem_erase e)),
    Finset.card_erase_add_one hy,hc]

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeFilter
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X}
variable {k d L : ℕ} {F : Finset (Sample X)} {T : Sample X}

lemma wealth_third (g : X → Bool) (hL : 18*L ≤ T.card)
    (he : 3*(Finset.univ.filter fun p : ↥T => g p.val.1 ≠ p.val.2).card ≤ Fintype.card ↥T) :
    (2:ℚ)^L ≤ wealth g T := by
  let n := (Finset.univ.filter fun p : ↥T => g p.val.1 ≠ p.val.2).card
  have eq (p : ↥T) : bet g p.val * (if g p.val.1 ≠ p.val.2 then 3 else 1) = 3/2 := by
    unfold bet
    by_cases h : g p.val.1 = p.val.2 <;> norm_num [h]
  have hx := Finset.prod_congr (s₁ := Finset.univ) rfl (fun p _ => eq p)
  rw [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.prod_const,Finset.prod_const,
    Finset.card_univ,Fintype.card_coe,← Finset.prod_subtype T (fun _ => Iff.rfl) (bet g)] at hx
  change wealth g T * (3:ℚ)^n = (3/2:ℚ)^T.card at hx
  rw [Fintype.card_coe] at he
  change 3*n ≤ T.card at he
  apply (pow_le_pow_iff_left₀ (by positivity) (wealth_nonneg g T) (by decide : 3 ≠ 0)).mp
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < ((3:ℚ)^n)^3 by positivity)
  rw [← mul_pow (wealth g T),hx]
  calc
    _ ≤ (9/8:ℚ)^T.card * 3^T.card := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · rw [← pow_mul,mul_comm L 3]
        rw [show 18*L = 6*(3*L) by ring] at hL
        apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 9/8) hL)
        rw [pow_mul (9/8:ℚ)]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      · rw [← pow_mul,mul_comm n 3]
        exact pow_le_pow_right₀ (by norm_num) he
    _ = _ := by
      rw [← mul_pow,← pow_mul (3/2:ℚ),mul_comm T.card 3,pow_mul]
      norm_num

noncomputable def errors (T : Sample X) (g : X → Bool) :=
  Finset.univ.filter fun p : ↥T => g p.val.1 ≠ p.val.2

theorem separate [Fintype X] (h : Core J k F) (hd : VCAtMost H d) (hp : 0 < d)
    (G : Finset (X → Bool)) (hg : G.card < 2^L) (hk : 0 < k) (hl : 18*L ≤ k) :
    ∃ T ∈ F, ∃ B ⊆ T, B.card ≤ 32*d ∧
      (∀ g ∈ G, T.card < 3*(errors T g).card) ∧
      (∀ g ∈ H, Fits g B → 4*(errors T g).card < T.card) := by
  obtain ⟨T,ht,hm⟩ := least h G
  have hc := (h.legal T ht).2
  have hn : T.Nonempty := Finset.card_pos.mp (by omega)
  let _ : Nonempty ↥T := hn.to_subtype
  let v (p : ↥T) := p.val.1
  obtain ⟨u,hu⟩ := net (pullback_vcAtMost hd v) hp (fun p => p.val.2)
  let B := Finset.univ.image fun i => (u i).val
  refine ⟨T,ht,B,?_,Finset.card_image_le.trans_eq (by simp),?_,?_⟩
  · intro p hB
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
    exact (u i).property
  · intro g hG
    by_contra! he
    have e : (2:ℚ)^L ≤ wealth g T := wealth_third g (by omega)
      (by rw [Fintype.card_coe]; exact he)
    have le := e.trans ((Finset.single_le_sum (f := fun f => wealth f T)
      (fun f _ => wealth_nonneg f T) hG).trans hm)
    exact hg.not_ge (by exact_mod_cast le)
  intro g hi fit
  have hh (i) : (g ∘ v) (u i) = (u i).val.2 :=
    fit _ _ (Finset.mem_image_of_mem (fun j => (u j).val) (Finset.mem_univ i))
  rw [← Fintype.card_coe T]
  exact hu _ ⟨g,hi,rfl⟩ hh

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeSparse
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D U : Finset X}
variable {k d L a c : ℕ} {F : Finset (Sample X)} {T B : Sample X}

def version (H : Set (X → Bool)) (B : Sample X) := {g | g ∈ H ∧ Fits g B}

noncomputable def flexible (H : Set (X → Bool)) (D U : Finset X) (T : Sample X) :=
  Finset.univ.filter fun p : ↥T => U ∈ patterns D (either H D p.val.1)

lemma many_flexible {g r : X → Bool} (hg : g ∈ H) (hr : r ∈ H)
    (eg : label D g = U) (er : label D r = U)
    (bad : T.card < 3*(errors T r).card) (good : 4*(errors T g).card < T.card) :
    T.card ≤ 12*(flexible H D U T).card := by
  have sub : errors T r ⊆ errors T g ∪ flexible H D U T := by
    intro p hp
    have he := (Finset.mem_filter.mp hp).2
    apply Finset.mem_union.mpr
    by_cases eq : g p.val.1 = p.val.2
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        realizes.mpr ⟨g,⟨hg,fun b => ?_⟩,eg⟩⟩)
      by_cases hb : g p.val.1 = b
      · exact ⟨g,hg,hb,rfl⟩
      refine ⟨r,hr,?_,er.trans eg.symm⟩
      have n : r p.val.1 ≠ g p.val.1 := by rwa [eq]
      cases e : g p.val.1 <;> cases f : r p.val.1 <;> cases b <;>
        simp_all only
    exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

lemma count_flexible {P : Finset (Finset X)}
    (lim : ∀ p ∈ T, a * tr (either H D p.1) D ≤ c)
    (low : ∀ U ∈ P, T.card ≤ 12*(flexible H D U T).card) (ht : 0 < T.card) :
    a * P.card ≤ 12*c := by
  have lo : P.card*T.card ≤ 12*∑ U ∈ P, (flexible H D U T).card := by
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using Finset.sum_le_sum low
  have hi : a*(∑ U ∈ P, (flexible H D U T).card) ≤ T.card*c := by
    simp only [flexible,Finset.card_filter]
    rw [Finset.sum_comm,Finset.mul_sum]
    have eq : T.card*c = ∑ _ : ↥T, c := by simp
    rw [eq]
    apply Finset.sum_le_sum
    intro p _
    rw [← Finset.card_filter]
    exact (Nat.mul_le_mul_left a (Finset.card_le_card
      (show P.filter (· ∈ patterns D (either H D p.val.1)) ⊆
        patterns D (either H D p.val.1) from fun _ e => (Finset.mem_filter.mp e).2))).trans
      (lim _ p.property)
  apply Nat.le_of_mul_le_mul_right _ ht
  rw [Nat.mul_assoc,Nat.mul_assoc,show c*T.card = T.card*c by ring]
  exact (Nat.mul_le_mul_left a lo).trans (by
    rw [mul_left_comm a 12]
    exact Nat.mul_le_mul_left _ hi)

theorem sparse [Fintype X] (h : Core J k F) (hd : VCAtMost H d) (hp : 0 < d)
    (hl : 18*L ≤ k) (hk : 0 < k) (hm : tr H D < 2^L)
    (lim : ∀ T ∈ F, ∀ p ∈ T, a * tr (either H D p.1) D ≤ c) :
    ∃ T ∈ F, ∃ B ⊆ T, B.card ≤ 32*d ∧ a * tr (version H B) D ≤ 12*c := by
  have r : ∀ U : Finset X, ∃ g, U ∈ patterns D H → g ∈ H ∧ label D g = U := by
    intro U
    by_cases hu : U ∈ patterns D H
    · obtain ⟨g,hg,eg⟩ := realizes.mp hu
      exact ⟨g,fun _ => ⟨hg,eg⟩⟩
    exact ⟨fun _ => false,fun e => (hu e).elim⟩
  choose f hf using r
  obtain ⟨T,ht,B,hb,bs,bad,good⟩ := separate h hd hp ((patterns D H).image f)
    (Finset.card_image_le.trans_lt hm) hk hl
  refine ⟨T,ht,B,hb,bs,count_flexible (lim T ht) ?_ (by rwa [(h.legal T ht).2])⟩
  intro U hu
  obtain ⟨g,⟨hg,fit⟩,rfl⟩ := realizes.mp hu
  have m := mem_patterns D hg
  exact many_flexible hg (hf _ m).1 rfl (hf _ m).2
    (bad _ (Finset.mem_image_of_mem f m)) (good _ hg fit)

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeChain
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H : Set (X → Bool)} {D : Finset X} {x : X}
variable {k r : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

lemma branches (H : Set (X → Bool)) (D : Finset X) (x : X) :
    tr {g | g ∈ H ∧ g x = false} D + tr {g | g ∈ H ∧ g x = true} D =
      tr H D + tr (either H D x) D := by
  let F (b : Bool) := patterns D {g | g ∈ H ∧ g x = b}
  have un : F false ∪ F true = patterns D H := by
    ext U
    simp only [F,Finset.mem_union,realizes,Set.mem_ofPred_eq]
    constructor
    · rintro (⟨g,⟨hg,_⟩,rfl⟩ | ⟨g,⟨hg,_⟩,rfl⟩) <;> exact ⟨g,hg,rfl⟩
    rintro ⟨g,hg,rfl⟩
    cases h : g x
    · exact Or.inl ⟨g,⟨hg,h⟩,rfl⟩
    exact Or.inr ⟨g,⟨hg,h⟩,rfl⟩
  have inter : F false ∩ F true = patterns D (either H D x) := by
    ext U
    simp only [F,Finset.mem_inter,realizes,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨f,⟨hf,h0⟩,rfl⟩,⟨g,⟨hg,h1⟩,eq⟩⟩
      refine ⟨f,⟨hf,fun b => ?_⟩,rfl⟩
      cases b
      · exact ⟨f,hf,h0,rfl⟩
      exact ⟨g,hg,h1,eq⟩
    rintro ⟨g,⟨_,h⟩,rfl⟩
    obtain ⟨f,hf,h0,e0⟩ := h false
    obtain ⟨u,hu,h1,e1⟩ := h true
    exact ⟨⟨f,⟨hf,h0⟩,e0⟩,⟨u,⟨hu,h1⟩,e1⟩⟩
  unfold tr
  rw [← un,← inter]
  exact (Finset.card_union_add_card_inter (F false) (F true)).symm

lemma version_insert (H : Set (X → Bool)) (B : Sample X) (x : X) (b : Bool) :
    version H (insert (x,b) B) = {g | g ∈ version H B ∧ g x = b} := by
  ext g
  constructor
  · rintro ⟨hg,fit⟩
    exact ⟨⟨hg,fun _ _ e => fit _ _ (Finset.mem_insert_of_mem e)⟩,
      fit x b (Finset.mem_insert_self _ _)⟩
  rintro ⟨⟨hg,fit⟩,he⟩
  refine ⟨hg,fun y c hc => ?_⟩
  rcases Finset.mem_insert.mp hc with h|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact he
  exact fit _ _ h

lemma tr_pos (hv : Realizable H V) (hb : B ⊆ V) (D : Finset X) :
    1 ≤ tr (version H B) D := by
  obtain ⟨g,hg,he⟩ := below hv hb
  exact Finset.card_pos.mpr ⟨_,mem_patterns D (show g ∈ version H B from ⟨hg,he⟩)⟩

lemma tr_power (H : Set (X → Bool)) (D : Finset X) : tr H D ≤ 2^D.card :=
  (Finset.card_le_card (Finset.filter_subset _ D.powerset)).trans_eq (Finset.card_powerset D)

def Retains (H : Set (X → Bool)) (F : Finset (Sample X)) (A B : Sample X) :=
  ∀ W ∈ F, A ⊆ W → B ⊆ W → ∀ p ∈ W, p ∉ A → p ∉ B →
    3*tr (version H B) (dom A) < 4*tr (version H (insert p B)) (dom A)

theorem stabilize (h : Core H k F) (hv : V ∈ F) (ha : A ⊆ V) (hb : B ⊆ V)
    (dis : Disjoint A B) (budget : 3^r * tr (version H B) (dom A) < 4^r) :
    ∃ W ∈ F, A ⊆ W ∧ ∃ C ⊆ W, Disjoint A C ∧ C.card < B.card+r ∧ Retains H F A C := by
  induction r generalizing V B with
  | zero =>
    have ht := tr_pos (h.legal _ hv).1 hb (dom A)
    simp only [pow_zero,one_mul] at budget
    omega
  | succ r ih =>
    by_cases ok : Retains H F A B
    · exact ⟨V,hv,ha,B,hb,dis,by omega,ok⟩
    unfold Retains at ok
    push Not at ok
    obtain ⟨W,hw,aw,bw,p,hp,np,nb,low⟩ := ok
    have bd : 3^r * tr (version H (insert p B)) (dom A) < 4^r := by
      apply Nat.lt_of_mul_lt_mul_left (a := 4)
      rw [mul_left_comm 4]
      apply lt_of_le_of_lt (Nat.mul_le_mul_left _ low)
      rw [pow_succ,pow_succ, mul_assoc, mul_comm (4^r)] at budget
      exact budget
    have ds : Disjoint A (insert p B) :=
      Finset.disjoint_left.mpr (fun y hy he => (Finset.mem_insert.mp he).elim
        (fun e => np (e ▸ hy)) (Finset.disjoint_left.mp dis hy))
    obtain ⟨Z,hz,az,C,cz,ac,small,ret⟩ :=
      ih hw aw (Finset.insert_subset hp bw) ds bd
    rw [Finset.card_insert_of_notMem nb] at small
    exact ⟨Z,hz,az,C,cz,ac,by omega,ret⟩

theorem stable (h : Core H k F) (hv : V ∈ F) (ha : A ⊆ V) (pos : 0 < A.card) :
    ∃ W ∈ F, A ⊆ W ∧ ∃ C ⊆ W, Disjoint A C ∧ C.card < 3*A.card ∧ Retains H F A C := by
  have ac := dom_card (below (h.legal _ hv).1 ha)
  have bd : 3^(3*A.card) * tr (version H ∅) (dom A) < 4^(3*A.card) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (tr_power _ _))
    rw [ac,pow_mul,pow_mul (4:ℕ),← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) pos.ne'
  simpa only [Finset.card_empty,zero_add] using
    stabilize h hv ha (Finset.empty_subset _) (by simp) bd

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeRegion
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

def zone (H : Set (X → Bool)) (d : ℕ) (D : Finset X) (B : Sample X) : Set X :=
  {x | x ∉ D ∧ x ∉ dom B ∧
    (D.card+1-d)*tr (either H D x) D ≤ d * tr H D ∧
    tr (version H B) D < 2 * tr (either (version H B) D x) D}

lemma available (h : Core H k F) (hv : V ∈ F)
    (room : A.card + B.card < k) :
    ∃ p ∈ V, p ∉ A ∧ p ∉ B := by
  by_contra! hh
  have le : V ⊆ A ∪ B := fun p hp => Finset.mem_union.mpr (or_iff_not_imp_left.mpr (hh p hp))
  have bad := (Finset.card_le_card le).trans (Finset.card_union_le _ _)
  rw [(h.legal _ hv).2] at bad
  omega

lemma fresh_out (hx : Fresh V x) (ha : A ⊆ V) : x ∉ dom A := by
  intro e
  obtain ⟨⟨y,b⟩,hy,eq⟩ := Finset.mem_image.mp e
  change y = x at eq
  subst y
  exact hx b (ha hy)

lemma inside (h : Core H k F) (hd : VCAtMost H d)
    (hm : Peak H F A) (ret : Retains H F A B) (room : A.card + B.card < k)
    (hv : V ∈ F) (av : A ⊆ V) (bv : B ⊆ V) (mv : Move H F V x) :
    x ∈ zone H d (dom A) B := by
  obtain ⟨p,hp,pa,pb⟩ := available h hv room
  have xa := fresh_out mv.1 av
  have xb := fresh_out mv.1 bv
  have a (b) : A ⊆ swapIn V p x b :=
    fun _ e => Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun eq => pa (eq ▸ e),av e⟩)
  have b' (b) : B ⊆ swapIn V p x b :=
    fun _ e => Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun eq => pb (eq ▸ e),bv e⟩)
  have m (b) := (mv.2 b).2 p hp
  have na (b) : (x,b) ∉ A := fun e => mv.1 b (av e)
  have nb (b) : (x,b) ∉ B := fun e => mv.1 b (bv e)
  refine ⟨xa,xb,?_,?_⟩
  · have hr : swapIn V p x false \ A ∈ residual F A :=
      mem_residual.mpr ⟨_,m false,a false,rfl⟩
    rw [dom_card (below (h.legal _ hv).1 av)]
    exact peak_split h hd hm hr (p := (x,false))
      (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,na false⟩)
  have le (b) := ret _ (m b) (a b) (b' b) (x,b)
    (Finset.mem_insert_self _ _) (na b) (nb b)
  have he := branches (version H B) (dom A) x
  rw [← version_insert,← version_insert] at he
  have h0 := le false
  have h1 := le true
  omega

def MovesIn (H : Set (X → Bool)) (F : Finset (Sample X)) (Z : Set X) :=
  ∀ V ∈ F, ∃ x ∈ Z, Move H F V x

theorem localize (h : Core H k F) (hd : VCAtMost H d) (ht : 0 < t) (hk : 4*t ≤ k) :
    ∃ A B : Sample X, A.card = t ∧ B.card < 3*t ∧ Disjoint (dom A) (dom B) ∧
      Realizable H (A ∪ B) ∧ ∃ G, Core (version H (A ∪ B)) (k-(A ∪ B).card) G ∧
        MovesIn (version H (A ∪ B)) G (zone H d (dom A) B) := by
  obtain ⟨V,hv,A,av,ac,hm⟩ := peak h (show t ≤ k by omega)
  obtain ⟨W,hw,aw,B,bw,ds,bc,ret⟩ := stable h hv av (by omega)
  have sub := Finset.union_subset aw bw
  have dd : Disjoint (dom A) (dom B) := by
    have e : W \ A ∈ residual F A := mem_residual.mpr ⟨_,hw,aw,rfl⟩
    apply Disjoint.mono_right _ (disjoint_residual h e)
    exact dom_sub (fun _ hb => Finset.mem_sdiff.mpr
      ⟨bw hb,fun ha => Finset.disjoint_left.mp ds ha hb⟩)
  let C := A ∪ B
  have mv : MovesIn (version H C) (residual F C) (zone H d (dom A) B) := by
    intro T ht'
    obtain ⟨U,hu,cu,rfl⟩ := mem_residual.mp ht'
    obtain ⟨au,bu⟩ := Finset.union_subset_iff.mp cu
    obtain ⟨x,hx⟩ := h.move U hu
    refine ⟨x,inside h hd hm ret (by omega) hu au bu hx,?_⟩
    obtain ⟨hx,ms⟩ := hx
    refine ⟨fun b e => hx b (Finset.mem_sdiff.mp e).1,fun b => ?_⟩
    obtain ⟨⟨g,hg,fit⟩,next⟩ := ms b
    refine ⟨⟨g,⟨hg,fun _ _ e => fit _ _ (Finset.mem_insert_of_mem (cu e))⟩,?_⟩,?_⟩
    · exact fun _ _ e => fit _ _ (Finset.insert_subset_insert _ Finset.sdiff_subset e)
    intro p hp
    obtain ⟨hp,out⟩ := Finset.mem_sdiff.mp hp
    refine mem_residual.mpr ⟨_,next _ hp,?_,?_⟩
    · intro q hq
      have ne : q ≠ p := by rintro rfl; contradiction
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,cu hq⟩)
    ext q
    by_cases he : q = (x,b)
    · have n : (x,b) ∉ C := fun he => hx b (cu he)
      simp [he,swapIn,n]
    simp [swapIn,he,and_assoc]
  refine ⟨A,B,ac,by omega,dd,below (h.legal _ hw).1 sub,_,reply_core h hw sub ?_,mv⟩
  intro U hu cu
  obtain ⟨x,_,hx⟩ := mv _ (mem_residual.mpr ⟨_,hu,cu,rfl⟩)
  exact ⟨x,hx⟩

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeLocal
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

variable {Z : Set X}

def Over (Z : Set X) (T : Sample X) := ∀ p ∈ T, p.1 ∈ Z

lemma clean (h : Core H k F) (hz : MovesIn H F Z) :
    ∃ G, Core H k G ∧ MovesIn H G Z ∧ ∀ T ∈ G, Over Z T := by
  let G := F.filter (Over Z)
  let bad (T : Sample X) := T.filter (fun p => p.1 ∉ Z)
  have ne : G.Nonempty := by
    obtain ⟨T,ht,hm⟩ := Finset.exists_min_image F (fun W => (bad W).card) h.nonempty
    refine ⟨T,Finset.mem_filter.mpr ⟨ht,?_⟩⟩
    intro p hp
    by_contra out
    obtain ⟨x,hx,_,mv⟩ := hz T ht
    have sub : bad (swapIn T p x false) ⊆ (bad T).erase p := by
      intro q hq
      obtain ⟨hq,qn⟩ := Finset.mem_filter.mp hq
      rcases Finset.mem_insert.mp hq with e|e
      · subst q; exact (qn hx).elim
      obtain ⟨n,qt⟩ := Finset.mem_erase.mp e
      exact Finset.mem_erase.mpr ⟨n,Finset.mem_filter.mpr ⟨qt,qn⟩⟩
    have sm := Finset.card_erase_lt_of_mem (s := bad T) (Finset.mem_filter.mpr ⟨hp,out⟩)
    exact sm.not_ge ((hm _ ((mv false).2 p hp)).trans (Finset.card_le_card sub))
  have mv : MovesIn H G Z := by
    intro V hv
    obtain ⟨hv,good⟩ := Finset.mem_filter.mp hv
    obtain ⟨x,hx,fr,ok⟩ := hz V hv
    refine ⟨x,hx,fr,fun b => ⟨(ok b).1,fun p hp =>
      Finset.mem_filter.mpr ⟨(ok b).2 _ hp,?_⟩⟩⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with e|e
    · exact e.symm ▸ hx
    exact good _ (Finset.mem_of_mem_erase e)
  refine ⟨G,⟨ne,fun T ht => h.legal _ (Finset.mem_filter.mp ht).1,?_⟩,mv,
    fun _ e => (Finset.mem_filter.mp e).2⟩
  intro T ht
  obtain ⟨x,_,hx⟩ := mv T ht
  exact ⟨x,hx⟩

lemma representatives (H : Set (X → Bool)) (D : Finset X) :
    ∃ G : Finset (X → Bool), (↑G : Set (X → Bool)) ⊆ H ∧ G.card ≤ tr H D ∧
      ∀ g ∈ H, ∃ f ∈ G, ∀ x ∈ D, f x = g x := by
  have r : ∀ U : Finset X, ∃ g, U ∈ patterns D H → g ∈ H ∧ label D g = U := by
    intro U
    by_cases hu : U ∈ patterns D H
    · obtain ⟨g,hg,eg⟩ := realizes.mp hu
      exact ⟨g,fun _ => ⟨hg,eg⟩⟩
    exact ⟨fun _ => false,fun e => (hu e).elim⟩
  choose f hf using r
  refine ⟨(patterns D H).image f,?_,Finset.card_image_le,fun g hg => ?_⟩
  · intro g hg
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hg
    exact (hf U hu).1
  have m := mem_patterns D hg
  exact ⟨_,Finset.mem_image_of_mem f m,label_eq.mp (hf _ m).2⟩

theorem local_size [Fintype X] {r L : ℕ} (h : Core H k F) (hz : MovesIn H F Z)
    (hd : VCAtMost H d) (hp : 0 < d) (hs : 32*d*r+6*L ≤ k) :
    2^(r*L) < tr H Z.toFinset := by
  obtain ⟨G,hsb,hn,hg⟩ := representatives H Z.toFinset
  obtain ⟨E,he,eh,good⟩ := clean h hz
  have rep (T : Sample X) (ok : Over Z T) (real : Realizable H T) :
      Realizable (↑G : Set (X → Bool)) T := by
    obtain ⟨g,hg',fit⟩ := real
    obtain ⟨f,hf,agree⟩ := hg _ hg'
    refine ⟨f,hf,fun y b e => ?_⟩
    exact (agree y (Set.mem_toFinset.mpr (ok _ e))).trans (fit _ _ e)
  have hc : Core (↑G : Set (X → Bool)) k E := by
    refine ⟨he.nonempty,fun T ht => ⟨rep T (good _ ht) (he.legal _ ht).1,
      (he.legal _ ht).2⟩,?_⟩
    intro T ht
    obtain ⟨x,hx,fr,mv⟩ := eh T ht
    refine ⟨x,fr,fun b => ⟨rep _ ?_ (mv b).1,(mv b).2⟩⟩
    intro p ep
    rcases Finset.mem_insert.mp ep with e|e
    · exact e.symm ▸ hx
    exact good _ ht _ e
  have vc : VCAtMost (↑G : Set (X → Bool)) d := by
    intro U hu
    apply hd
    intro b
    obtain ⟨g,hg',fit⟩ := hu b
    exact ⟨g,hsb hg',fit⟩
  exact (core_size vc hp hc hs).trans_le hn

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeReduction
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

variable {m r L : ℕ}

def ZoneBound (H : Set (X → Bool)) (d t m : ℕ) :=
  ∀ A B : Sample X, A.card = t → B.card < 3*t → Disjoint (dom A) (dom B) →
    Realizable H (A ∪ B) → ∀ Z : Finset X, (↑Z : Set X) ⊆ zone H d (dom A) B →
    tr (version H (A ∪ B)) Z ≤ m

lemma version_vc (hd : VCAtMost H d) (A : Sample X) : VCAtMost (version H A) d := by
  intro U hu
  apply hd
  intro b
  obtain ⟨g,hg,fit⟩ := hu b
  exact ⟨g,hg.1,fit⟩

theorem zone_finite [Fintype X] (hd : VCAtMost H d) (hp : 0 < d) (ht : 0 < t)
    (hb : ZoneBound H d t (2^(r*L))) : Compressible H (4*t + 32*d*r + 6*L) := by
  apply compress
  intro F h
  obtain ⟨A,B,ac,bc,ds,hr,G,hg,hz⟩ := localize h hd ht (by omega)
  have le := Finset.card_union_le A B
  have lt := local_size (r := r) (L := L) hg hz (version_vc hd _) hp (by omega)
  exact lt.not_ge (hb _ _ ac bc ds hr _ (by simp))

open Compactness
variable {Y : Finset X}

def up (Y : Finset X) : ↥Y ↪ X := ⟨Subtype.val,Subtype.val_injective⟩

lemma dom_map (T : Sample ↥Y) : dom (T.map (sampleEmbed Y)) = (dom T).map (up Y) := by
  ext x
  simp only [dom,Finset.mem_image,Finset.mem_map]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,rfl⟩
  rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
  exact ⟨_,⟨p,hp,rfl⟩,rfl⟩

lemma version_map (T : Sample ↥Y) :
    version (Restrict H Y) T = Restrict (version H (T.map (sampleEmbed Y))) Y := by
  ext f
  constructor
  · rintro ⟨⟨g,hg,rfl⟩,fit⟩
    refine ⟨g,⟨hg,?_⟩,rfl⟩
    intro x b e
    obtain ⟨⟨y,c⟩,hy,eq⟩ := Finset.mem_map.mp e
    change (y.val,c) = (x,b) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact fit _ _ hy
  rintro ⟨g,⟨hg,fit⟩,rfl⟩
  exact ⟨⟨g,hg,rfl⟩,fun x b e => fit _ _ (Finset.mem_map.mpr ⟨(x,b),e,rfl⟩)⟩

lemma tr_map (H : Set (X → Bool)) (S : Finset ↥Y) :
    tr (Restrict H Y) S = tr H (S.map (up Y)) := by
  have lab (g : X → Bool) :
      (label S (fun x => g x.val)).map (up Y) = label (S.map (up Y)) g := by
    ext x
    simp only [label,Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨y,⟨hy,he⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,he⟩
    rintro ⟨⟨y,hy,rfl⟩,he⟩
    exact ⟨y,⟨hy,he⟩,rfl⟩
  let e : Finset ↥Y ↪ Finset X := ⟨Finset.map (up Y), Finset.map_injective _⟩
  have eq : (patterns S (Restrict H Y)).map e = patterns (S.map (up Y)) H := by
    ext U
    rw [Finset.mem_map,realizes]
    constructor
    · rintro ⟨W,hw,rfl⟩
      obtain ⟨_,⟨g,hg,rfl⟩,rfl⟩ := realizes.mp hw
      exact ⟨g,hg,(lab g).symm⟩
    rintro ⟨g,hg,rfl⟩
    exact ⟨_,mem_patterns S (show (fun x : ↥Y => g x.val) ∈ Restrict H Y from
      ⟨g,hg,rfl⟩),lab g⟩
  rw [tr,tr,← eq,Finset.card_map]

lemma mapped_insert {U : Type} (f : U ↪ X) (S : Finset U) (y : U) :
    (insert y S).map f = insert (f y) (S.map f) := Finset.map_insert _ _ _

lemma split_map (H : Set (X → Bool)) {S : Finset ↥Y} {y : ↥Y} (hy : y ∉ S) :
    tr (either (Restrict H Y) S y) S =
      tr (either H (S.map (up Y)) y.val) (S.map (up Y)) := by
  have ne : up Y y ∉ S.map (up Y) := by simpa only [Finset.mem_map'] using hy
  have he := (tr_step (Restrict H Y) hy).symm.trans (tr_map H _)
  have map := mapped_insert (up Y) S y
  have ee := he.trans ((congrArg (tr H) map).trans (tr_step H ne))
  rw [tr_map] at ee
  exact Nat.add_left_cancel ee

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeApply
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

open Compactness
variable {Y : Finset X} {m r L : ℕ}

lemma zone_map {A B : Sample ↥Y} {y : ↥Y}
    (hx : y ∈ zone (Restrict H Y) d (dom A) B) :
    up Y y ∈ zone H d (dom (A.map (sampleEmbed Y))) (B.map (sampleEmbed Y)) := by
  obtain ⟨na,nb,lo,hi⟩ := hx
  rw [split_map H na,tr_map] at lo
  rw [version_map,tr_map,split_map _ na] at hi
  unfold zone
  simp only [dom_map,Set.mem_ofPred_eq,Finset.mem_map',Finset.card_map]
  exact ⟨na,nb,lo,hi⟩

lemma map_samples {U : Type} (A B : Sample U) (e : (U × Bool) ↪ (X × Bool)) :
    (A ∪ B).map e = A.map e ∪ B.map e := by rw [Finset.map_union]

theorem ZoneBound.restrict (h : ZoneBound H d t m) (Y : Finset X) :
    ZoneBound (Restrict H Y) d t m := by
  intro A B ha hb ds hr Z sub
  rw [version_map,tr_map,map_samples]
  apply h
  · rwa [Finset.card_map]
  · rwa [Finset.card_map]
  · rw [dom_map,dom_map]
    apply Finset.disjoint_left.mpr
    intro x hx he
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.disjoint_left.mp ds hy (by simpa only [Finset.mem_map'] using he)
  · rw [← map_samples]
    exact realizable_map hr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  exact zone_map (sub hy)

theorem zone_bound (hd : VCAtMost H d) (ht : 0 < t)
    (hb : ZoneBound H d t (2^(r*L))) : Compressible H (4*t + 32*d*r + 6*L) := by
  by_cases hp : 0 < d
  · apply compressible_of_finite_restrictions
    intro Y
    exact zone_finite (vcAtMost_restrict hd Y) hp ht (hb.restrict Y)
  have hd0 : d = 0 := by omega
  subst d
  exact SideInformation.compressible_mono (compress_zero hd) (Nat.zero_le _)

theorem zone_linear (hd : VCAtMost H d)
    (hb : ZoneBound H d (5*d) (2^d)) : Compressible H (58*d) := by
  by_cases hp : 0 < d
  · have b : ZoneBound H d (5*d) (2^(1*d)) := by simpa using hb
    rw [show 58*d = 4*(5*d) + 32*d*1 + 6*d by ring]
    exact zone_bound hd (by omega) b
  have hd0 : d = 0 := by omega
  subst d
  exact compress_zero hd

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeSpokes
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

variable {Z : Set X}

def HasStar (H : Set (X → Bool)) (U : Finset X) :=
  ∃ g ∈ H, ∀ x ∈ U, ∃ f ∈ H, f x ≠ g x ∧ ∀ y ∈ U, y ≠ x → f y = g y

lemma spoke [Fintype X] {z : X} (mv : Move H F V z)
    (hm : ∀ T ∈ F, (version H V).toFinset.card ≤ (version H T).toFinset.card)
    {g : X → Bool} (fit : Fits g V) {x : X} {b : Bool} (hp : (x,b) ∈ V) (c : Bool) :
    ∃ f ∈ H, f z = c ∧ f x ≠ g x ∧ ∀ y ∈ dom V, y ≠ x → f y = g y := by
  let T := swapIn V (x,b) z c
  have le := hm T ((mv.2 c).2 _ hp)
  obtain ⟨u,hu,fu⟩ := (mv.2 (!c)).1
  have out : u ∉ (version H T).toFinset := by
    intro e
    have eq := (Set.mem_toFinset.mp e).2 z c (Finset.mem_insert_self _ _)
    have ne := fu z (!c) (Finset.mem_insert_self _ _)
    rw [eq] at ne
    cases c <;> contradiction
  have hsub : ¬ (version H T).toFinset ⊆ (version H V).toFinset := by
    intro hs
    have m : u ∈ version H V :=
      ⟨hu,fun _ _ e => fu _ _ (Finset.mem_insert_of_mem e)⟩
    exact out ((Finset.eq_of_subset_of_card_le hs le).symm ▸ Set.mem_toFinset.mpr m)
  obtain ⟨f,hf,nf⟩ := Finset.not_subset.mp hsub
  obtain ⟨hf,ff⟩ := Set.mem_toFinset.mp hf
  have rest (y : X) (c : Bool) (hy : (y,c) ∈ V) (ne : (y,c) ≠ (x,b)) : f y = c :=
    ff _ _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,hy⟩))
  refine ⟨f,hf,ff z c (Finset.mem_insert_self _ _),?_,?_⟩
  · intro e
    apply nf
    refine Set.mem_toFinset.mpr ⟨hf,fun y c hy => ?_⟩
    by_cases eq : (y,c) = (x,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact e.trans (fit _ _ hp)
    exact rest y c hy eq
  intro y hy ne
  obtain ⟨⟨y,c⟩,mem,rfl⟩ := Finset.mem_image.mp hy
  exact (rest _ _ mem (fun eq => ne (congrArg Prod.fst eq))).trans (fit _ _ mem).symm

lemma star_of_min [Fintype X] {z : X} (mv : Move H F V z)
    (hm : ∀ T ∈ F, (version H V).toFinset.card ≤ (version H T).toFinset.card) :
    HasStar (either H (dom V) z) (dom V) := by
  have ex (c) : ∃ g ∈ H, g z = c ∧ Fits g V := by
    obtain ⟨g,hg,fg⟩ := (mv.2 c).1
    exact ⟨g,hg,fg _ _ (Finset.mem_insert_self _ _),
      fun _ _ e => fg _ _ (Finset.mem_insert_of_mem e)⟩
  obtain ⟨g,hg,_,fit⟩ := ex false
  refine ⟨g,⟨hg,?_⟩,?_⟩
  · intro c
    obtain ⟨g',hg',hz,hf⟩ := ex c
    refine ⟨g',hg',hz,label_eq.mpr ?_⟩
    intro y hy
    obtain ⟨⟨y,b⟩,mem,rfl⟩ := Finset.mem_image.mp hy
    exact (hf _ _ mem).trans (fit _ _ mem).symm
  intro x hx
  obtain ⟨⟨x,b⟩,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨f,hf,_,ne,agree⟩ := spoke mv hm fit hp false
  refine ⟨f,⟨hf,?_⟩,ne,agree⟩
  intro c
  obtain ⟨u,hu,hz,nu,eq⟩ := spoke mv hm fit hp c
  refine ⟨u,hu,hz,label_eq.mpr ?_⟩
  intro y hy
  by_cases same : y = x
  · subst y
    have un : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide
    exact un _ _ _ nu ne
  exact (eq y hy same).trans (agree y hy same).symm

lemma local_star [Fintype X] (h : Core H k F) (hz : MovesIn H F Z) :
    ∃ U : Finset X, (↑U : Set X) ⊆ Z ∧ U.card = k ∧
      ∃ z ∈ Z, z ∉ U ∧ HasStar (either H U z) U := by
  obtain ⟨G,hg,moves,good⟩ := clean h hz
  obtain ⟨V,hv,hm⟩ := Finset.exists_min_image G
    (fun T => (version H T).toFinset.card) hg.nonempty
  obtain ⟨z,hz,mv⟩ := moves V hv
  refine ⟨dom V,?_,(dom_card (hg.legal _ hv).1).trans (hg.legal _ hv).2,
    z,hz,fresh_out mv.1 Finset.Subset.rfl,star_of_min mv hm⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  exact good _ hv _ hp

open Compactness

lemma star_map {Y : Finset X} {U : Finset ↥Y} (h : HasStar (Restrict H Y) U) :
    HasStar H (U.map (up Y)) := by
  obtain ⟨_,⟨g,hg,rfl⟩,hs⟩ := h
  refine ⟨g,hg,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨_,⟨f,hf,rfl⟩,ne,eq⟩ := hs y hy
  refine ⟨f,hf,ne,?_⟩
  intro z hz zn
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
  exact eq w hw (fun e => zn (congrArg (up Y) e))

lemma star_lift {Y : Finset X} {U : Finset ↥Y} {z : ↥Y}
    (h : HasStar (either (Restrict H Y) U z) U) :
    HasStar (either H (U.map (up Y)) (up Y z)) (U.map (up Y)) := by
  have sub : either (Restrict H Y) U z ⊆
      Restrict (either H (U.map (up Y)) (up Y z)) Y := by
    rintro _ ⟨⟨g,hg,rfl⟩,split⟩
    refine ⟨g,⟨hg,fun b => ?_⟩,rfl⟩
    obtain ⟨_,⟨f,hf,rfl⟩,hb,eq⟩ := split b
    refine ⟨f,hf,hb,label_eq.mpr ?_⟩
    intro y hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hy
    exact label_eq.mp eq w hw
  apply star_map
  obtain ⟨g,hg,ex⟩ := h
  refine ⟨g,sub hg,fun x hx => ?_⟩
  obtain ⟨f,hf,ne,eq⟩ := ex _ hx
  exact ⟨f,sub hf,ne,eq⟩

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeAlternative
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

open Compactness
variable {s m r L : ℕ}

def JointBound (H : Set (X → Bool)) (d t s m : ℕ) :=
  ∀ A B : Sample X, A.card = t → B.card < 3*t → Disjoint (dom A) (dom B) →
    Realizable H (A ∪ B) →
    ∀ U : Finset X, (↑U : Set X) ⊆ zone H d (dom A) B → s < U.card →
    ∀ z ∈ zone H d (dom A) B, z ∉ U →
      HasStar (either (version H (A ∪ B)) U z) U →
    ∀ Z : Finset X, (↑Z : Set X) ⊆ zone H d (dom A) B →
      tr (version H (A ∪ B)) Z ≤ m

theorem joint_finite [Fintype X] (hd : VCAtMost H d) (hp : 0 < d) (ht : 0 < t)
    (hs : 32*d*r + 6*L ≤ s) (hb : JointBound H d t s (2^(r*L))) :
    Compressible H (4*t+s) := by
  apply compress
  intro F h
  obtain ⟨A,B,ac,bc,ds,hr,G,hg,hz⟩ := localize h hd ht (by omega)
  have le := Finset.card_union_le A B
  obtain ⟨U,hu,uc,z,mem,out,star⟩ := local_star hg hz
  have lt := local_size (r := r) (L := L) hg hz (version_vc hd _) hp (by omega)
  exact lt.not_ge (hb _ _ ac bc ds hr U hu (by omega) z mem out star _ (by simp))

theorem JointBound.restrict (h : JointBound H d t s m) (Y : Finset X) :
    JointBound (Restrict H Y) d t s m := by
  intro A B ha hb ds hr U hu hc z mem out star Z sub
  rw [version_map,tr_map,map_samples]
  rw [version_map,map_samples] at star
  refine h _ _ (by rwa [Finset.card_map]) (by rwa [Finset.card_map]) ?_ ?_
    _ ?_ (by rwa [Finset.card_map]) _ (zone_map mem)
    (by simpa only [Finset.mem_map'] using out) (star_lift star) _ ?_
  · rw [dom_map,dom_map]
    apply Finset.disjoint_left.mpr
    intro x hx he
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.disjoint_left.mp ds hy (by simpa only [Finset.mem_map'] using he)
  · rw [← map_samples]
    exact realizable_map hr
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact zone_map (hu hy)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  exact zone_map (sub hy)

theorem joint_bound (hd : VCAtMost H d) (ht : 0 < t) (hs : 32*d*r + 6*L ≤ s)
    (hb : JointBound H d t s (2^(r*L))) : Compressible H (4*t+s) := by
  by_cases hp : 0 < d
  · apply compressible_of_finite_restrictions
    intro Y
    exact joint_finite (vcAtMost_restrict hd Y) hp ht hs (hb.restrict Y)
  have hd0 : d = 0 := by omega
  subst d
  exact SideInformation.compressible_mono (compress_zero hd) (Nat.zero_le _)

theorem joint_linear (hd : VCAtMost H d)
    (hb : JointBound H d (5*d) (38*d) (2^d)) : Compressible H (58*d) := by
  by_cases hp : 0 < d
  · have b : JointBound H d (5*d) (38*d) (2^(1*d)) := by simpa using hb
    rw [show 58*d = 4*(5*d) + 38*d by ring]
    exact joint_bound hd (by omega) (by omega) b
  have hd0 : d = 0 := by omega
  subst d
  exact compress_zero hd

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangePairStar
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

open Compactness

def Fork (H : Set (X → Bool)) (n : ℕ) (P : Set (X → Bool) → Prop) :=
  ∃ U : Finset X, U.card = n ∧ ∃ z ∉ U, HasStar (either H U z) U ∧
    ∀ b : Bool, P (version H {(z,b)})

def ForkTree : ℕ → Set (X → Bool) → Prop
  | 0, H => Fork H 0 (fun _ => True)
  | n+1, H => Fork H (n+1) (ForkTree n)

lemma version_core [Fintype X] (h : Core H k F) (hv : V ∈ F) (hb : B ⊆ V) :
    Core (version H B) (k-B.card) (residual F B) := by
  let G := H.toFinset
  have eq : (↑G : Set (X → Bool)) = H := Set.coe_toFinset _
  have he : version H B = (↑(stay G B) : Set (X → Bool)) := by
    ext g
    simp [version,stay,G]
  rw [he]
  rw [← eq] at h
  exact reply_core h hv hb (full_replies h)

theorem Core.forks [Fintype X] (h : Core H k F) : ForkTree k H := by
  induction k generalizing H F with
  | zero =>
    obtain ⟨V,hv,hm⟩ := Finset.exists_min_image F
      (fun T => (version H T).toFinset.card) h.nonempty
    obtain ⟨z,mv⟩ := h.move _ hv
    have ec := (dom_card (h.legal _ hv).1).trans (h.legal _ hv).2
    exact ⟨dom V,ec,z,fresh_out mv.1 Finset.Subset.rfl,star_of_min mv hm,fun _ => trivial⟩
  | succ k ih =>
    obtain ⟨V,hv,hm⟩ := Finset.exists_min_image F
      (fun T => (version H T).toFinset.card) h.nonempty
    obtain ⟨z,mv⟩ := h.move _ hv
    have ec := (dom_card (h.legal _ hv).1).trans (h.legal _ hv).2
    refine ⟨dom V,ec,z,fresh_out mv.1 Finset.Subset.rfl,star_of_min mv hm,fun b => ?_⟩
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < V.card by rw [(h.legal _ hv).2]; omega)
    have hb : {(z,b)} ⊆ swapIn V p z b :=
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    have child := version_core h ((mv.2 b).2 p hp) hb
    rw [Finset.card_singleton,Nat.add_sub_cancel] at child
    exact ih child

lemma Fork.lift {Y : Finset X} {P : Set (↥Y → Bool) → Prop}
    {Q : Set (X → Bool) → Prop} (hf : Fork (Restrict H Y) k P)
    (ih : ∀ J, P (Restrict J Y) → Q J) : Fork H k Q := by
  obtain ⟨U,hc,z,hz,star,child⟩ := hf
  refine ⟨U.map (up Y),by rwa [Finset.card_map],up Y z,
    by simpa only [Finset.mem_map'] using hz,star_lift star,fun b => ih _ ?_⟩
  have hh := child b
  rw [version_map,Finset.map_singleton] at hh
  exact hh

lemma ForkTree.lift {Y : Finset X} (hf : ForkTree k (Restrict H Y)) : ForkTree k H := by
  induction k generalizing H with
  | zero => exact Fork.lift hf (fun _ _ => trivial)
  | succ k ih => exact Fork.lift hf (fun _ h => ih h)

theorem forks_of_failure (h : ¬ Compressible H k) : ForkTree k H := by
  obtain ⟨Y,F,hf,_⟩ := witness h
  exact hf.forks.lift

theorem fork_bound (h : ¬ ForkTree k H) : Compressible H k :=
  Classical.byContradiction (fun hn => h (forks_of_failure hn))

lemma star_pair {U : Finset X} {z y : X} (hs : HasStar (either H U z) U)
    (hy : y ∈ U) : Shatters H (insert z {y}) := by
  apply lift_split (Finset.singleton_subset_iff.mpr hy)
  obtain ⟨g,hg,ex⟩ := hs
  obtain ⟨f,hf,ne,_⟩ := ex _ hy
  intro b
  by_cases h : g y = b y
  · exact ⟨g,hg,by simpa using h⟩
  have eq : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
  exact ⟨f,hf,by simpa using eq _ _ _ ne h⟩

theorem one_point (hd : VCAtMost H 1) : Compressible H 1 := by
  apply fork_bound
  rintro ⟨U,hc,z,hz,hs,_⟩
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  have ne : z ∉ ({y} : Finset X) := fun e => hz (Finset.singleton_subset_iff.mpr hy e)
  have bad := hd _ (star_pair hs hy)
  rw [Finset.card_insert_of_notMem ne,Finset.card_singleton] at bad
  omega

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeBalance
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

open Compactness

section Finite
variable [Fintype X]

noncomputable def mass (H : Set (X → Bool)) (w : (X → Bool) → ℕ) (T : Sample X) :=
  ∑ g ∈ (version H T).toFinset, w g

lemma mass_insert (H : Set (X → Bool)) (w : (X → Bool) → ℕ) (V : Sample X) (z : X) :
    mass H w (insert (z,false) V) + mass H w (insert (z,true) V) = mass H w V := by
  let S (b) := (version H (insert (z,b) V)).toFinset
  have un : S false ∪ S true = (version H V).toFinset := by
    ext g
    simp only [S,Finset.mem_union,Set.mem_toFinset,version_insert,Set.mem_ofPred_eq]
    cases g z <;> simp
  have ds : Disjoint (S false) (S true) := by
    apply Finset.disjoint_left.mpr
    intro g hg he
    simp only [S,Set.mem_toFinset,version_insert,Set.mem_ofPred_eq] at hg he
    exact Bool.false_ne_true (hg.2.symm.trans he.2)
  rw [mass,mass,mass,← un,Finset.sum_union ds]

def TestNode (H : Set (X → Bool)) (n : ℕ) (P : Set (X → Bool) → Prop) :=
  ∀ w : (X → Bool) → ℕ, ∃ V : Sample X, Legal H n V ∧
    (∀ p ∈ V, 2*mass H w V ≤ mass H w (V.erase p)) ∧
    (∀ p ∈ V, P (version H {p})) ∧
    ∃ z, Fresh V z ∧ ∀ b : Bool, Realizable H (insert (z,b) V) ∧
      (∀ p ∈ V, mass H w V ≤ mass H w (swapIn V p z b)) ∧ P (version H {(z,b)})

def Tests : ℕ → Set (X → Bool) → Prop
  | 0, H => TestNode H 0 (fun _ => True)
  | n+1, H => TestNode H (n+1) (Tests n)

theorem Core.test_node {P : Set (X → Bool) → Prop} (h : Core H k F)
    (next : ∀ T ∈ F, ∀ p ∈ T, P (version H {p})) (zero : k = 0 → ∀ J, P J) :
    TestNode H k P := by
  intro w
  obtain ⟨T,ht,hm⟩ := Finset.exists_min_image F (mass H w) h.nonempty
  obtain ⟨z,hz,mv⟩ := h.move _ ht
  refine ⟨T,h.legal _ ht,?_,next _ ht,z,hz,fun b =>
    ⟨(mv b).1,fun p hp => hm _ ((mv b).2 p hp),?_⟩⟩
  · intro p hp
    rw [two_mul,← mass_insert H w (T.erase p) z]
    exact Nat.add_le_add (hm _ ((mv false).2 p hp)) (hm _ ((mv true).2 p hp))
  by_cases pos : k = 0
  · exact zero pos _
  have eq := (h.legal _ ht).2
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  exact next _ ((mv b).2 _ hp) _ (Finset.mem_insert_self _ _)

theorem Core.tests (h : Core H k F) : Tests k H := by
  induction k generalizing H F with
  | zero => exact h.test_node (P := fun _ => True) (by simp) (by simp)
  | succ k ih =>
    refine h.test_node (P := Tests k) ?_ (by simp)
    intro T ht p hp
    have ch := version_core h ht (Finset.singleton_subset_iff.mpr hp)
    rw [Finset.card_singleton,Nat.add_sub_cancel] at ch
    exact ih ch

theorem weight_bound (w : (X → Bool) → ℕ)
    (hw : ∀ V, Legal H k V → ∃ p ∈ V, mass H w (V.erase p) < 2*mass H w V) :
    Compressible H k := by
  apply compress
  intro F h
  obtain ⟨V,hv,le,_⟩ := h.test_node (P := fun _ => True) (by simp) (by simp) w
  obtain ⟨p,hp,lt⟩ := hw _ hv
  exact lt.not_ge (le _ hp)

end Finite

theorem tests_of_failure (h : ¬ Compressible H k) :
    ∃ Y : Finset X, Tests k (Restrict H Y) := by
  obtain ⟨Y,F,hf,_⟩ := witness h
  exact ⟨Y,hf.tests⟩

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeSlots
namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

abbrev Group (I : Type) := Option (I × Bool)
abbrev Port := Bool × Option Bool
abbrev Key (I : Type) := I × Port
abbrev Row (I : Type) := Group I × Bool

def place (i : I) : Option Bool → Group I
  | none => none
  | some b => some (i,b)

def address (i₀ : I) : Group I → I × Option Bool
  | none => (i₀,none)
  | some (j,b) => (j,some b)

variable [DecidableEq I]

def tag (v : Group I) (i : I) : Option Bool :=
  match v with
  | none => none
  | some (j,b) => if i = j then some b else none

def mark (u : Group I) (i : I) (a : Option Bool) : Bool :=
  match a with
  | none => (tag u i).isNone
  | some b => match u with
    | none => false
    | some (j,c) => if i = j then decide (c = b) else true

def ask (u : Group I) (c : Bool) (i : I) (a : Option Bool) : Bool :=
  if u = place i a then c else
    match u with
    | none => a.getD false
    | some (_,b) => b

def bit (r : Row I) (p : Key I) : Bool :=
  if p.2.1 then ask r.1 r.2 p.1 p.2.2 else mark r.1 p.1 p.2.2

def key (v : Group I) (i : I) : Key I := (i,false,tag v i)

def pivot (i₀ : I) (v : Group I) : Key I :=
  ((address i₀ v).1,true,(address i₀ v).2)

def release (v : Group I) (i : I) (b : Bool) : Group I :=
  if tag v i = some b then none else some (i,b)

lemma key_inj (v : Group I) : Function.Injective (key v) :=
  fun _ _ he => congrArg Prod.fst he

lemma hit (v : Group I) (c : Bool) (i : I) : bit (v,c) (key v i) = true := by
  rcases v with _|⟨j,b⟩
  · rfl
  by_cases h : i = j <;> simp [bit,key,mark,tag,h]

lemma identify {u v : Group I} {c : Bool} (h : ∀ i, bit (u,c) (key v i) = true) : u = v := by
  rcases u with _|⟨i,a⟩ <;> rcases v with _|⟨j,b⟩
  · rfl
  · simpa [bit,key,mark,tag] using h j
  · simpa [bit,key,mark,tag] using h i
  by_cases he : i = j
  · subst j; simpa [bit,key,mark,tag] using h i
  simpa [bit,key,mark,tag,he] using h i

lemma split_here (v : Group I) (c : Bool) (i₀ : I) :
    bit (v,c) (pivot i₀ v) = c := by
  rcases v with _|⟨j,b⟩ <;> simp [bit,pivot,address,ask,place]

lemma split_there (v : Group I) (i₀ i : I) (b c : Bool) :
    bit (release v i b,c) (pivot i₀ v) = b := by
  rcases v with _|⟨j,a⟩
  · simp [release,tag,bit,pivot,ask,place,address]
  by_cases he : i = j
  · subst j
    cases b <;> cases a <;> simp [release,tag,bit,pivot,ask,place,address]
  simp [release,tag,bit,pivot,ask,place,address,he]

lemma other_hit (v : Group I) {i j : I} (ne : j ≠ i) (b c : Bool) :
    bit (release v i b,c) (key v j) = true := by
  rcases v with _|⟨k,a⟩
  · simp [release,tag,bit,key,mark,ne]
  by_cases he : i = k
  · subst k
    by_cases hb : a = b <;> simp [release,tag,bit,key,mark,ne,hb]
  by_cases hj : j = k <;> simp [release,tag,bit,key,mark,he,Ne.symm he,hj,ne]

end SampleCompression.SeedResearch.Exchange.Block

-- SampleCompressionExchangeTriples
namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

def Avoid (H : Set (X → Bool)) (x y z : X) :=
  ∃ a b c : Bool, ∀ g ∈ H, (g x,g y,g z) ≠ (a,b,c)

def Thin (H : Set (X → Bool)) := ∀ x y z, Avoid H x y z

set_option maxHeartbeats 2000000 in
theorem four :
    ∀ (j : Fin 2) (k : Fin 3) (p q s : Port),
    ∃ a b c : Bool, (false,false,false) ≠ (a,b,c) ∧
      ∀ r : Row (Fin 4), (bit r (0,p),bit r (j.castLE (by decide),q),
        bit r (k.castLE (by decide),s)) ≠ (a,b,c) := by
  decide +kernel

variable [DecidableEq I]

def shrinkRow (f : I → Fin 4) (r : Row I) : Row (Fin 4) :=
  (r.1.map fun p => (f p.1,p.2), r.2)

lemma shrink_bit (f : I → Fin 4) {i : I} (hi : ∀ a, f a = f i ↔ a = i)
    (r : Row I) (p : Port) : bit (shrinkRow f r) (f i,p) = bit r (i,p) := by
  have hi' (a) : f i = f a ↔ i = a := by rw [eq_comm,hi,eq_comm]
  rcases r with ⟨_|⟨j,b⟩,c⟩ <;> rcases p with ⟨h,_|d⟩ <;>
    simp [shrinkRow,bit,mark,tag,ask,place,hi,hi']

def zeroRow (X : Type) : X → Bool := fun _ => false

def top (I : Type) [DecidableEq I] : Set (Key I → Bool) :=
  insert (zeroRow _) (Set.range bit)

lemma top_thin : Thin (top I) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ ⟨k,s⟩
  let f (a : I) : Fin 4 := if a = i then 0 else if a = j then 1 else if a = k then 2 else 3
  have hi (a) : f a = f i ↔ a = i := by
    by_cases e : a = i
    · simp [e]
    simp [f,e]; split_ifs <;> decide
  have hj (a) : f a = f j ↔ a = j := by
    by_cases eq : j = i
    · subst j; exact hi _
    by_cases e : a = j
    · simp [e]
    simp [f,eq,e]; split_ifs <;> decide
  have hk (a) : f a = f k ↔ a = k := by
    by_cases eq : k = i
    · subst k; exact hi _
    by_cases eq' : k = j
    · subst k; exact hj _
    by_cases e : a = k
    · simp [e]
    simp [f,eq,eq',e]; split_ifs <;> decide
  let j' : Fin 2 := ⟨(f j).val,by simp [f]; split_ifs <;> decide⟩
  let k' : Fin 3 := ⟨(f k).val,by simp [f]; split_ifs <;> decide⟩
  obtain ⟨a,b,c,n,h⟩ := four j' k' p q s
  refine ⟨a,b,c,?_⟩
  rintro _ (rfl|⟨r,rfl⟩)
  · exact n
  have e : (bit (shrinkRow f r) (0,p),bit (shrinkRow f r) (f j,q),
      bit (shrinkRow f r) (f k,s)) ≠ (a,b,c) := h (shrinkRow f r)
  rw [← show f i = 0 by simp [f],shrink_bit _ hi,shrink_bit _ hj,shrink_bit _ hk] at e
  exact e

end SampleCompression.SeedResearch.Exchange.Block

-- SampleCompressionExchangePlant
namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

lemma Thin.vc {H : Set (X → Bool)} (h : Thin H) : VCAtMost H 2 := by
  intro S hs
  by_contra! more
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp more
  obtain ⟨a,b,c,miss⟩ := h x y z
  obtain ⟨f,hf,eq⟩ := hs (fun u => if u = x then a else if u = y then b else c)
  apply miss _ hf
  simp [eq _ hx,eq _ hy,eq _ hz,Ne.symm xy,Ne.symm xz,Ne.symm yz]

lemma Avoid.rotate {H : Set (X → Bool)} {x y z : X} (h : Avoid H x y z) :
    Avoid H y z x := by
  obtain ⟨a,b,c,miss⟩ := h
  refine ⟨b,c,a,fun g hg he => miss _ hg ?_⟩
  simp only [Prod.mk.injEq] at he ⊢
  exact ⟨he.2.2,he.1,he.2.1⟩

lemma forced {H : Set (X → Bool)} {x y : X} (z : X) (c : Bool)
    (h : ∀ g ∈ H, g x = true → g y = c) : Avoid H x y z := by
  refine ⟨true,!c,false,fun g hg he => ?_⟩
  simp only [Prod.mk.injEq] at he
  have eq := (h g hg he.1).symm.trans he.2.1
  cases c <;> contradiction

abbrev Domain (I Y : Type) := Key I ⊕ (Row I × Y)

variable [DecidableEq I] {J : Set (Y → Bool)}

def path (r : Row I) (g : Y → Bool) : Domain I Y → Bool
  | .inl p => bit r p
  | .inr (s,y) => if s = r then g y else false

def plant (I : Type) [DecidableEq I] (J : Set (Y → Bool)) : Set (Domain I Y → Bool) :=
  {f | f = zeroRow _ ∨ ∃ r, ∃ g ∈ J, f = path r g}

lemma active {f : Domain I Y → Bool} (hf : f ∈ plant I J)
    {r : Row I} {y : Y} (hy : f (.inr (r,y)) = true) :
    ∃ g ∈ J, f = path r g := by
  rcases hf with rfl|⟨s,g,hg,rfl⟩
  · contradiction
  by_cases eq : r = s
  · exact ⟨g,hg,by rw [eq]⟩
  simp [path,eq] at hy

lemma mixed (r : Row I) (y : Y) (p : Key I) (z : Domain I Y) :
    Avoid (plant I J) (.inr (r,y)) (.inl p) z := by
  apply forced _ (bit r p)
  intro f hf hy
  obtain ⟨g,_,rfl⟩ := active hf hy
  rfl

lemma siblings (r s : Row I) (ne : r ≠ s) (y v : Y) (z : Domain I Y) :
    Avoid (plant I J) (.inr (r,y)) (.inr (s,v)) z := by
  apply forced _ false
  intro f hf hy
  obtain ⟨g,_,rfl⟩ := active hf hy
  simp [path,Ne.symm ne]

lemma above (p q s : Key I) : Avoid (plant I J) (.inl p) (.inl q) (.inl s) := by
  obtain ⟨a,b,c,miss⟩ := top_thin p q s
  refine ⟨a,b,c,?_⟩
  rintro _ (rfl|⟨r,g,_,rfl⟩)
  · exact miss (zeroRow _) (Set.mem_insert _ _)
  exact miss (bit r) (Set.mem_insert_of_mem _ (Set.mem_range_self _))

lemma below_branch (hj : Thin J) (hz : zeroRow _ ∈ J) (r s t : Row I) (u v w : Y) :
    Avoid (plant I J) (.inr (r,u)) (.inr (s,v)) (.inr (t,w)) := by
  by_cases rs : r = s
  swap
  · exact siblings r s rs u v _
  subst s
  by_cases rt : r = t
  swap
  · exact (siblings r t rt v w _).rotate.rotate
  subst t
  obtain ⟨a,b,c,miss⟩ := hj u v w
  refine ⟨a,b,c,?_⟩
  rintro _ (rfl|⟨s,g,hg,rfl⟩)
  · exact miss _ hz
  by_cases eq : r = s
  · simpa [path,eq] using miss _ hg
  simpa [path,eq,zeroRow] using miss _ hz

lemma plant_thin (hj : Thin J) (hz : zeroRow _ ∈ J) : Thin (plant I J) := by
  rintro (p|⟨r,u⟩) (q|⟨s,v⟩) (w|⟨t,y⟩)
  · exact above p q w
  · exact (mixed t y p _).rotate
  · exact (mixed s v w _).rotate.rotate
  · exact (mixed t y p _).rotate
  · exact mixed r u q _
  · exact mixed r u q _
  · exact (mixed s v w _).rotate.rotate
  exact below_branch hj hz _ _ _ _ _ _

end SampleCompression.SeedResearch.Exchange.Block

-- SampleCompressionExchangeEmbedding
namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

structure Shows (H : Set (X → Bool)) (J : Set (Y → Bool)) (e : Y ↪ X) : Prop where
  down : ∀ f ∈ H, f ∘ e ∈ J
  up : ∀ g ∈ J, ∃ f ∈ H, f ∘ e = g

variable [DecidableEq I] {J : Set (Y → Bool)} {H : Set (X → Bool)}
variable {e : Domain I Y ↪ X}

def point (e : Domain I Y ↪ X) (p : Key I) := e (.inl p)

def enter (e : Domain I Y ↪ X) (r : Row I) : Y ↪ X :=
  ⟨fun y => e (.inr (r,y)),fun _ _ he =>
    (Prod.mk.inj (Sum.inr.inj (e.injective he))).2⟩

lemma Shows.child (h : Shows H (plant I J) e) (hz : zeroRow _ ∈ J)
    (r : Row I) (p : Key I) (b : Bool) (he : bit r p = b) :
    Shows (version H {(point e p,b)}) J (enter e r) := by
  constructor
  · intro f hf
    obtain h0|⟨s,g,hg,eq⟩ := h.down _ hf.1
    · have eq : f ∘ enter e r = zeroRow _ :=
        funext fun y => congrFun h0 (.inr (r,y))
      rwa [eq]
    have val (y : Y) :
        (f ∘ enter e r) y = (if r = s then g y else false) :=
      congrFun eq (.inr (r,y))
    by_cases rs : r = s
    · have he' : f ∘ enter e r = g := funext fun y => by simpa only [ite_eq_left rs] using val y
      rwa [he']
    have he' : f ∘ enter e r = zeroRow _ :=
      funext fun y => by simpa only [ite_eq_right rs,zeroRow] using val y
    rwa [he']
  intro g hg
  obtain ⟨f,hf,eq⟩ := h.up _ (show path r g ∈ plant I J from Or.inr ⟨r,g,hg,rfl⟩)
  refine ⟨f,⟨hf,?_⟩,?_⟩
  · intro x c hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hx)
    exact (congrFun eq (.inl p)).trans he
  exact funext fun y => (congrFun eq (.inr (r,y))).trans (by simp [path])

def obs (e : Domain I Y ↪ X) (v : Group I) (i : I) : X × Bool :=
  (point e (key v i),true)

noncomputable def center [Fintype I] (e : Domain I Y ↪ X) (v : Group I) :=
  Finset.univ.image (obs e v)

variable [Fintype I]

omit [Fintype I] in
lemma obs_inj (e : Domain I Y ↪ X) (v : Group I) : Function.Injective (obs e v) :=
  fun _ _ he => key_inj v (Sum.inl.inj (e.injective (congrArg Prod.fst he)))

lemma width (e : Domain I Y ↪ X) (v : Group I) :
    (center e v).card = Fintype.card I := by
  rw [center,Finset.card_image_of_injective _ (obs_inj e v),Finset.card_univ]

lemma free (e : Domain I Y ↪ X) (v : Group I) (i₀ : I) :
    Fresh (center e v) (point e (pivot i₀ v)) := by
  intro b hb
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp hb
  have eq : key v i = pivot i₀ v := Sum.inl.inj (e.injective (congrArg Prod.fst he))
  exact Bool.false_ne_true (congrArg (fun p => p.2.1) eq)

lemma fit_center {f : X → Bool} {v : Group I} :
    Fits f (center e v) ↔ ∀ i, f (point e (key v i)) = true := by
  constructor
  · exact fun h i => h _ _ (Finset.mem_image_of_mem (obs e v) (Finset.mem_univ i))
  intro h x b hx
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq.symm
  exact h i

lemma Shows.where_center (h : Shows H (plant I J) e) (i₀ : I)
    {v : Group I} {f : X → Bool} (hf : f ∈ version H (center e v)) :
    ∃ c, ∀ p, f (point e p) = bit (v,c) p := by
  have fit := fit_center.mp hf.2
  obtain h0|⟨⟨u,b⟩,g,_,eq⟩ := h.down _ hf.1
  · have hh : f (point e (key v i₀)) = false := congrFun h0 (.inl _)
    exact (Bool.false_ne_true (hh.symm.trans (fit _))).elim
  have he : u = v := identify (c := b) (fun i =>
    (congrFun eq (.inl (key v i))).symm.trans (fit _))
  subst u
  exact ⟨b,fun p => congrFun eq (.inl p)⟩

end SampleCompression.SeedResearch.Exchange.Block

-- SampleCompressionExchangeSurvival
namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

variable [DecidableEq I] [Fintype I] {J : Set (Y → Bool)} {H : Set (X → Bool)}
variable {e : Domain I Y ↪ X}

lemma Shows.extend (h : Shows H (plant I J) e) (hz : zeroRow _ ∈ J)
    (v : Group I) (i₀ : I) (b : Bool) :
    Realizable H (insert (point e (pivot i₀ v),b) (center e v)) := by
  obtain ⟨f,hf,eq⟩ := h.up _ (show path (v,b) (zeroRow Y) ∈ plant I J from
    Or.inr ⟨_,_,hz,rfl⟩)
  have fit : Fits f (center e v) := fit_center.mpr fun i =>
    (congrFun eq (.inl (key v i))).trans (hit v b i)
  refine ⟨f,hf,fun y c hy => ?_⟩
  rcases Finset.mem_insert.mp hy with a|a
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
    exact (congrFun eq (.inl (pivot i₀ v))).trans (split_here v c i₀)
  exact fit _ _ a

lemma Shows.include_group (h : Shows H (plant I J) e) (v : Group I) (i₀ i : I) (b : Bool) :
    version H (center e (release v i b)) ⊆
      version H (swapIn (center e v) (obs e v i) (point e (pivot i₀ v)) b) := by
  intro f hf
  obtain ⟨c,eq⟩ := h.where_center i₀ hf
  refine ⟨hf.1,fun y d hy => ?_⟩
  rcases Finset.mem_insert.mp hy with a|a
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
    exact (eq _).trans (split_there v i₀ i d c)
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp a
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp mem
  have ji : j ≠ i := fun e' => ne (he.symm.trans (congrArg (obs e v) e'))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he.symm
  exact (eq _).trans (other_hit v ji b c)

lemma Shows.minimum [Fintype X] (h : Shows H (plant I J) e)
    (w : (X → Bool) → ℕ) (i₀ : I) :
    ∃ v : Group I, ∀ p ∈ center e v, ∀ b,
      mass H w (center e v) ≤ mass H w (swapIn (center e v) p (point e (pivot i₀ v)) b) := by
  obtain ⟨v,_,hm⟩ := Finset.exists_min_image Finset.univ
    (fun u => mass H w (center e u)) ⟨none,Finset.mem_univ _⟩
  refine ⟨v,fun p hp b => ?_⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  apply le_trans (hm (release v i b) (Finset.mem_univ _))
  unfold mass
  apply Finset.sum_le_sum_of_subset
  exact fun _ hg => Set.mem_toFinset.mpr
    (h.include_group v i₀ i b (Set.mem_toFinset.mp hg))

def Passes (J : Set (Y → Bool)) (n : ℕ) :=
  ∀ {X : Type} [Fintype X] {H : Set (X → Bool)} {e : Y ↪ X}, Shows H J e → Tests n H

theorem plant_passes {n : ℕ} (hz : zeroRow _ ∈ J) (prev : Passes J n) :
    Passes (plant (Fin (n+1)) J) (n+1) := by
  intro X _ H e h w
  let i₀ : Fin (n+1) := 0
  obtain ⟨v,le⟩ := h.minimum w i₀
  have rv := h.extend hz v i₀
  have leg : Legal H (n+1) (center e v) :=
    ⟨below (rv false) (Finset.subset_insert _ _), (width e v).trans (Fintype.card_fin _)⟩
  refine ⟨center e v,leg,?_,?_,point e (pivot i₀ v),free e v i₀,fun b =>
    ⟨rv b,fun p hp => le p hp b,prev (h.child hz (v,b) _ _ (split_here _ _ _))⟩⟩
  · intro p hp
    rw [two_mul,← mass_insert H w ((center e v).erase p) (point e (pivot i₀ v))]
    exact Nat.add_le_add (le p hp false) (le p hp true)
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact prev (h.child hz (v,false) _ _ (hit v false i))

end SampleCompression.SeedResearch.Exchange.Block

-- SampleCompressionExchangeDepth
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {k : ℕ}

lemma TestNode.fork {P Q : Set (X → Bool) → Prop}
    (h : TestNode H k P) (ih : ∀ J, P J → Q J) : Fork H k Q := by
  obtain ⟨T,ht,_,_,x,hx,mv⟩ := h (fun _ => 1)
  let F := ({V | mass H (fun _ => 1) T ≤ mass H (fun _ => 1) V} : Set (Sample X)).toFinset
  have mm : Move H F T x := by
    refine ⟨hx,fun b => ⟨(mv b).1,fun p hp => ?_⟩⟩
    exact Set.mem_toFinset.mpr ((mv b).2.1 p hp)
  have hm : ∀ V ∈ F, (version H T).toFinset.card ≤ (version H V).toFinset.card := by
    intro V hv
    simpa [F,mass] using hv
  exact ⟨dom T,(dom_card ht.1).trans ht.2,x,fresh_out hx Finset.Subset.rfl,
    star_of_min mm hm,fun b => ih _ (mv b).2.2⟩

theorem Tests.forks (h : Tests k H) : ForkTree k H := by
  induction k generalizing H with
  | zero => exact TestNode.fork h (fun _ _ => trivial)
  | succ k ih => exact TestNode.fork h (fun _ h => ih h)

end SampleCompression.SeedResearch.Exchange

namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

lemma unit_passes : Passes (Set.univ : Set (Unit → Bool)) 0 := by
  intro X _ H e h w
  obtain ⟨f,hf,_⟩ := h.up (fun _ => false) (Set.mem_univ _)
  refine ⟨∅,⟨⟨f,hf,by simp [Fits]⟩,rfl⟩,by simp,by simp,e (),by simp [Fresh],fun b => ?_⟩
  obtain ⟨g,hg,eq⟩ := h.up (fun _ => b) (Set.mem_univ _)
  refine ⟨⟨g,hg,?_⟩,by simp,trivial⟩
  intro x c hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hx)
  exact congrFun eq ()

lemma unit_thin : Thin (Set.univ : Set (Unit → Bool)) := by
  intro x y z
  refine ⟨false,true,false,fun f _ h => ?_⟩
  cases x; cases y
  exact Bool.false_ne_true ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj (Prod.mk.inj h).2).1)

lemma Passes.self {J : Set (Y → Bool)} [Fintype Y] {n : ℕ} (h : Passes J n) :
    Tests n J :=
  h (e := Function.Embedding.refl Y) ⟨fun _ hh => hh,fun f hf => ⟨f,hf,rfl⟩⟩

end SampleCompression.SeedResearch.Exchange.Block

-- SampleCompressionExchangeActive
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X Y : Type} {H : Set (X → Bool)} {k n : ℕ}
variable {F : Finset (Sample X)} {T A : Sample X} {Z : Set X}

def side (H : Set (X → Bool)) (x : X) (b : Bool) := {f | f ∈ H ∧ f x = b}

def Branch (Z : Set X) : ℕ → Set (X → Bool) → Prop
  | 0, J => J.Nonempty
  | n+1, J => ∃ x ∈ Z, ∀ b : Bool, Branch Z n (side J x b)

def Peels (H : Set (X → Bool)) (k : ℕ) :=
  ∀ Z : Set X, Z.Finite → Z.Nonempty → ∃ x ∈ Z, ∃ b : Bool, ¬ Branch Z k (side H x b)

def audience (F : Finset (Sample X)) : Set X :=
  {x | ∀ b : Bool, ∃ V ∈ F, (x,b) ∈ V}

lemma audience_mem (h : Core H k F) (hk : 0 < k) (ht : T ∈ F)
    {x : X} (mv : Move H F T x) : x ∈ audience F := by
  intro b
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < T.card by rwa [(h.legal _ ht).2])
  exact ⟨_,(mv.2 b).2 _ hp,Finset.mem_insert_self _ _⟩

lemma Branch.nonempty (hb : Branch Z n H) : H.Nonempty := by
  induction n generalizing H with
  | zero => exact hb
  | succ n ih =>
    obtain ⟨x,_,h⟩ := hb
    obtain ⟨g,hg,_⟩ := ih (h false)
    exact ⟨g,hg⟩

lemma Core.branch (h : Core H k F) (hk : 0 < k) (ht : T ∈ F)
    (sub : A ⊆ T) (size : n+A.card ≤ k+1) : Branch (audience F) n (version H A) := by
  induction n generalizing T A with
  | zero =>
    obtain ⟨g,hg,fit⟩ := below (h.legal _ ht).1 sub
    exact ⟨g,hg,fit⟩
  | succ n ih =>
    obtain ⟨x,mv⟩ := h.move T ht
    refine ⟨x,audience_mem h hk ht mv,fun b => ?_⟩
    change Branch _ _ {g | g ∈ version H A ∧ g x = b}
    rw [← version_insert]
    by_cases eq : n = 0
    · subst n
      obtain ⟨g,hg,fit⟩ := below (mv.2 b).1 (Finset.insert_subset_insert _ sub)
      exact ⟨g,hg,fit⟩
    obtain ⟨p,hp,out,_⟩ := available h ht (A := A) (B := ∅)
      (by rw [Finset.card_empty]; omega)
    apply ih ((mv.2 b).2 _ hp)
    · apply Finset.insert_subset_insert
      exact fun q hq => Finset.mem_erase.mpr ⟨fun e => out (e ▸ hq),sub hq⟩
    have lim := Finset.card_insert_le (x,b) A
    omega

lemma Core.persistent (h : Core H k F) (hk : 0 < k) (x : X) (hx : x ∈ audience F)
    (b : Bool) : Branch (audience F) k (side H x b) := by
  obtain ⟨T,ht,hp⟩ := hx b
  have eq : side H x b = version H {(x,b)} := by
    ext g
    simp [side,version,Fits]
  rw [eq]
  exact h.branch hk ht (Finset.singleton_subset_iff.mpr hp) (by simp)

lemma Branch.map (e : Y → X) {J : Set (Y → Bool)} {S : Set Y}
    (ht : Branch S n J) (hz : ∀ y ∈ S, e y ∈ Z)
    (lift : ∀ g ∈ J, ∃ f ∈ H, f ∘ e = g) : Branch Z n H := by
  induction n generalizing H J with
  | zero =>
    obtain ⟨g,hg⟩ := ht
    obtain ⟨f,hf,_⟩ := lift _ hg
    exact ⟨f,hf⟩
  | succ n ih =>
    obtain ⟨y,hy,hc⟩ := ht
    refine ⟨e y,hz y hy,fun b => ih (hc b) ?_⟩
    rintro g ⟨hg,he⟩
    obtain ⟨f,hf,rfl⟩ := lift g hg
    exact ⟨f,⟨hf,he⟩,rfl⟩

theorem peel_bound (hk : 0 < k) (hp : Peels H k) : Compressible H k := by
  by_contra hn
  obtain ⟨Y,F,h,_⟩ := witness hn
  obtain ⟨T,ht⟩ := h.nonempty
  obtain ⟨x,mv⟩ := h.move _ ht
  let Z : Set X := Subtype.val '' audience F
  have ne : Z.Nonempty := ⟨x.val,x,audience_mem h hk ht mv,rfl⟩
  obtain ⟨_,⟨y,hy,rfl⟩,b,bad⟩ := hp Z ((Set.toFinite (audience F)).image Subtype.val) ne
  apply bad
  refine (h.persistent hk _ hy b).map Subtype.val (fun u hu => ⟨u,hu,rfl⟩) ?_
  rintro _ ⟨⟨g,hg,rfl⟩,he⟩
  exact ⟨g,⟨hg,he⟩,rfl⟩

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeTransfer
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X Y R : Type} {H : Set (X → Bool)} {J : Set (Y → Bool)}
variable {k : ℕ} {Z : Set X} {S : Set Y}

theorem Branch.project (e : Y → X) (ht : Branch Z k H)
    (visible : ∀ x ∈ Z, ∀ f ∈ H, ∀ g ∈ H, f x ≠ g x → ∃ y ∈ S, e y = x)
    (rows : ∀ f ∈ H, f ∘ e ∈ J) : Branch S k J := by
  induction k generalizing H J with
  | zero =>
    obtain ⟨f,hf⟩ := ht
    exact ⟨_,rows f hf⟩
  | succ k ih =>
    obtain ⟨x,hx,tree⟩ := ht
    obtain ⟨f,hf,ef⟩ := (tree false).nonempty
    obtain ⟨g,hg,eg⟩ := (tree true).nonempty
    obtain ⟨y,hy,rfl⟩ := visible x hx f hf g hg (by simp [ef,eg])
    refine ⟨y,hy,fun b => ih (tree b) ?_ ?_⟩
    · exact fun u hu p hp q hq => visible u hu p hp.1 q hq.1
    exact fun p hp => ⟨rows p hp.1,hp.2⟩

theorem Branch.count (ht : Branch Z k H) (u : R → X → Bool) (D : Finset R)
    (cover : ∀ f ∈ H, ∃ r ∈ D, u r = f) : 2^k ≤ D.card := by
  induction k generalizing D H with
  | zero =>
    obtain ⟨f,hf⟩ := ht
    obtain ⟨r,hr,_⟩ := cover _ hf
    exact Finset.card_pos.mpr ⟨r,hr⟩
  | succ k ih =>
    obtain ⟨x,_,tree⟩ := ht
    let A (b) := D.filter fun r => u r x = b
    have le (b) : 2^k ≤ (A b).card := by
      apply ih (tree b)
      rintro f ⟨hf,he⟩
      obtain ⟨r,hr,rfl⟩ := cover _ hf
      exact ⟨r,Finset.mem_filter.mpr ⟨hr,he⟩,rfl⟩
    have ds : Disjoint (A false) (A true) := by
      apply Finset.disjoint_left.mpr
      intro r hr he
      exact Bool.false_ne_true ((Finset.mem_filter.mp hr).2.symm.trans
        (Finset.mem_filter.mp he).2)
    have sub : A false ∪ A true ⊆ D :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [pow_succ,mul_two]
    exact (Nat.add_le_add (le false) (le true)).trans
      ((Finset.card_union_of_disjoint ds).symm.le.trans (Finset.card_le_card sub))

def PositivePeels (H : Set (X → Bool)) (k : ℕ) :=
  ∀ Z : Set X, Z.Nonempty → ∃ x ∈ Z, ¬ Branch Z k (side H x true)

theorem PositivePeels.compress (h : PositivePeels H k) (hk : 0 < k) : Compressible H k := by
  apply peel_bound hk
  intro Z _ ne
  obtain ⟨x,hx,kill⟩ := h Z ne
  exact ⟨x,hx,true,kill⟩

lemma PositivePeels.at_image (h : PositivePeels J k) (e : Y → X) (ne : (e ⁻¹' Z).Nonempty)
    (rows : ∀ y, e y ∈ Z → ∀ f ∈ H, f (e y) = true → f ∘ e ∈ J)
    (visible : ∀ y, e y ∈ Z → ∀ f ∈ H, f (e y) = true → ∀ g ∈ H, g (e y) = true →
      ∀ x ∈ Z, f x ≠ g x → x ∈ Set.range e) :
    ∃ x ∈ Z, ¬ Branch Z k (side H x true) := by
  obtain ⟨y,hy,kill⟩ := h _ ne
  refine ⟨e y,hy,fun ht => kill (ht.project e ?_ ?_)⟩
  · rintro x hx f ⟨hf,ef⟩ g ⟨hg,eg⟩ diff
    obtain ⟨u,rfl⟩ := visible _ hy _ hf ef _ hg eg _ hx diff
    exact ⟨u,hx,rfl⟩
  exact fun f hf => ⟨rows _ hy _ hf.1 hf.2,hf.2⟩

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeSmall
namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

def pool (p q : Key (Fin 4)) (a b : Bool) : Finset (Row (Fin 4)) :=
  Finset.univ.filter fun r => bit r p = a ∧ bit r q = b

def near (p q : Key (Fin 4)) (r : Row (Fin 4)) : Bool :=
  match r.1 with
  | none => true
  | some (i,_) => decide (i = p.1 ∨ i = q.1)

set_option maxHeartbeats 1600000 in
theorem table :
    ∀ p : Port, ∃ a : Bool, ∀ (i : Fin 2) (q : Port), ∃ b : Bool,
      (pool (0,p) (i.castLE (by decide),q) a b).card ≤ 3 ∧
      ∀ r : Row (Fin 4), r ∈ pool (0,p) (i.castLE (by decide),q) a b →
        near (0,p) (i.castLE (by decide),q) r = true := by
  decide +kernel

variable [DecidableEq I]

def restore (i j : I) (r : Row (Fin 4)) : Row I :=
  (r.1.map fun p => (if p.1 = 0 then i else j,p.2),r.2)

omit [DecidableEq I] in
lemma restored (i j : I) (f : I → Fin 4) (fi : f i = 0)
    (hi : ∀ a, f a = f i ↔ a = i) (hj : ∀ a, f a = f j ↔ a = j)
    (r : Row I) (p q : Port)
    (h : near (0,p) (f j,q) (shrinkRow f r) = true) :
    restore i j (shrinkRow f r) = r := by
  rcases r with ⟨_|⟨x,b⟩,c⟩
  · rfl
  simp only [near,shrinkRow,Option.map_some,decide_eq_true_eq] at h
  rw [← fi,hi,hj] at h
  rcases h with rfl | rfl
  · simp [restore,shrinkRow,fi]
  by_cases he : f x = 0
  · have eq : x = i := (hi _).mp (he.trans fi.symm)
    simp [restore,shrinkRow,eq,fi]
  simp [restore,shrinkRow,he]

lemma small_side (p : Key I) : ∃ a : Bool, ∀ q : Key I, ∃ b : Bool, ∃ D : Finset (Row I),
    D.card ≤ 3 ∧ ∀ r : Row I, bit r p = a → bit r q = b → r ∈ D := by
  obtain ⟨i,p⟩ := p
  obtain ⟨a,win⟩ := table p
  refine ⟨a,?_⟩
  rintro ⟨j,q⟩
  let f (x : I) : Fin 4 := if x = i then 0 else if x = j then 1 else 2
  have fi : f i = 0 := by simp [f]
  have hi (x) : f x = f i ↔ x = i := by
    by_cases he : x = i
    · simp [he]
    simp [f,he]; split_ifs <;> decide
  have hj (x) : f x = f j ↔ x = j := by
    by_cases eq : j = i
    · subst j; exact hi _
    by_cases he : x = j
    · simp [he]
    simp [f,eq,he]; split_ifs <;> decide
  let j' : Fin 2 := ⟨(f j).val,by simp [f]; split_ifs <;> decide⟩
  obtain ⟨b,lim,ok⟩ := win j' q
  let D := pool (0,p) (f j,q) a b
  refine ⟨b,D.image (restore i j),Finset.card_image_le.trans lim,?_⟩
  intro r ha hb
  have mem : shrinkRow f r ∈ D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · rw [← fi,shrink_bit _ hi]; exact ha
    rw [shrink_bit _ hj]; exact hb
  exact Finset.mem_image.mpr ⟨_,mem,restored i j f fi hi hj r p q (ok _ mem)⟩

theorem top_peels : PositivePeels (top I) 4 := by
  intro Z ne
  obtain ⟨x,hx⟩ := ne
  refine ⟨x,hx,?_⟩
  rintro ⟨p,_,move⟩
  obtain ⟨a,ha⟩ := small_side p
  obtain ⟨q,_,next⟩ := move a
  obtain ⟨b,D,lim,all⟩ := ha q
  have le : 2^2 ≤ D.card := by
    apply (next b).count bit
    rintro f ⟨⟨⟨hf,hx⟩,hp⟩,hq⟩
    rcases hf with rfl|⟨r,rfl⟩
    · contradiction
    exact ⟨r,all r hp hq,rfl⟩
  omega

end SampleCompression.SeedResearch.Exchange.Block

-- SampleCompressionExchangePaths
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical

theorem PositivePeels.join {X A B R : Type} {k : ℕ}
    {H : Set (X → Bool)} {G : Set (A → Bool)} {J : R → Set (B → Bool)}
    (head : PositivePeels G k) (children : ∀ r, PositivePeels (J r) k)
    (u : A → X) (v : R → B → X)
    (cover : ∀ x, x ∈ Set.range u ∨ ∃ r, x ∈ Set.range (v r))
    (initial : ∀ f ∈ H, f ∘ u ∈ G)
    (localRows : ∀ r y, ∀ f ∈ H, f (v r y) = true → f ∘ v r ∈ J r)
    (outside : ∀ r y, ∀ f ∈ H, f (v r y) = true → ∀ g ∈ H, g (v r y) = true →
      ∀ x, f x ≠ g x → x ∈ Set.range (v r)) :
    PositivePeels H k := by
  intro Z ne
  by_cases ex : ∃ r, (v r ⁻¹' Z).Nonempty
  · obtain ⟨r,hr⟩ := ex
    refine (children r).at_image (v r) hr (fun y _ => localRows r y) ?_
    exact fun y _ f hf ef g hg eg x _ => outside r y f hf ef g hg eg x
  have sub : Z ⊆ Set.range u := by
    intro x hx
    rcases cover x with e | ⟨r,y,rfl⟩
    · exact e
    exact (ex ⟨r,y,hx⟩).elim
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,rfl⟩ := sub hx
  exact head.at_image u ⟨y,hx⟩ (fun _ _ f hf _ => initial f hf)
    (fun _ _ _ _ _ _ _ _ _ hz _ => sub hz)

end SampleCompression.SeedResearch.Exchange

namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

variable [DecidableEq I] {J : Set (Y → Bool)}

theorem plant_peels (hj : PositivePeels J 4) : PositivePeels (plant I J) 4 := by
  refine PositivePeels.join (R := Row I) (J := fun _ => J) top_peels
    (fun _ => hj) Sum.inl (fun r y => Sum.inr (r,y)) ?_ ?_ ?_ ?_
  · rintro (p|⟨r,y⟩)
    · exact Or.inl ⟨p,rfl⟩
    exact Or.inr ⟨r,y,rfl⟩
  · rintro _ (rfl|⟨r,g,_,rfl⟩)
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨r,rfl⟩
  · intro r y f hf pos
    obtain ⟨g,hg,rfl⟩ := active hf pos
    have eq : path r g ∘ (fun z => Sum.inr (r,z)) = g := by
      funext z
      simp [path]
    rwa [eq]
  intro r y f hf pos g hg pos' x diff
  obtain ⟨a,_,rfl⟩ := active hf pos
  obtain ⟨b,_,rfl⟩ := active hg pos'
  rcases x with p|⟨s,z⟩
  · exact (diff rfl).elim
  by_cases same : s = r
  · subst s; exact ⟨z,rfl⟩
  simp [path,same] at diff

lemma unit_peels : PositivePeels (Set.univ : Set (Unit → Bool)) 4 := by
  intro Z ne
  obtain ⟨x,hx⟩ := ne
  refine ⟨x,hx,?_⟩
  rintro ⟨y,_,move⟩
  obtain ⟨f,⟨_,yes⟩,no⟩ := (move false).nonempty
  cases x; cases y
  exact Bool.false_ne_true (no.symm.trans yes)

def Varies (H : Set (X → Bool)) := ∀ x, ∀ b, ∃ f ∈ H, f x = b

lemma plant_varies (hz : zeroRow _ ∈ J) (hv : Varies J) : Varies (plant I J) := by
  intro x b
  cases b
  · exact ⟨_,Or.inl rfl,rfl⟩
  rcases x with ⟨i,t,a⟩ | ⟨r,y⟩
  · refine ⟨path (place i a,true) (zeroRow _),Or.inr ⟨_,_,hz,rfl⟩,?_⟩
    cases t <;> cases a <;> simp [path,bit,mark,tag,ask,place]
  obtain ⟨g,hg,eq⟩ := hv y true
  exact ⟨path r g,Or.inr ⟨_,_,hg,rfl⟩,by simp [path,eq]⟩

lemma project_one {H : Set (X → Bool)} {e : Domain I Y ↪ X}
    (h : Shows H (plant I J) e) (hz : zeroRow _ ∈ J) (i : I) :
    Shows H J (enter e (none,false)) := by
  let r : Row I := (none,false)
  let p := key (I := I) none i
  have up := (h.child hz r p _ (hit _ _ _)).up
  refine ⟨?_,?_⟩
  · intro f hf
    rcases h.down _ hf with h0|⟨s,g,hg,eq⟩
    · have e0 : f ∘ enter e r = zeroRow _ :=
        funext fun y => congrFun h0 (.inr (r,y))
      exact e0.symm ▸ hz
    by_cases rs : r = s
    · subst s
      have eg : f ∘ enter e r = g :=
        funext fun y => (congrFun eq (.inr (r,y))).trans (by simp [path])
      exact eg.symm ▸ hg
    have e0 : f ∘ enter e r = zeroRow _ :=
      funext fun y => (congrFun eq (.inr (r,y))).trans (by simp [path,rs,zeroRow])
    exact e0.symm ▸ hz
  intro g hg
  obtain ⟨f,hf,eq⟩ := up g hg
  exact ⟨f,hf.1,eq⟩

theorem joint_examples (k : ℕ) : ∃ (X : Type) (_inst : Fintype X) (H : Set (X → Bool)),
    Thin H ∧ zeroRow _ ∈ H ∧ Varies H ∧ (∀ n ≤ k, Passes H n) ∧ PositivePeels H 4 := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,Set.univ,unit_thin,Set.mem_univ _,
      fun _ b => ⟨fun _ => b,Set.mem_univ _,rfl⟩,?_,unit_peels⟩
    intro n hn
    obtain rfl : n = 0 := by omega
    exact unit_passes
  | succ k ih =>
    obtain ⟨Y,inst,G,hg,hz,hv,hp,peel⟩ := ih
    let _ := inst
    refine ⟨Domain (Fin (k+1)) Y,inferInstance,plant _ G,plant_thin hg hz,
      Or.inl rfl,plant_varies hz hv,?_,plant_peels peel⟩
    intro n hn
    by_cases he : n = k+1
    · subst n; exact plant_passes hz (hp _ le_rfl)
    intro h
    exact hp n (by omega) (project_one h hz 0)

theorem separation (k : ℕ) : ∃ (X : Type) (_inst : Fintype X) (H : Set (X → Bool)),
    VCAtMost H 2 ∧ (∀ n ≤ k, Tests n H ∧ ForkTree n H) ∧ Compressible H 4 := by
  obtain ⟨X,inst,H,hv,_,_,hp,peel⟩ := joint_examples k
  let _ := inst
  exact ⟨X,inst,H,hv.vc,fun n hn =>
    ⟨Passes.self (hp n hn),(Passes.self (hp n hn)).forks⟩,peel.compress (by decide)⟩

end SampleCompression.SeedResearch.Exchange.Block

-- SampleCompressionProductTrace
namespace SampleCompression.SeedResearch
universe u v
variable {X : Type u} {Y : Type v}

def ProductClass (H : Set (X → Bool)) (G : Set (Y → Bool)) : Set (X ⊕ Y → Bool) :=
  {f | ∃ a ∈ H, ∃ b ∈ G, f = Sum.elim a b}

def leftOpt (p : (X ⊕ Y) × Bool) : Option (X×Bool) :=
  match p.1 with
  | Sum.inl x => some (x,p.2)
  | Sum.inr _ => none

def rightOpt (p : (X ⊕ Y) × Bool) : Option (Y×Bool) :=
  match p.1 with
  | Sum.inl _ => none
  | Sum.inr y => some (y,p.2)

def leftSample (S : Sample (X ⊕ Y)) : Sample X :=
  S.filterMap leftOpt (by
    rintro ⟨a,b⟩ ⟨a',b'⟩ p hp hp'
    cases a <;> cases a' <;> simp [leftOpt] at hp hp' ⊢
    exact Prod.mk.inj (hp.trans hp'.symm))

def rightSample (S : Sample (X ⊕ Y)) : Sample Y :=
  S.filterMap rightOpt (by
    rintro ⟨a,b⟩ ⟨a',b'⟩ p hp hp'
    cases a <;> cases a' <;> simp [rightOpt] at hp hp' ⊢
    exact Prod.mk.inj (hp.trans hp'.symm))

lemma leftSample_mem {S : Sample (X ⊕ Y)} {p : X×Bool} :
    p ∈ leftSample S ↔ (Sum.inl p.1,p.2) ∈ S := by
  constructor
  · intro hp
    obtain ⟨⟨q,b⟩,hq,he⟩ := (Finset.mem_filterMap _).mp hp
    cases q with
    | inl x =>
      simp [leftOpt] at he
      rw [← he]
      exact hq
    | inr y => simp [leftOpt] at he
  · intro hp
    exact (Finset.mem_filterMap _).mpr ⟨(Sum.inl p.1,p.2),hp,by cases p; rfl⟩

lemma rightSample_mem {S : Sample (X ⊕ Y)} {p : Y×Bool} :
    p ∈ rightSample S ↔ (Sum.inr p.1,p.2) ∈ S := by
  constructor
  · intro hp
    obtain ⟨⟨q,b⟩,hq,he⟩ := (Finset.mem_filterMap _).mp hp
    cases q with
    | inl x => simp [rightOpt] at he
    | inr y =>
      simp [rightOpt] at he
      rw [← he]
      exact hq
  · intro hp
    exact (Finset.mem_filterMap _).mpr ⟨(Sum.inr p.1,p.2),hp,by cases p; rfl⟩

def leftEmbed : (X×Bool) ↪ ((X ⊕ Y)×Bool) :=
  ⟨fun p => (Sum.inl p.1,p.2),by
    intro a b h
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (congrArg (fun p : (X ⊕ Y)×Bool => p.2) h)⟩

def rightEmbed : (Y×Bool) ↪ ((X ⊕ Y)×Bool) :=
  ⟨fun p => (Sum.inr p.1,p.2),by
    intro a b h
    exact Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (congrArg (fun p : (X ⊕ Y)×Bool => p.2) h)⟩

noncomputable def mergeSamples (L : Sample X) (R : Sample Y) : Sample (X ⊕ Y) :=
  by classical exact L.map leftEmbed ∪ R.map rightEmbed

lemma merge_left (L : Sample X) (R : Sample Y) : leftSample (mergeSamples L R) = L := by
  classical
  ext p
  rw [leftSample_mem]
  unfold mergeSamples
  constructor
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hp
      have hqp : q=p := leftEmbed.injective (show leftEmbed q = leftEmbed p from he)
      rwa [hqp] at hq
    · obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hp
      have hh := congrArg Prod.fst he
      simp [rightEmbed] at hh
  · intro hp
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨p,hp,rfl⟩)

lemma merge_right (L : Sample X) (R : Sample Y) : rightSample (mergeSamples L R) = R := by
  classical
  ext p
  rw [rightSample_mem]
  unfold mergeSamples
  constructor
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hp
      have hh := congrArg Prod.fst he
      simp [leftEmbed] at hh
    · obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hp
      have hqp : q=p := rightEmbed.injective (show rightEmbed q = rightEmbed p from he)
      rwa [hqp] at hq
  · intro hp
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨p,hp,rfl⟩)

lemma merge_subset {L : Sample X} {R : Sample Y} {S : Sample (X ⊕ Y)}
    (hL : L ⊆ leftSample S) (hR : R ⊆ rightSample S) : mergeSamples L R ⊆ S := by
  classical
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact leftSample_mem.mp (hL hq)
  · obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact rightSample_mem.mp (hR hq)

lemma merge_card (L : Sample X) (R : Sample Y) :
    (mergeSamples L R).card ≤ L.card+R.card := by
  classical
  unfold mergeSamples
  exact (Finset.card_union_le _ _).trans_eq (by simp)

lemma product_trace_iff (K : Sample (X ⊕ Y)) {a a' : X→Bool} {b b' : Y→Bool} :
    correctPoints (Sum.elim a b) K = correctPoints (Sum.elim a' b') K ↔
      correctPoints a (leftSample K) = correctPoints a' (leftSample K) ∧
      correctPoints b (rightSample K) = correctPoints b' (rightSample K) := by
  classical
  constructor
  · intro he
    constructor
    · apply trace_agree_of_point_agree
      intro p hp
      exact trace_eq_label (X := X ⊕ Y) (f := Sum.elim a b) (g := Sum.elim a' b') he (leftSample_mem.mp hp)
    · apply trace_agree_of_point_agree
      intro p hp
      exact trace_eq_label (X := X ⊕ Y) (f := Sum.elim a b) (g := Sum.elim a' b') he (rightSample_mem.mp hp)
  · rintro ⟨hL,hR⟩
    apply trace_agree_of_point_agree
    rintro ⟨x,c⟩ hp
    cases x with
    | inl x =>
      exact trace_eq_label (f := a) (g := a') hL (leftSample_mem.mpr hp : (x,c) ∈ leftSample K)
    | inr y =>
      exact trace_eq_label (f := b) (g := b') hR (rightSample_mem.mpr hp : (y,c) ∈ rightSample K)

def elimPair : ((X→Bool)×(Y→Bool)) → (X ⊕ Y→Bool) :=
  fun p => Sum.elim p.1 p.2

lemma elimPair_injective : Function.Injective (@elimPair X Y) := by
  intro p q he
  apply Prod.ext
  · funext x
    exact congrFun he (Sum.inl x)
  · funext y
    exact congrFun he (Sum.inr y)

noncomputable def productPool (P : Sample X → Finset (X→Bool))
    (Q : Sample Y → Finset (Y→Bool)) (K : Sample (X ⊕ Y)) : Finset (X ⊕ Y→Bool) :=
  by classical exact ((P (leftSample K)).product (Q (rightSample K))).image elimPair

theorem productPool_is_system {H : Set (X→Bool)} {G : Set (Y→Bool)}
    {P : Sample X → Finset (X→Bool)} {Q : Sample Y → Finset (Y→Bool)}
    (hP : IsTraceSystem H P) (hQ : IsTraceSystem G Q) :
    IsTraceSystem (ProductClass H G) (productPool P Q) := by
  classical
  intro K
  refine ⟨?_,?_,?_⟩
  · intro f hf
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨a,(hP (leftSample K)).1 (Finset.mem_product.mp hab).1,b,
      (hQ (rightSample K)).1 (Finset.mem_product.mp hab).2,rfl⟩
  · rintro f ⟨a,ha,b,hb,rfl⟩
    obtain ⟨a',ha',he⟩ := (hP (leftSample K)).2.1 a ha
    obtain ⟨b',hb',hf⟩ := (hQ (rightSample K)).2.1 b hb
    exact ⟨Sum.elim a' b',Finset.mem_image.mpr ⟨(a',b'),Finset.mem_product.mpr ⟨ha',hb'⟩,rfl⟩,
      (product_trace_iff K).mpr ⟨he,hf⟩⟩
  · intro f hf g hg he
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨⟨a',b'⟩,hab',rfl⟩ := Finset.mem_image.mp hg
    have h := (product_trace_iff K).mp he
    have h1 := (hP (leftSample K)).2.2 (Finset.mem_product.mp hab).1 (Finset.mem_product.mp hab').1 h.1
    have h2 := (hQ (rightSample K)).2.2 (Finset.mem_product.mp hab).2 (Finset.mem_product.mp hab').2 h.2
    rw [show (a,b)=(a',b') from Prod.ext h1 h2]

noncomputable def mergePools (C : Finset (X→Bool)) (D : Finset (Y→Bool)) : Finset (X ⊕ Y→Bool) :=
  by classical exact (C.product D).image elimPair

theorem product_weakLaw {C : Finset (X→Bool)} {D : Finset (Y→Bool)} {S : Sample (X ⊕ Y)}
    (hC : WeakLaw C (leftSample S)) (hD : WeakLaw D (rightSample S)) :
    WeakLaw (mergePools C D) S := by
  classical
  unfold mergePools
  obtain ⟨w,hw,hwp⟩ := hC
  obtain ⟨v,hv,hvp⟩ := hD
  let weight (f : X⊕Y→Bool) : ℕ := w (fun x => f (Sum.inl x)) * v (fun y => f (Sum.inr y))
  have hsum (A : Finset (X→Bool)) (B : Finset (Y→Bool)) :
      (∑ f ∈ (A.product B).image elimPair, weight f) =
        (∑ a ∈ A, w a) * (∑ b ∈ B,v b) := by
    rw [Finset.sum_image elimPair_injective.injOn,Finset.product_eq_sprod,Finset.sum_product]
    simp only [weight,elimPair,Sum.elim_inl,Sum.elim_inr]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
  refine ⟨weight,?_,?_⟩
  · rw [hsum]
    exact Nat.mul_pos hw hv
  · rintro ⟨x,c⟩ hp
    rw [hsum]
    cases x with
    | inl x =>
      have he : (((C.product D).image elimPair).filter fun f => f (Sum.inl x)=c) =
          ((C.filter (fun a => a x=c)).product D).image elimPair := by
        ext f
        constructor
        · intro hf
          obtain ⟨hfP,hfc⟩ := Finset.mem_filter.mp hf
          obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hfP
          exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hab).1,hfc⟩,(Finset.mem_product.mp hab).2⟩,rfl⟩
        · intro hf
          obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hf
          obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
          obtain ⟨haC,hac⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨haC,hb⟩,rfl⟩,hac⟩
      change 3*((∑ a ∈ C,w a)*(∑ b ∈ D,v b)) ≤ 4*(∑ f ∈ (((C.product D).image elimPair).filter fun f => f (Sum.inl x)=c),weight f)
      rw [he,hsum]
      have hh := hwp (x,c) (leftSample_mem.mpr hp)
      calc
        _ = (3*(∑ a ∈ C,w a))*(∑ b ∈ D,v b) := by ring
        _ ≤ (4*(∑ a ∈ C.filter (fun a => a x=c),w a))*(∑ b ∈ D,v b) := Nat.mul_le_mul_right _ hh
        _ = _ := by ring
    | inr y =>
      have he : (((C.product D).image elimPair).filter fun f => f (Sum.inr y)=c) =
          (C.product (D.filter (fun b => b y=c))).image elimPair := by
        ext f
        constructor
        · intro hf
          obtain ⟨hfP,hfc⟩ := Finset.mem_filter.mp hf
          obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hfP
          exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨(Finset.mem_product.mp hab).1,Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hab).2,hfc⟩⟩,rfl⟩
        · intro hf
          obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hf
          obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
          obtain ⟨hbD,hbc⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hbD⟩,rfl⟩,hbc⟩
      change 3*((∑ a ∈ C,w a)*(∑ b ∈ D,v b)) ≤ 4*(∑ f ∈ (((C.product D).image elimPair).filter fun f => f (Sum.inr y)=c),weight f)
      rw [he,hsum]
      have hh := hvp (y,c) (rightSample_mem.mpr hp)
      calc
        _ = (∑ a ∈ C,w a)*(3*(∑ b ∈ D,v b)) := by ring
        _ ≤ (∑ a ∈ C,w a)*(4*(∑ b ∈ D.filter (fun b => b y=c),v b)) := Nat.mul_le_mul_left _ hh
        _ = _ := by ring

theorem selectable_trace_product {H : Set (X→Bool)} {G : Set (Y→Bool)} {r t : ℕ}
    (hH : SelectableWeakTrace H r) (hG : SelectableWeakTrace G t) :
    SelectableWeakTrace (ProductClass H G) (r+t) := by
  classical
  obtain ⟨P,hP,hPH⟩ := hH
  obtain ⟨Q,hQ,hQG⟩ := hG
  refine ⟨productPool P Q,productPool_is_system hP hQ,?_⟩
  rintro S ⟨f,⟨a,ha,b,hb,rfl⟩,hfit⟩
  have hL : Realizable H (leftSample S) :=
    ⟨a,ha,fun x y hp => hfit (Sum.inl x) y (leftSample_mem.mp hp)⟩
  have hR : Realizable G (rightSample S) :=
    ⟨b,hb,fun x y hp => hfit (Sum.inr x) y (rightSample_mem.mp hp)⟩
  obtain ⟨L,hLsub,hLc,hlaw⟩ := hPH _ hL
  obtain ⟨R,hRsub,hRc,hrlaw⟩ := hQG _ hR
  let K := mergeSamples L R
  refine ⟨K,merge_subset hLsub hRsub,(merge_card L R).trans (Nat.add_le_add hLc hRc),?_⟩
  have he : productPool P Q K = ((P L).product (Q R)).image elimPair := by
    simp [K,productPool,merge_left,merge_right]
  rw [he]
  exact product_weakLaw hlaw hrlaw

def leftPart (A : Finset (X⊕Y)) : Finset X :=
  A.filterMap (fun x => match x with | Sum.inl a => some a | Sum.inr _ => none)
    (by intro a b c ha hb; cases a <;> cases b <;> simp_all)

def rightPart (A : Finset (X⊕Y)) : Finset Y :=
  A.filterMap (fun x => match x with | Sum.inl _ => none | Sum.inr b => some b)
    (by intro a b c ha hb; cases a <;> cases b <;> simp_all)

lemma leftPart_mem {A : Finset (X⊕Y)} {x : X} :
    x ∈ leftPart A ↔ Sum.inl x ∈ A := by
  constructor
  · intro hx
    obtain ⟨a,ha,he⟩ := (Finset.mem_filterMap _).mp hx
    cases a with
    | inl a => simp at he; rwa [he] at ha
    | inr b => simp at he
  · intro hx
    exact (Finset.mem_filterMap _).mpr ⟨Sum.inl x,hx,rfl⟩

lemma rightPart_mem {A : Finset (X⊕Y)} {y : Y} :
    y ∈ rightPart A ↔ Sum.inr y ∈ A := by
  constructor
  · intro hy
    obtain ⟨a,ha,he⟩ := (Finset.mem_filterMap _).mp hy
    cases a with
    | inl a => simp at he
    | inr b => simp at he; rwa [he] at ha
  · intro hy
    exact (Finset.mem_filterMap _).mpr ⟨Sum.inr y,hy,rfl⟩

def inlEmbedding : X ↪ X⊕Y := ⟨Sum.inl,Sum.inl_injective⟩
def inrEmbedding : Y ↪ X⊕Y := ⟨Sum.inr,Sum.inr_injective⟩

lemma part_card_sum (A : Finset (X⊕Y)) :
    A.card = (leftPart A).card+(rightPart A).card := by
  classical
  let L : Finset (X⊕Y) := (leftPart A).map inlEmbedding
  let R : Finset (X⊕Y) := (rightPart A).map inrEmbedding
  have he : L∪R=A := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
        exact leftPart_mem.mp ha
      · obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hx
        exact rightPart_mem.mp hb
    · intro hx
      cases x with
      | inl a => exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a,leftPart_mem.mpr hx,rfl⟩)
      | inr b => exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨b,rightPart_mem.mpr hx,rfl⟩)
  have hd : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hp
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hq
    have hh : Sum.inl a = Sum.inr b := ha.trans hb.symm
    contradiction
  calc
    A.card = (L∪R).card := congrArg Finset.card he.symm
    _ = (leftPart A).card+(rightPart A).card := by rw [Finset.card_union_of_disjoint hd]; simp [L,R]

theorem product_vcAtMost {H : Set (X→Bool)} {G : Set (Y→Bool)} {d e : ℕ}
    (hH : VCAtMost H d) (hG : VCAtMost G e) : VCAtMost (ProductClass H G) (d+e) := by
  classical
  intro A hA
  have hL : Shatters H (leftPart A) := by
    intro b
    obtain ⟨f,⟨a,ha,c,hc,rfl⟩,hfit⟩ := hA (Sum.elim b (fun _ => false))
    exact ⟨a,ha,fun x hx => hfit (Sum.inl x) (leftPart_mem.mp hx)⟩
  have hR : Shatters G (rightPart A) := by
    intro b
    obtain ⟨f,⟨a,ha,c,hc,rfl⟩,hfit⟩ := hA (Sum.elim (fun _ => false) b)
    exact ⟨c,hc,fun y hy => hfit (Sum.inr y) (rightPart_mem.mp hy)⟩
  rw [part_card_sum A]
  exact Nat.add_le_add (hH _ hL) (hG _ hR)

theorem product_shatters {H : Set (X→Bool)} {G : Set (Y→Bool)}
    {A : Finset X} {B : Finset Y} (hA : Shatters H A) (hB : Shatters G B) :
    Shatters (ProductClass H G)
      (by classical exact A.map inlEmbedding ∪ B.map inrEmbedding) := by
  classical
  intro lab
  obtain ⟨a,ha,haf⟩ := hA (fun x => lab (Sum.inl x))
  obtain ⟨b,hb,hbf⟩ := hB (fun y => lab (Sum.inr y))
  refine ⟨Sum.elim a b,⟨a,ha,b,hb,rfl⟩,?_⟩
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    exact haf x hx
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    exact hbf y hy

theorem vcOne_selectable [Fintype X] {H : Set (X→Bool)} (hH : VCAtMost H 1) :
    SelectableWeakTrace H 4 :=
  ⟨tracePool H,tracePool_is_system H,fun _ hS => vcOne_weak_trace hH (tracePool_is_system H) hS⟩

theorem two_vcOne_product [Fintype X] [Fintype Y] {H : Set (X→Bool)} {G : Set (Y→Bool)}
    (hH : VCAtMost H 1) (hG : VCAtMost G 1) :
    VCAtMost (ProductClass H G) 2 ∧ SelectableWeakTrace (ProductClass H G) 8 :=
  ⟨product_vcAtMost hH hG,selectable_trace_product (vcOne_selectable hH) (vcOne_selectable hG)⟩

end SampleCompression.SeedResearch

-- SampleCompressionExchangeGap
namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

variable {H : Set (X → Bool)} {J : Set (Y → Bool)} {m n : ℕ}

theorem product_bound (h : Compressible H m) (j : Compressible J n) :
    Compressible (ProductClass H J) (m+n) := by
  obtain ⟨e,d,ok⟩ := h
  obtain ⟨a,b,good⟩ := j
  refine ⟨fun S => mergeSamples (e (leftSample S)) (a (rightSample S)),
    fun T => Sum.elim (d (leftSample T)) (b (rightSample T)),?_⟩
  rintro S ⟨_,⟨f,hf,g,hg,rfl⟩,fit⟩
  have l : Realizable H (leftSample S) := ⟨f,hf,fun x c hx =>
    fit _ _ (leftSample_mem.mp hx)⟩
  have r : Realizable J (rightSample S) := ⟨g,hg,fun x c hx =>
    fit _ _ (rightSample_mem.mp hx)⟩
  obtain ⟨le,lc,lf⟩ := ok _ l
  obtain ⟨re,rc,rf⟩ := good _ r
  refine ⟨merge_subset le re,(merge_card _ _).trans (Nat.add_le_add lc rc),?_⟩
  simp only [merge_left,merge_right]
  rintro (x|y) c hx
  · exact lf _ _ (leftSample_mem.mpr hx)
  exact rf _ _ (rightSample_mem.mpr hx)

lemma all_branch [Fintype Y] {J : Set (Y → Bool)} {m : ℕ} (h : Tests m J) :
    Branch Set.univ (m+1) J := by
  induction m generalizing J with
  | zero =>
    obtain ⟨T,_,_,_,x,_,mv⟩ := h (fun _ => 0)
    refine ⟨x,Set.mem_univ _,fun b => ?_⟩
    obtain ⟨f,hf,fit⟩ := (mv b).1
    exact ⟨f,hf,fit _ _ (Finset.mem_insert_self _ _)⟩
  | succ m ih =>
    obtain ⟨T,_,_,_,x,_,mv⟩ := h (fun _ => 0)
    refine ⟨x,Set.mem_univ _,fun b => ?_⟩
    have eq : side J x b = version J {(x,b)} := by
      ext f
      simp [side,version,Fits]
    rw [eq]
    exact ih (mv b).2.2

lemma product_pass [Fintype X] (h : Passes H n) (hz : zeroRow _ ∈ H) :
    Tests n (ProductClass H H) := by
  apply h (e := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩)
  constructor
  · rintro _ ⟨g,hg,_,_,rfl⟩
    exact hg
  intro g hg
  exact ⟨_,⟨g,hg,_,hz,rfl⟩,rfl⟩

lemma product_side [Fintype X] (h : Passes H n) (hv : Varies H)
    (x : X ⊕ X) (b : Bool) : Tests n (side (ProductClass H H) x b) := by
  rcases x with x|x
  · obtain ⟨f,hf,fit⟩ := hv x b
    apply h (e := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩)
    constructor
    · rintro _ ⟨⟨_,_,g,hg,rfl⟩,_⟩
      exact hg
    intro g hg
    exact ⟨_,⟨⟨f,hf,g,hg,rfl⟩,fit⟩,rfl⟩
  obtain ⟨f,hf,fit⟩ := hv x b
  apply h (e := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩)
  constructor
  · rintro _ ⟨⟨g,hg,_,_,rfl⟩,_⟩
    exact hg
  intro g hg
  exact ⟨_,⟨⟨g,hg,f,hf,rfl⟩,fit⟩,rfl⟩

theorem two_copies (k : ℕ) : ∃ (X : Type) (_inst : Fintype X) (H : Set (X → Bool)),
    VCAtMost H 4 ∧ Compressible H 8 ∧ ¬ Peels H (k+1) ∧
      ∀ n ≤ k, Tests n H ∧ ∀ x b, Tests n (side H x b) := by
  obtain ⟨X,inst,H,hv,hz,varies,hp,peel⟩ := joint_examples k
  let _ := inst
  have comp := peel.compress (by decide)
  refine ⟨X ⊕ X,inferInstance,ProductClass H H,product_vcAtMost hv.vc hv.vc,
    product_bound comp comp,?_,fun n hn =>
      ⟨product_pass (hp _ hn) hz,product_side (hp _ hn) varies⟩⟩
  intro h
  obtain ⟨x,_,_⟩ := all_branch (Passes.self (hp _ le_rfl))
  obtain ⟨u,_,b,out⟩ := h Set.univ (Set.toFinite _) ⟨Sum.inl x,Set.mem_univ _⟩
  exact out (all_branch (product_side (hp _ le_rfl) varies u b))

end SampleCompression.SeedResearch.Exchange.Block

-- SampleCompressionExchangeFamily
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X Y : Type} {H : Set (X → Bool)} {J : Set (Y → Bool)}
variable {k l m : ℕ} {F : Finset (Sample X)} {G : Finset (Sample Y)}
variable {R : Finset (Sample (X ⊕ Y))} {A : Sample X} {B : Sample Y}

def Clear (H : Set (X → Bool)) (k : ℕ) := ∀ F, ¬ Core H k F

theorem Clear.mono (hc : Clear H k) (le : k ≤ m) : Clear H m := by
  intro E h
  let D := E.biUnion fun T => T.powersetCard k
  have mem (U) : U ∈ D ↔ ∃ T ∈ E, U ⊆ T ∧ U.card = k := by
    simp only [D,Finset.mem_biUnion,Finset.mem_powersetCard]
  obtain ⟨V,hv⟩ := h.nonempty
  obtain ⟨S,sv,sc⟩ := Finset.exists_subset_card_eq (show k ≤ V.card by
    rwa [(h.legal _ hv).2])
  apply hc D
  refine ⟨⟨S,(mem S).mpr ⟨V,hv,sv,sc⟩⟩,?_,?_⟩
  · intro U hu
    obtain ⟨T,ht,ut,eq⟩ := (mem U).mp hu
    exact ⟨below (h.legal _ ht).1 ut,eq⟩
  intro U hu
  obtain ⟨T,ht,ut,eq⟩ := (mem U).mp hu
  obtain ⟨x,fr,mv⟩ := h.move T ht
  have ux : Fresh U x := fun b e => fr b (ut e)
  refine ⟨x,ux,fun b => ⟨below (mv b).1 (Finset.insert_subset_insert _ ut),?_⟩⟩
  intro p hp
  refine (mem _).mpr ⟨_,(mv b).2 p (ut hp),?_,(swap_card ux b hp).trans eq⟩
  exact Finset.insert_subset_insert _ (Finset.erase_subset_erase _ ut)

lemma merge_inl {x : X} {b : Bool} : (Sum.inl x,b) ∈ mergeSamples A B ↔ (x,b) ∈ A :=
  (leftSample_mem (p := (x,b)) (S := mergeSamples A B)).symm.trans (by rw [merge_left])

lemma merge_inr {y : Y} {b : Bool} : (Sum.inr y,b) ∈ mergeSamples A B ↔ (y,b) ∈ B :=
  (rightSample_mem (p := (y,b)) (S := mergeSamples A B)).symm.trans (by rw [merge_right])

lemma join_parts (T : Sample (X ⊕ Y)) :
    mergeSamples (leftSample T) (rightSample T) = T := by
  ext ⟨x,b⟩
  cases x with
  | inl x => exact merge_inl.trans (leftSample_mem (p := (x,b)))
  | inr y => exact merge_inr.trans (rightSample_mem (p := (y,b)))

lemma join_eq {U : Sample X} {V : Sample Y} :
    mergeSamples A B = mergeSamples U V ↔ A = U ∧ B = V := by
  constructor
  · intro h
    exact ⟨by simpa only [merge_left] using congrArg leftSample h,
      by simpa only [merge_right] using congrArg rightSample h⟩
  rintro ⟨rfl,rfl⟩; rfl

lemma join_card (A : Sample X) (B : Sample Y) :
    (mergeSamples A B).card = A.card + B.card := by
  have ds : Disjoint (A.map (leftEmbed (Y := Y))) (B.map (rightEmbed (X := X))) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hp
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hq
    have e : Sum.inl a.1 = (Sum.inr b.1 : X ⊕ Y) := congrArg Prod.fst (ha.trans hb.symm)
    contradiction
  rw [mergeSamples,Finset.card_union_of_disjoint ds,Finset.card_map,Finset.card_map]

lemma join_real :
    Realizable (ProductClass H J) (mergeSamples A B) ↔ Realizable H A ∧ Realizable J B := by
  constructor
  · rintro ⟨_,⟨f,hf,g,hg,rfl⟩,fit⟩
    exact ⟨⟨f,hf,fun _ _ e => fit _ _ (merge_inl.mpr e)⟩,
      ⟨g,hg,fun _ _ e => fit _ _ (merge_inr.mpr e)⟩⟩
  rintro ⟨⟨f,hf,ff⟩,⟨g,hg,fg⟩⟩
  refine ⟨_,⟨f,hf,g,hg,rfl⟩,?_⟩
  rintro (x|y) b h
  · exact ff _ _ (merge_inl.mp h)
  exact fg _ _ (merge_inr.mp h)

noncomputable section
local instance (priority := high) sumChoice : DecidableEq (X ⊕ Y) :=
  fun _ _ => Classical.propDecidable _

lemma join_add_l (A : Sample X) (B : Sample Y) (x : X) (b : Bool) :
    insert (Sum.inl x,b) (mergeSamples A B) = mergeSamples (insert (x,b) A) B := by
  ext ⟨u,c⟩
  cases u <;> simp [merge_inl,merge_inr]

lemma join_add_r (A : Sample X) (B : Sample Y) (y : Y) (b : Bool) :
    insert (Sum.inr y,b) (mergeSamples A B) = mergeSamples A (insert (y,b) B) := by
  ext ⟨u,c⟩
  cases u <;> simp [merge_inl,merge_inr]

lemma join_erase_l (A : Sample X) (B : Sample Y) (x : X) (b : Bool) :
    (mergeSamples A B).erase (Sum.inl x,b) = mergeSamples (A.erase (x,b)) B := by
  ext ⟨u,c⟩
  cases u <;> simp [merge_inl,merge_inr]

lemma join_erase_r (A : Sample X) (B : Sample Y) (y : Y) (b : Bool) :
    (mergeSamples A B).erase (Sum.inr y,b) = mergeSamples A (B.erase (y,b)) := by
  ext ⟨u,c⟩
  cases u <;> simp [merge_inl,merge_inr]

end

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeProject
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X Y : Type} {H : Set (X → Bool)} {J : Set (Y → Bool)}
variable {k l m : ℕ} {F : Finset (Sample X)} {G : Finset (Sample Y)}
variable {R : Finset (Sample (X ⊕ Y))} {A : Sample X} {B : Sample Y}

def gap (m k : ℕ) := (m-k)+(k-m)

noncomputable def slice (R : Finset (Sample (X ⊕ Y))) (m : ℕ) :=
  (R.image leftSample).filter fun A => A.card = m

lemma mem_slice : A ∈ slice R m ↔ A.card = m ∧ ∃ B, mergeSamples A B ∈ R := by
  constructor
  · intro e
    obtain ⟨mem,ac⟩ := Finset.mem_filter.mp e
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨ac,_,by rwa [join_parts]⟩
  rintro ⟨ac,B,hb⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,hb,merge_left _ _⟩,ac⟩

lemma move_project {x : X} (mv : Move (ProductClass H J) R (mergeSamples A B) (.inl x))
    (ac : A.card = m) : Move H (slice R m) A x := by
  have fr : Fresh A x := fun b e => mv.1 b (merge_inl.mpr e)
  refine ⟨fr,fun b => ⟨?_,?_⟩⟩
  · have real := (mv.2 b).1
    rw [join_add_l,join_real] at real
    exact real.1
  rintro ⟨y,c⟩ hp
  have he := (mv.2 b).2 _ (merge_inl.mpr hp)
  rw [swapIn,join_erase_l,join_add_l] at he
  exact mem_slice.mpr ⟨(swap_card fr b hp).trans ac,B,he⟩

def RightOnly (H : Set (X → Bool)) (J : Set (Y → Bool))
    (R : Finset (Sample (X ⊕ Y))) (A : Sample X) :=
  ∀ B, mergeSamples A B ∈ R → ∀ x, ¬ Move (ProductClass H J) R (mergeSamples A B) (.inl x)

lemma fixed_left (h : Core (ProductClass H J) (k+l) R) (hc : Clear H k)
    (hm : (slice R m).Nonempty)
    (best : ∀ U V, mergeSamples U V ∈ R → gap m k ≤ gap U.card k) :
    ∃ A ∈ slice R m, RightOnly H J R A := by
  by_cases le : k ≤ m
  · by_contra! bad
    apply hc.mono le (slice R m)
    refine ⟨hm,?_,?_⟩
    · intro U hu
      obtain ⟨ec,V,hv⟩ := mem_slice.mp hu
      exact ⟨(join_real.mp (h.legal _ hv).1).1,ec⟩
    intro U hu
    have ex := bad U hu
    unfold RightOnly at ex
    push Not at ex
    obtain ⟨V,_,x,mv⟩ := ex
    exact ⟨x,move_project mv (mem_slice.mp hu).1⟩
  obtain ⟨U,hu⟩ := hm
  have ec := (mem_slice.mp hu).1
  refine ⟨U,hu,?_⟩
  intro V hv x mv
  have size := (join_card _ _).symm.trans (h.legal _ hv).2
  obtain ⟨⟨y,c⟩,hy⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
  have next := (mv.2 false).2 _ (merge_inr.mpr hy)
  rw [swapIn,join_erase_r,join_add_l] at next
  have small := best _ _ next
  have fr : (x,false) ∉ U := fun e => mv.1 false (merge_inl.mpr e)
  rw [Finset.card_insert_of_notMem fr] at small
  unfold gap at small
  omega

lemma choose_slice (h : Core (ProductClass H J) (k+l) R) (hc : Clear H k) :
    ∃ A : Sample X, A.card ≤ k ∧ (∃ B, mergeSamples A B ∈ R) ∧ RightOnly H J R A := by
  obtain ⟨T,ht,hm⟩ := Finset.exists_min_image R
    (fun S => gap (leftSample S).card k) h.nonempty
  let m := (leftSample T).card
  have ne : (slice R m).Nonempty :=
    ⟨_,mem_slice.mpr ⟨rfl,rightSample T,by rwa [join_parts]⟩⟩
  have best (U V) (hv : mergeSamples U V ∈ R) : gap m k ≤ gap U.card k := by
    simpa only [merge_left] using hm _ hv
  obtain ⟨U,hu,only⟩ := fixed_left h hc ne best
  obtain ⟨ec,V,hv⟩ := mem_slice.mp hu
  refine ⟨U,?_,⟨V,hv⟩,only⟩
  by_contra! lt
  obtain ⟨⟨x,b⟩,hx⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  obtain ⟨y|y,mv⟩ := h.move _ hv
  · exact only V hv y mv
  have next := (mv.2 false).2 _ (merge_inl.mpr hx)
  rw [swapIn,join_erase_l,join_add_r] at next
  have small := best _ _ next
  have len := Finset.card_erase_add_one hx
  unfold gap at small
  omega

theorem Clear.product (hc : Clear H k) (hd : Clear J l) :
    Clear (ProductClass H J) (k+l) := by
  intro R h
  obtain ⟨U,uc,⟨V,hv⟩,only⟩ := choose_slice h hc
  let E := (R.image rightSample).filter fun W => mergeSamples U W ∈ R
  have membership (W) : W ∈ E ↔ mergeSamples U W ∈ R :=
    ⟨fun e => (Finset.mem_filter.mp e).2,fun e =>
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,e,merge_right _ _⟩,e⟩⟩
  apply hd.mono (show l ≤ k+l-U.card by omega) E
  refine ⟨⟨V,(membership _).mpr hv⟩,?_,?_⟩
  · intro W hw
    obtain ⟨real,eq⟩ := h.legal _ ((membership _).mp hw)
    rw [join_card] at eq
    exact ⟨(join_real.mp real).2,by omega⟩
  intro W hw
  have mem := (membership _).mp hw
  obtain ⟨x|y,mv⟩ := h.move _ mem
  · exact (only _ mem x mv).elim
  refine ⟨y,fun b e => mv.1 b (merge_inr.mpr e),fun b => ⟨?_,?_⟩⟩
  · have real := (mv.2 b).1
    rw [join_add_r,join_real] at real
    exact real.2
  rintro ⟨z,c⟩ hp
  have he := (mv.2 b).2 _ (merge_inr.mpr hp)
  rwa [swapIn,join_erase_r,join_add_r,← membership] at he

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeSum
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X Y : Type} {H : Set (X → Bool)} {J : Set (Y → Bool)}
variable {k l m : ℕ} {F : Finset (Sample X)} {G : Finset (Sample Y)}
variable {R : Finset (Sample (X ⊕ Y))} {A : Sample X} {B : Sample Y}

def Expanded (H : Set (X → Bool)) (F : Finset (Sample X)) (T : Sample X) :=
  ∃ U ∈ F, ∃ x, Move H F U x ∧ ∃ b, insert (x,b) U = T

lemma Expanded.legal (h : Core H k F) (ex : Expanded H F A) : Legal H (k+1) A := by
  obtain ⟨T,ht,x,mv,b,rfl⟩ := ex
  exact ⟨(mv.2 b).1,by rw [Finset.card_insert_of_notMem (mv.1 b),(h.legal _ ht).2]⟩

lemma Expanded.drop (ex : Expanded H F A) {p : X × Bool} (hp : p ∈ A) :
    A.erase p ∈ F := by
  obtain ⟨U,hu,x,mv,b,rfl⟩ := ex
  rcases Finset.mem_insert.mp hp with e|e
  · subst p; rwa [Finset.erase_insert (mv.1 b)]
  have ne : (x,b) ≠ p := fun eq => mv.1 b (eq.symm ▸ e)
  rw [Finset.erase_insert_of_ne ne]
  exact (mv.2 b).2 p e

theorem Core.product [Fintype X] [Fintype Y] (h : Core H k F) (j : Core J l G) :
    ∃ R, Core (ProductClass H J) (k+l+1) R := by
  let P (U : Sample X) (V : Sample Y) :=
    (U ∈ F ∧ Expanded J G V) ∨ (Expanded H F U ∧ V ∈ G)
  let R := Finset.univ.filter fun T => P (leftSample T) (rightSample T)
  have mem (U V) : mergeSamples U V ∈ R ↔ P U V := by
    simp only [R,Finset.mem_filter,Finset.mem_univ,merge_left,merge_right,true_and]
  obtain ⟨U,hu⟩ := h.nonempty
  obtain ⟨V,hv⟩ := j.nonempty
  obtain ⟨x,mx⟩ := h.move _ hu
  have init : Expanded H F (insert (x,true) U) := ⟨U,hu,x,mx,true,rfl⟩
  have parts (T) (ht : T ∈ R) : ∃ A B, T = mergeSamples A B ∧ P A B :=
    ⟨_,_,(join_parts T).symm,(Finset.mem_filter.mp ht).2⟩
  refine ⟨R,⟨_,(mem _ _).mpr (Or.inr ⟨init,hv⟩)⟩,?_,?_⟩
  · intro T ht
    obtain ⟨A,B,rfl,⟨a,b⟩|⟨a,b⟩⟩ := parts _ ht
    · obtain ⟨ra,ca⟩ := h.legal A a
      obtain ⟨rb,cb⟩ := b.legal j
      exact ⟨join_real.mpr ⟨ra,rb⟩,by rw [join_card,ca,cb]; omega⟩
    obtain ⟨ra,ca⟩ := a.legal h
    obtain ⟨rb,cb⟩ := j.legal B b
    exact ⟨join_real.mpr ⟨ra,rb⟩,by rw [join_card,ca,cb]; omega⟩
  intro T ht
  obtain ⟨A,B,rfl,⟨ha,hb⟩|⟨ha,hb⟩⟩ := parts _ ht
  · obtain ⟨y,mv⟩ := h.move A ha
    refine ⟨Sum.inl y,fun b e => mv.1 b (merge_inl.mp e),fun b => ⟨?_,?_⟩⟩
    · rw [join_add_l,join_real]
      exact ⟨(mv.2 b).1,(hb.legal j).1⟩
    rintro ⟨z|z,c⟩ he
    · rw [swapIn,join_erase_l,join_add_l,mem]
      exact Or.inl ⟨(mv.2 b).2 _ (merge_inl.mp he),hb⟩
    rw [swapIn,join_erase_r,join_add_l,mem]
    exact Or.inr ⟨⟨A,ha,y,mv,b,rfl⟩,hb.drop (merge_inr.mp he)⟩
  obtain ⟨y,mv⟩ := j.move B hb
  refine ⟨Sum.inr y,fun b e => mv.1 b (merge_inr.mp e),fun b => ⟨?_,?_⟩⟩
  · rw [join_add_r,join_real]
    exact ⟨(ha.legal h).1,(mv.2 b).1⟩
  rintro ⟨z|z,c⟩ he
  · rw [swapIn,join_erase_l,join_add_r,mem]
    exact Or.inl ⟨ha.drop (merge_inl.mp he),⟨B,hb,y,mv,b,rfl⟩⟩
  rw [swapIn,join_erase_r,join_add_r,mem]
  exact Or.inr ⟨ha,(mv.2 b).2 _ (merge_inr.mp he)⟩

end SampleCompression.SeedResearch.Exchange
