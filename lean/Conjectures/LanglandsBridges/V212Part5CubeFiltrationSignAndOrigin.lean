import Mathlib


private theorem tot_part : (by
  classical
  exact
    (∀ (I E V : Type) [Fintype I] [LinearOrder I] [Field E]
      [AddCommGroup V] [Module E V],
      let S := Finset I
      let C := S → V
      let L := V →ₗ[E] V
      let sign := fun j : ℕ => (-1 : E)^j
      let pos := fun (s : S) (i : I) => (s.filter (fun j => j < i)).card
      let invn := fun (σ : Equiv.Perm I) (s : S) =>
        ((s.product s).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)).card
      let tot := fun (d : S → L) (e : S → I → L) (x : C) (s : S) =>
        sign s.card • d s (x s) +
          ∑ i ∈ (Finset.univ \ s), sign (pos s i) • e s i (x (insert i s))
      let filt := fun (r : ℕ) (x : C) => ∀ s, r < s.card → x s = 0
      let mapV := fun (σ : Equiv.Perm I) (u : S → L) (x : C) (s : S) =>
        let t := s.image σ.symm
        sign (invn σ t) • u t (x t)
      ∀ (d : S → L) (e : S → I → L),
        (∀ s x, d s (d s x) = 0) →
        (∀ s i, i ∉ s → ∀ x, d s (e s i x) = e s i (d (insert i s) x)) →
        (∀ s i j, i ≠ j → i ∉ s → j ∉ s → ∀ x,
          e s i (e (insert i s) j x) = e s j (e (insert j s) i x)) →
        (∀ x s, tot d e (tot d e x) s = 0) ∧
        (∀ r x, filt r x →
          filt r (tot d e x) ∧ ∀ s, s.card = r →
            tot d e x s = sign r • d s (x s)))) := by
  classical
  intro I E V _ _ _ _ _ S C L sign pos invn tot filt mapV d e hd hde he
  have hinc (s : S) (i j : I) (hi : i ∉ s) (h : i < j) :
      pos (insert i s) j = pos s j + 1 := by
    unfold pos
    rw [Finset.filter_insert,ite_eq_left h,Finset.card_insert_of_notMem (by simp [hi])]
  have hstay (s : S) (i j : I) (h : i < j) :
      pos (insert j s) i = pos s i := by
    unfold pos
    rw [Finset.filter_insert,ite_eq_right h.not_gt]
  have sn (n : ℕ) : sign (n+1) = -sign n := by simp [sign,pow_succ]
  constructor
  · intro x s
    let z := fun i j => sign (pos s i) • sign (pos (insert i s) j) •
      e s i (e (insert i s) j (x (insert j (insert i s))))
    have hneg (i j : I) (hi : i ∉ s) (hj : j ∉ s) (h : i < j) :
        z i j + z j i = 0 := by
      unfold z
      rw [he s i j h.ne hi hj,Finset.insert_comm j i,hinc s i j hi h,hstay s i j h,
        sn,neg_smul,smul_neg,smul_comm (sign (pos s i)),neg_add_cancel]
    have hsum : (∑ i ∈ Finset.univ \ s, ∑ j ∈ Finset.univ \ insert i s, z i j) = 0 := by
      rw [Finset.sum_sigma']
      refine Finset.sum_involution (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨i,j⟩ hij
        simp only [Finset.mem_sigma,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_univ,
          true_and,not_or] at hij
        rcases lt_or_gt_of_ne hij.2.1 with h|h
        · rw [add_comm]; exact hneg j i hij.2.2 hij.1 h
        · exact hneg i j hij.1 hij.2.2 h
      · rintro ⟨i,j⟩ hij _ h
        simp only [Finset.mem_sigma,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_univ,
          true_and,not_or] at hij
        exact hij.2.1 (congrArg Sigma.fst h)
      · rintro ⟨i,j⟩ hij
        simp only [Finset.mem_sigma,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_univ,
          true_and,not_or] at hij ⊢
        exact ⟨hij.2.2,Ne.symm hij.2.1,hij.1⟩
      · intros; rfl
    simp only [tot,map_add,map_smul,map_sum,Finset.smul_sum,hd,smul_zero,zero_add,smul_add,
      Finset.sum_add_distrib]
    rw [hsum,add_zero,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i hi
    have h := (Finset.mem_sdiff.mp hi).2
    rw [hde s i h, Finset.card_insert_of_notMem h, sn, neg_smul, smul_neg,
      smul_comm (sign s.card), add_neg_cancel]
  · intro r x hx
    have hs (s : S) (hs : r ≤ s.card) : tot d e x s = sign s.card • d s (x s) := by
      unfold tot
      rw [Finset.sum_eq_zero,add_zero]
      intro i hi
      have h := (Finset.mem_sdiff.mp hi).2
      rw [hx _ (by rw [Finset.card_insert_of_notMem h]; exact Nat.lt_succ_of_le hs),
        map_zero,smul_zero]
    exact ⟨fun s h => by rw [hs s h.le,hx s h,map_zero,smul_zero],
      fun s h => by rw [hs s h.ge,h]⟩


private theorem homotopy_part : (by
  classical
  exact
    (∀ (I E V : Type) [Fintype I] [LinearOrder I] [Field E]
      [AddCommGroup V] [Module E V],
      let S := Finset I
      let C := S → V
      let L := V →ₗ[E] V
      let sign := fun j : ℕ => (-1 : E)^j
      let pos := fun (s : S) (i : I) => (s.filter (fun j => j < i)).card
      let invn := fun (σ : Equiv.Perm I) (s : S) =>
        ((s.product s).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)).card
      let tot := fun (d : S → L) (e : S → I → L) (x : C) (s : S) =>
        sign s.card • d s (x s) +
          ∑ i ∈ (Finset.univ \ s), sign (pos s i) • e s i (x (insert i s))
      let filt := fun (r : ℕ) (x : C) => ∀ s, r < s.card → x s = 0
      let mapV := fun (σ : Equiv.Perm I) (u : S → L) (x : C) (s : S) =>
        let t := s.image σ.symm
        sign (invn σ t) • u t (x t)
      ∀ (d : S → L) (e : S → I → L),
        (∀ s x, d s (d s x) = 0) →
        (∀ s i, i ∉ s → ∀ x, d s (e s i x) = e s i (d (insert i s) x)) →
        (∀ s i j, i ≠ j → i ∉ s → j ∉ s → ∀ x,
          e s i (e (insert i s) j x) = e s j (e (insert j s) i x)) →
        (∀ (j : I),
          (∀ s, j ∉ s → d (insert j s) = d s ∧ e s j = LinearMap.id ∧
            ∀ i, i ≠ j → i ∉ s → e (insert j s) i = e s i) →
          let h := fun (x : C) (s : S) =>
            if j ∈ s then sign (pos s j) • x (s.erase j) else 0
          ∀ x s, h (tot d e x) s + tot d e (h x) s = x s))) := by
  classical
  intro I E V _ _ _ _ _ S C L sign pos invn tot filt mapV d e _ _ _ j hj h x s
  have succ (m) : sign (m+1) = -sign m := by simp [sign, pow_succ]
  have twice (m) (v : V) : sign m • sign m • v = v := by
    rw [smul_smul]
    simp [sign, ← mul_pow]
  have ins (t : S) (i k : I) (hi : i ∉ t) :
      pos (insert i t) k = if i < k then pos t k + 1 else pos t k := by
    unfold pos
    rw [Finset.filter_insert]
    split
    · exact Finset.card_insert_of_notMem fun hm => hi (Finset.mem_filter.mp hm).1
    · rfl
  have hstep (y : C) (t : S) (ht : j ∉ t) :
      h y (insert j t) = sign (pos t j) • y t := by
    unfold h
    rw [ite_eq_left (Finset.mem_insert_self _ _), ins t j j ht, ite_eq_right (lt_irrefl _),
      Finset.erase_insert ht]
  by_cases hs : j ∈ s
  · obtain ⟨t, ht, rfl⟩ : ∃ t : S, j ∉ t ∧ insert j t = s :=
      ⟨s.erase j, Finset.notMem_erase _ _, Finset.insert_erase hs⟩
    let U := Finset.univ \ insert j t
    have hu : Finset.univ \ t = insert j U := by
      ext i
      by_cases h : i = j <;> simp [U, h, ht]
    have hnot : j ∉ U := by simp [U]
    have hsum :
        (∑ i ∈ U, sign (pos (insert j t) i) • e (insert j t) i (h x (insert i (insert j t)))) =
        -(sign (pos t j) • ∑ i ∈ U, sign (pos t i) • e t i (x (insert i t))) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hu' := (Finset.mem_sdiff.mp hi).2
      have hne : i ≠ j := fun he => hu' (Finset.mem_insert.mpr (.inl he))
      have hit : i ∉ t := fun he => hu' (Finset.mem_insert.mpr (.inr he))
      rw [Finset.insert_comm, hstep x (insert i t) (fun hm => (Finset.mem_insert.mp hm).elim hne.symm ht), (hj t ht).2.2 i hne hit,
        map_smul, ins t j i ht, ins t i j hit]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt, succ, neg_smul,
          smul_neg, smul_comm]
      · rw [ite_eq_left hgt, ite_eq_right (not_lt.mpr hgt.le), succ, neg_smul, smul_comm]
    rw [hstep _ t ht]
    unfold tot
    rw [hu, Finset.sum_insert hnot, (hj t ht).2.1, LinearMap.id_apply, smul_add, smul_add,
      twice, Finset.card_insert_of_notMem ht, succ, (hj t ht).1, hstep x t ht, map_smul,
      neg_smul]
    rw [hsum, smul_comm (sign t.card) (sign (pos t j))]
    abel
  · have hz : h x s = 0 := ite_eq_right hs
    rw [show h (tot d e x) s = 0 from ite_eq_right hs, zero_add]
    unfold tot
    rw [hz, map_zero, smul_zero, zero_add, Finset.sum_eq_single j]
    · rw [(hj s hs).2.1, LinearMap.id_apply, hstep x s hs, twice]
    · intro i _ hne
      have hi : h x (insert i s) = 0 := by
        unfold h
        exact ite_eq_right (fun hm => (Finset.mem_insert.mp hm).elim hne.symm hs)
      rw [hi, map_zero, smul_zero]
    · simp [hs]


open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated in
private theorem cat_part : (∀ (C D A : Type) [CategoryTheory.Category.{0} C]
      [CategoryTheory.Category.{0} D] [CategoryTheory.Category.{0} A]
      [CategoryTheory.Limits.HasZeroObject D] [CategoryTheory.Preadditive D]
      [CategoryTheory.HasShift D ℤ]
      [∀ i : ℤ, CategoryTheory.Functor.Additive (CategoryTheory.shiftFunctor D i)]
      [CategoryTheory.Pretriangulated D]
      (n : ℕ) (Y : CategoryTheory.Functor C D)
      (R : Fin (n+1) → CategoryTheory.Functor C C)
      (J B B' : Fin n → CategoryTheory.Functor C C)
      (p : ∀ i : Fin n, Quiver.Hom (R i.castSucc) (J i))
      (q : ∀ i : Fin n, Quiver.Hom (R i.succ) (J i)),
      let zero := fun X : D => CategoryTheory.CategoryStruct.id X = 0
      let cone := fun {L M N : D} (f : Quiver.Hom L M) (g : Quiver.Hom M N)
        (h : Quiver.Hom N ((CategoryTheory.shiftFunctor D (1 : ℤ)).obj L)) =>
        CategoryTheory.Pretriangulated.Triangle.mk f g h ∈
          CategoryTheory.Pretriangulated.distinguishedTriangles (C := D)
      (∀ i M, zero (Y.obj ((B i).obj M)) ∧ zero (Y.obj ((B' i).obj M))) →
      (∀ i M,
        ∃ (g : Quiver.Hom (Y.obj ((J i).obj M)) (Y.obj ((B i).obj M))), ∃ h,
          cone (Y.map ((p i).app M)) g h) →
      (∀ i M,
        ∃ (g : Quiver.Hom (Y.obj ((J i).obj M)) (Y.obj ((B' i).obj M))), ∃ h,
          cone (Y.map ((q i).app M)) g h) →
      Nonempty (CategoryTheory.Iso ((R 0).comp Y) ((R (Fin.last n)).comp Y)) ∧
      ∀ (S H S' H' : CategoryTheory.Functor C A)
        (a : CategoryTheory.Iso S S') (b : CategoryTheory.Iso H H')
        (sp : Quiver.Hom S H),
        ∃! t : Quiver.Hom S' H', ∀ M,
          CategoryTheory.CategoryStruct.comp (a.hom.app M) (t.app M) =
          CategoryTheory.CategoryStruct.comp (sp.app M) (b.hom.app M)) := by
  intro C D A _ _ _ _ _ _ _ _ n Y R J B B' p q zero cone hz hp hq
  have step (i : Fin n) : (R i.castSucc) ⋙ Y ≅ (R i.succ) ⋙ Y := by
    have hl (M : C) : IsIso (Y.map ((p i).app M)) := by
      obtain ⟨g,h,hd⟩ := hp i M
      exact (Triangle.isZero₃_iff_isIso₁ _ hd).mp ((IsZero.iff_id_eq_zero _).mpr (hz i M).1)
    have hr (M : C) : IsIso (Y.map ((q i).app M)) := by
      obtain ⟨g,h,hd⟩ := hq i M
      exact (Triangle.isZero₃_iff_isIso₁ _ hd).mp ((IsZero.iff_id_eq_zero _).mpr (hz i M).2)
    have hpl : IsIso (CategoryTheory.Functor.whiskerRight (p i) Y) := by
      exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ hl
    have hqr : IsIso (CategoryTheory.Functor.whiskerRight (q i) Y) := by
      exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ hr
    exact asIso (CategoryTheory.Functor.whiskerRight (p i) Y) ≪≫ (asIso (CategoryTheory.Functor.whiskerRight (q i) Y)).symm
  constructor
  · have chain (i : Fin (n+1)) : Nonempty (R 0 ⋙ Y ≅ R i ⋙ Y) := by
      induction i using Fin.induction with
      | zero => exact ⟨Iso.refl _⟩
      | succ i ih =>
        obtain ⟨e⟩ := ih
        exact ⟨e ≪≫ step i⟩
    exact chain _
  · intro S H S' H' a b sp
    refine ⟨a.inv ≫ sp ≫ b.hom, ?_, ?_⟩
    · intro M
      simp
    · intro t ht
      apply NatTrans.ext
      funext M
      apply (cancel_epi (a.hom.app M)).mp
      rw [ht]
      simp

private theorem perm_part : (by
  classical
  exact
    (∀ (I E V : Type) [Fintype I] [LinearOrder I] [Field E]
      [AddCommGroup V] [Module E V],
      let S := Finset I
      let C := S → V
      let L := V →ₗ[E] V
      let sign := fun j : ℕ => (-1 : E)^j
      let pos := fun (s : S) (i : I) => (s.filter (fun j => j < i)).card
      let invn := fun (σ : Equiv.Perm I) (s : S) =>
        ((s.product s).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)).card
      let tot := fun (d : S → L) (e : S → I → L) (x : C) (s : S) =>
        sign s.card • d s (x s) +
          ∑ i ∈ (Finset.univ \ s), sign (pos s i) • e s i (x (insert i s))
      let filt := fun (r : ℕ) (x : C) => ∀ s, r < s.card → x s = 0
      let mapV := fun (σ : Equiv.Perm I) (u : S → L) (x : C) (s : S) =>
        let t := s.image σ.symm
        sign (invn σ t) • u t (x t)
      ∀ (d : S → L) (e : S → I → L),
        (∀ s x, d s (d s x) = 0) →
        (∀ s i, i ∉ s → ∀ x, d s (e s i x) = e s i (d (insert i s) x)) →
        (∀ s i j, i ≠ j → i ∉ s → j ∉ s → ∀ x,
          e s i (e (insert i s) j x) = e s j (e (insert j s) i x)) →
        (∀ (σ : Equiv.Perm I) (u d' : S → L) (e' : S → I → L),
          (∀ s x, u s (d s x) = d' (s.image σ) (u s x)) →
          (∀ s i, i ∉ s → ∀ x,
            u s (e s i x) = e' (s.image σ) (σ i) (u (insert i s) x)) →
          (∀ x, tot d' e' (mapV σ u x) = mapV σ u (tot d e x)) ∧
          (∀ x s, mapV σ u x (s.image σ) = sign (invn σ s) • u s (x s)) ∧
          (∀ x s, s.image σ = s →
            mapV σ u x s = sign (invn σ s) • u s (x s)) ∧
          (∀ r x, filt r x → filt r (mapV σ u x)) ∧
          ((∀ s, Function.Bijective (u s)) → Function.Bijective (mapV σ u))) ∧
        (∀ (σ τ : Equiv.Perm I) (u v : S → L) (x : C),
          mapV τ v (mapV σ u x) =
            mapV (σ.trans τ) (fun s => (v (s.image σ)).comp (u s)) x) ∧
        ∀ (U W : Type) [AddCommGroup U] [Module E U] [AddCommGroup W] [Module E W]
          (f : S → U →ₗ[E] V) (g : S → V →ₗ[E] W),
          (∀ s, LinearMap.range (f s) = LinearMap.ker (g s)) →
          (∀ s, Function.Injective (f s)) →
          (∀ s, Function.Surjective (g s)) →
          Function.Injective (fun x : S → U => fun s => f s (x s)) ∧
          Function.Surjective (fun x : C => fun s => g s (x s)) ∧
          ∀ x : C, ((∀ s, g s (x s) = 0) ↔ ∃ y : (S → U), ∀ s, f s (y s) = x s))) := by
  classical
  intro I E V _ _ _ _ _ S C L sign pos invn tot filt mapV d e hd he hc
  let ε (σ : Equiv.Perm I) (s : S) := sign (invn σ s)
  let δ (s : S) (i : I) := sign (pos s i)
  have ds (s : S) (i : I) : δ s i * δ s i = 1 := by
    unfold δ sign
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have es (σ : Equiv.Perm I) (s : S) : ε σ s * ε σ s = 1 := by
    unfold ε sign
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have ins (σ : Equiv.Perm I) (s : S) (i : I) (hi : i ∉ s) :
      ε σ (insert i s) = ε σ s * (δ s i * δ (s.image σ) (σ i)) := by
    let F (j l : I) : E := if j < l ∧ σ l < σ j then -1 else 1
    have ep (u : S) : ε σ u = ∏ j ∈ u, ∏ l ∈ u, F j l := by
      unfold ε sign invn
      rw [← Finset.prod_const, Finset.prod_filter]
      exact Finset.prod_product u u (fun q => F q.1 q.2)
    have dp (u : S) (j : I) : δ u j = ∏ l ∈ u, if l < j then (-1:E) else 1 := by
      unfold δ sign pos
      rw [← Finset.prod_const, Finset.prod_filter]
    rw [ep,ep,dp,dp,Finset.prod_image σ.injective.injOn,Finset.prod_insert hi]
    simp only [Finset.prod_insert hi,Finset.prod_mul_distrib]
    have fii : F i i = 1 := by simp [F]
    have h (j : I) (hj : j ∈ s) :
        F i j * F j i = (if j < i then (-1:E) else 1) *
          (if σ j < σ i then (-1:E) else 1) := by
      have hji : j ≠ i := by rintro rfl; contradiction
      rcases lt_or_gt_of_ne hji with h1|h1 <;>
        rcases lt_or_gt_of_ne (σ.injective.ne hji) with h2|h2 <;>
        simp [F,h1,h2,not_lt.mpr h1.le,not_lt.mpr h2.le]
    rw [fii,one_mul,← mul_assoc,← Finset.prod_mul_distrib,
      Finset.prod_congr rfl h, Finset.prod_mul_distrib]
    ac_rfl
  have comp (σ τ : Equiv.Perm I) (s : S) :
      ε (σ.trans τ) s = ε τ (s.image σ) * ε σ s := by
    induction s using Finset.induction_on with
    | empty => simp [ε,sign,invn]
    | @insert i s hi ih =>
      have hn : σ i ∉ s.image σ := by simpa using hi
      rw [ins _ _ _ hi,Finset.image_insert,ins τ _ _ hn,ins σ _ _ hi,ih,
        Finset.image_image]
      change ε τ (s.image σ) * ε σ s * (δ s i * δ (s.image (τ ∘ σ)) (τ (σ i))) = _
      symm
      calc
        _ = δ (s.image σ) (σ i) * δ (s.image σ) (σ i) *
            (ε τ (s.image σ) * ε σ s * (δ s i * δ (s.image (τ ∘ σ)) (τ (σ i)))) := by ac_rfl
        _ = _ := by rw [ds,one_mul]
  have img (σ : Equiv.Perm I) (u : S → L) (x : C) (s : S) :
      mapV σ u x (s.image σ) = ε σ s • u s (x s) := by
    simp [mapV,Finset.image_image,ε,Function.comp_def]
  have onto (σ : Equiv.Perm I) (s : S) : ∃ t : S, t.image σ = s :=
    ⟨s.image σ.symm,by simp [Finset.image_image,Function.comp_def]⟩
  refine ⟨?_,?_,?_⟩
  · intro σ u d' e' h₁ h₂
    refine ⟨?_, img σ u, ?_, ?_, ?_⟩
    · intro x
      funext t
      obtain ⟨s,rfl⟩ := onto σ t
      rw [img]
      have ic : Finset.univ \ (s.image σ) = (Finset.univ \ s).image σ := by
        rw [Finset.image_sdiff _ _ σ.injective,Finset.image_univ_of_surjective σ.surjective]
      simp only [tot, img, Finset.card_image_of_injective _ σ.injective,
        map_add,map_sum,map_smul,smul_add,Finset.smul_sum,h₁,ic,Finset.sum_image σ.injective.injOn]
      congr 1
      · rw [smul_comm]
      apply Finset.sum_congr rfl
      intro i hi
      have hn := (Finset.mem_sdiff.mp hi).2
      rw [← Finset.image_insert,img,map_smul,h₂ _ _ hn,smul_smul,smul_smul]
      congr 1
      change δ (s.image σ) (σ i) * ε σ (insert i s) = ε σ s * δ s i
      rw [ins σ s i hn]
      calc
        _ = ε σ s * δ s i * (δ (s.image σ) (σ i) * δ (s.image σ) (σ i)) := by ac_rfl
        _ = _ := by rw [ds,mul_one]
    · intro x s hs
      have h := img σ u x s
      rw [hs] at h
      exact h
    · intro r x hx t ht
      obtain ⟨s,rfl⟩ := onto σ t
      rw [Finset.card_image_of_injective _ σ.injective] at ht
      rw [img,hx s ht,map_zero,smul_zero]
    · intro hu
      constructor
      · intro x y heq
        funext s
        apply (hu s).1
        have h := congrFun heq (s.image σ)
        rw [img,img] at h
        simpa only [smul_smul,es,one_smul] using congrArg (fun v : V => ε σ s • v) h
      · intro y
        choose x hx using fun s => (hu s).2 (ε σ s • y (s.image σ))
        refine ⟨x,?_⟩
        funext t
        obtain ⟨s,rfl⟩ := onto σ t
        rw [img,hx,smul_smul,es,one_smul]
  · intro σ τ u v x
    funext t
    obtain ⟨s,rfl⟩ := onto (σ.trans τ) t
    refine Eq.trans ?_ (img (σ.trans τ) (fun s => (v (s.image σ)).comp (u s)) x s).symm
    rw [comp,show s.image (σ.trans τ) = (s.image σ).image τ by
      rw [Finset.image_image]; rfl,img,img,map_smul,smul_smul,LinearMap.comp_apply]
  · intro U W _ _ _ _ f g hfg hf hg
    refine ⟨fun x y h => funext (fun s => hf s (congrFun h s)),?_,?_⟩
    · intro y
      choose x hx using fun s => hg s (y s)
      exact ⟨x,funext hx⟩
    · intro x
      simp only [← LinearMap.mem_ker,← hfg,LinearMap.mem_range]
      exact Classical.skolem


theorem Conjectures.LanglandsBridges.V212Part5CubeFiltrationSignAndOrigin : (by
  classical
  exact
    (∀ (I E V : Type) [Fintype I] [LinearOrder I] [Field E]
      [AddCommGroup V] [Module E V],
      let S := Finset I
      let C := S → V
      let L := V →ₗ[E] V
      let sign := fun j : ℕ => (-1 : E)^j
      let pos := fun (s : S) (i : I) => (s.filter (fun j => j < i)).card
      let invn := fun (σ : Equiv.Perm I) (s : S) =>
        ((s.product s).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)).card
      let tot := fun (d : S → L) (e : S → I → L) (x : C) (s : S) =>
        sign s.card • d s (x s) +
          ∑ i ∈ (Finset.univ \ s), sign (pos s i) • e s i (x (insert i s))
      let filt := fun (r : ℕ) (x : C) => ∀ s, r < s.card → x s = 0
      let mapV := fun (σ : Equiv.Perm I) (u : S → L) (x : C) (s : S) =>
        let t := s.image σ.symm
        sign (invn σ t) • u t (x t)
      ∀ (d : S → L) (e : S → I → L),
        (∀ s x, d s (d s x) = 0) →
        (∀ s i, i ∉ s → ∀ x, d s (e s i x) = e s i (d (insert i s) x)) →
        (∀ s i j, i ≠ j → i ∉ s → j ∉ s → ∀ x,
          e s i (e (insert i s) j x) = e s j (e (insert j s) i x)) →
        (∀ x s, tot d e (tot d e x) s = 0) ∧
        (∀ r x, filt r x →
          filt r (tot d e x) ∧ ∀ s, s.card = r →
            tot d e x s = sign r • d s (x s)) ∧
        (∀ (j : I),
          (∀ s, j ∉ s → d (insert j s) = d s ∧ e s j = LinearMap.id ∧
            ∀ i, i ≠ j → i ∉ s → e (insert j s) i = e s i) →
          let h := fun (x : C) (s : S) =>
            if j ∈ s then sign (pos s j) • x (s.erase j) else 0
          ∀ x s, h (tot d e x) s + tot d e (h x) s = x s) ∧
        (∀ (σ : Equiv.Perm I) (u d' : S → L) (e' : S → I → L),
          (∀ s x, u s (d s x) = d' (s.image σ) (u s x)) →
          (∀ s i, i ∉ s → ∀ x,
            u s (e s i x) = e' (s.image σ) (σ i) (u (insert i s) x)) →
          (∀ x, tot d' e' (mapV σ u x) = mapV σ u (tot d e x)) ∧
          (∀ x s, mapV σ u x (s.image σ) = sign (invn σ s) • u s (x s)) ∧
          (∀ x s, s.image σ = s →
            mapV σ u x s = sign (invn σ s) • u s (x s)) ∧
          (∀ r x, filt r x → filt r (mapV σ u x)) ∧
          ((∀ s, Function.Bijective (u s)) → Function.Bijective (mapV σ u))) ∧
        (∀ (σ τ : Equiv.Perm I) (u v : S → L) (x : C),
          mapV τ v (mapV σ u x) =
            mapV (σ.trans τ) (fun s => (v (s.image σ)).comp (u s)) x) ∧
        ∀ (U W : Type) [AddCommGroup U] [Module E U] [AddCommGroup W] [Module E W]
          (f : S → U →ₗ[E] V) (g : S → V →ₗ[E] W),
          (∀ s, LinearMap.range (f s) = LinearMap.ker (g s)) →
          (∀ s, Function.Injective (f s)) →
          (∀ s, Function.Surjective (g s)) →
          Function.Injective (fun x : S → U => fun s => f s (x s)) ∧
          Function.Surjective (fun x : C => fun s => g s (x s)) ∧
          ∀ x : C, ((∀ s, g s (x s) = 0) ↔ ∃ y : (S → U), ∀ s, f s (y s) = x s)) ∧
    ∀ (C D A : Type) [CategoryTheory.Category.{0} C]
      [CategoryTheory.Category.{0} D] [CategoryTheory.Category.{0} A]
      [CategoryTheory.Limits.HasZeroObject D] [CategoryTheory.Preadditive D]
      [CategoryTheory.HasShift D ℤ]
      [∀ i : ℤ, CategoryTheory.Functor.Additive (CategoryTheory.shiftFunctor D i)]
      [CategoryTheory.Pretriangulated D]
      (n : ℕ) (Y : CategoryTheory.Functor C D)
      (R : Fin (n+1) → CategoryTheory.Functor C C)
      (J B B' : Fin n → CategoryTheory.Functor C C)
      (p : ∀ i : Fin n, Quiver.Hom (R i.castSucc) (J i))
      (q : ∀ i : Fin n, Quiver.Hom (R i.succ) (J i)),
      let zero := fun X : D => CategoryTheory.CategoryStruct.id X = 0
      let cone := fun {L M N : D} (f : Quiver.Hom L M) (g : Quiver.Hom M N)
        (h : Quiver.Hom N ((CategoryTheory.shiftFunctor D (1 : ℤ)).obj L)) =>
        CategoryTheory.Pretriangulated.Triangle.mk f g h ∈
          CategoryTheory.Pretriangulated.distinguishedTriangles (C := D)
      (∀ i M, zero (Y.obj ((B i).obj M)) ∧ zero (Y.obj ((B' i).obj M))) →
      (∀ i M,
        ∃ (g : Quiver.Hom (Y.obj ((J i).obj M)) (Y.obj ((B i).obj M))), ∃ h,
          cone (Y.map ((p i).app M)) g h) →
      (∀ i M,
        ∃ (g : Quiver.Hom (Y.obj ((J i).obj M)) (Y.obj ((B' i).obj M))), ∃ h,
          cone (Y.map ((q i).app M)) g h) →
      Nonempty (CategoryTheory.Iso ((R 0).comp Y) ((R (Fin.last n)).comp Y)) ∧
      ∀ (S H S' H' : CategoryTheory.Functor C A)
        (a : CategoryTheory.Iso S S') (b : CategoryTheory.Iso H H')
        (sp : Quiver.Hom S H),
        ∃! t : Quiver.Hom S' H', ∀ M,
          CategoryTheory.CategoryStruct.comp (a.hom.app M) (t.app M) =
          CategoryTheory.CategoryStruct.comp (sp.app M) (b.hom.app M)) := by
  refine ⟨?_,cat_part⟩
  intro I E V _ _ _ _ _ S C L sign pos invn tot filt mapV d e hd he hc
  obtain ⟨sqr,filted⟩ := tot_part I E V d e hd he hc
  exact ⟨sqr, filted, homotopy_part I E V d e hd he hc, perm_part I E V d e hd he hc⟩
