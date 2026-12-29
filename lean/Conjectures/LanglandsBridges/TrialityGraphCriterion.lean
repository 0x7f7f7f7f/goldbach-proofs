import Mathlib

private theorem tgLoops {V E G : Type} [Group G] (s t : E → V) (root : V)
    (T : Finset E) (con : ∀ P : V → Prop, P root → (∀ e ∈ T, P (s e) ↔ P (t e)) → ∀ v, P v)
    (d : E → G) (p : V → G) (hr : p root = 1) (hp : ∀ e ∈ T, p (t e) = d e * p (s e))
    (f : {e // e ∉ T} → G) (hf : ∀ e : {e // e ∉ T}, p (t e) * f e = d e * p (s e))
    (step : V × G → V × G → Prop)
    (hs : ∀ x y, step x y ↔
        ∃ e : E, (x.1 = s e ∧ y.1 = t e ∧ y.2 = d e * x.2) ∨
          (x.1 = t e ∧ y.1 = s e ∧ y.2 = (d e)⁻¹ * x.2)) :
    ∀ z, Relation.ReflTransGen step (root, 1) (root, z) ↔ z ∈ Subgroup.closure (Set.range f) := by
  classical
  let H := Subgroup.closure (Set.range f)
  let R := fun v g => Relation.ReflTransGen step (root, 1) (v, g)
  have edge (e : E) (z : G) : R (s e) z ↔ R (t e) (d e * z) := by
    constructor
    · intro h
      exact Relation.ReflTransGen.tail h ((hs _ _).mpr ⟨e, Or.inl ⟨rfl, rfl, rfl⟩⟩)
    · intro h
      exact Relation.ReflTransGen.tail h ((hs _ _).mpr ⟨e, Or.inr ⟨rfl, rfl, (inv_mul_cancel_left _ _).symm⟩⟩)
  have travel (z : G) (v : V) : R root z ↔ R v (p v * z) := by
    apply con (fun u => R root z ↔ R u (p u * z))
    · simp only [hr, one_mul, iff_self]
    · intro e he
      rw [hp e he, mul_assoc, ← edge]
  have moves (g : G) (hg : g ∈ H) : ∀ z, R root z ↔ R root (g * z) := by
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨e, rfl⟩ := hx
      intro z
      exact (travel z (s e)).trans ((edge e _).trans (by
        rw [← mul_assoc, ← hf e, mul_assoc]
        exact (travel _ _).symm))
    | one => simp
    | mul x y _ _ ix iy =>
      intro z
      rw [mul_assoc]
      exact (iy z).trans (ix _)
    | inv x _ ix =>
      intro z
      simpa using (ix (x⁻¹ * z)).symm
  have lab (e : E) : (p (t e))⁻¹ * (d e * p (s e)) ∈ H := by
    by_cases h : e ∈ T
    · rw [← hp e h, inv_mul_cancel]
      exact H.one_mem
    · have h1 := hf ⟨e,h⟩
      change p (t e) * f ⟨e,h⟩ = d e * p (s e) at h1
      rw [← h1, inv_mul_cancel_left]
      exact Subgroup.subset_closure (Set.mem_range_self _)
  have invt (x : V × G) (hx : Relation.ReflTransGen step (root, 1) x) :
      (p x.1)⁻¹ * x.2 ∈ H := by
    induction hx with
    | refl => simpa [hr] using H.one_mem
    | @tail x y _ hxy ih =>
      obtain ⟨e, h | h⟩ := (hs x y).mp hxy
      · rw [h.1] at ih
        rw [h.2.1, h.2.2]
        have hm := H.mul_mem (lab e) ih
        simpa only [mul_assoc, mul_inv_cancel_left] using hm
      · rw [h.1] at ih
        rw [h.2.1, h.2.2]
        have hm := H.mul_mem (H.inv_mem (lab e)) ih
        simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using hm
  intro z
  constructor
  · intro hz
    simpa [hr] using invt _ hz
  · intro hz
    have ho : R root 1 := Relation.ReflTransGen.refl
    have h := (moves z hz 1).mp ho
    rw [mul_one] at h
    exact h



set_option maxHeartbeats 400000 in
theorem tgTree {V E : Type} [Fintype V] [Fintype E] (s t : E → V) (root : V)
    (hc : ∀ P : V → Prop, P root → (∀ e, P (s e) ↔ P (t e)) → ∀ v, P v) :
    ∃ T : Finset E, T.card + 1 = Fintype.card V ∧
      (∀ P : V → Prop, P root → (∀ e ∈ T, P (s e) ↔ P (t e)) → ∀ v, P v) ∧
      ∀ (G : Type) [Group G] (d : E → G), ∃ p : V → G, p root = 1 ∧
        ∀ e ∈ T, p (t e) = d e * p (s e) := by
  classical
  let good := fun U : Finset V => root ∈ U ∧ ∃ T : Finset E, T.card + 1 = U.card ∧
    (∀ e ∈ T, s e ∈ U ∧ t e ∈ U) ∧
    (∀ P : V → Prop, P root → (∀ e ∈ T, P (s e) ↔ P (t e)) → ∀ v ∈ U, P v) ∧
    ∀ (G : Type) [Group G] (d : E → G), ∃ p : V → G, p root = 1 ∧
      ∀ e ∈ T, p (t e) = d e * p (s e)
  have h0 : good {root} := by
    refine ⟨by simp, ∅, by simp, by simp, ?_, ?_⟩
    · intro P hP _ v hv
      simpa [Finset.mem_singleton.mp hv] using hP
    · intro G _ _
      exact ⟨fun _ => 1, rfl, by simp⟩
  obtain ⟨U, hU, hmax⟩ := (Finset.univ.filter good).exists_max_image Finset.card
    ⟨{root}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  obtain ⟨hr, T, hT, hends, hconn, hpot⟩ := (Finset.mem_filter.mp hU).2
  have grow (e : E) (v : V) (hv : v ∉ U)
      (he : (v = t e ∧ s e ∈ U) ∨ (v = s e ∧ t e ∈ U)) : False := by
    have heT : e ∉ T := by
      intro h
      rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hv (hends e h).2
      · exact hv (hends e h).1
    have hnew : good (insert v U) := by
      refine ⟨Finset.mem_insert_of_mem hr, insert e T, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem heT, Finset.card_insert_of_notMem hv, hT]
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · rcases he with ⟨rfl, hs⟩ | ⟨rfl, ht⟩
          · exact ⟨Finset.mem_insert_of_mem hs, Finset.mem_insert_self _ _⟩
          · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ht⟩
        · exact ⟨Finset.mem_insert_of_mem (hends a ha).1, Finset.mem_insert_of_mem (hends a ha).2⟩
      · intro P hP hstep x hx
        have hu := hconn P hP (fun a ha => hstep a (Finset.mem_insert_of_mem ha))
        rcases Finset.mem_insert.mp hx with rfl | hx
        · have hed := hstep e (Finset.mem_insert_self _ _)
          rcases he with ⟨rfl, hs⟩ | ⟨rfl, ht⟩
          · exact hed.mp (hu _ hs)
          · exact hed.mpr (hu _ ht)
        · exact hu x hx
      · intro G _ d
        obtain ⟨p, hp, hp'⟩ := hpot G d
        refine ⟨fun x => if x ∈ U then p x else
          if s e ∈ U then d e * p (s e) else (d e)⁻¹ * p (t e), by simp [hr, hp], ?_⟩
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · rcases he with ⟨rfl, hs⟩ | ⟨rfl, ht⟩
          · simp [hs, hv]
          · simp [ht, hv]
        · simp only [if_pos (hends a ha).1, if_pos (hends a ha).2, hp' a ha]
    have hn := hmax (insert v U) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew⟩)
    rw [Finset.card_insert_of_notMem hv] at hn
    exact (Nat.not_succ_le_self _) hn
  have hall : ∀ v, v ∈ U := by
    apply hc _ hr
    intro e
    exact ⟨fun hs => by_contra fun ht => grow e _ ht (.inl ⟨rfl, hs⟩),
      fun ht => by_contra fun hs => grow e _ hs (.inr ⟨rfl, ht⟩)⟩
  refine ⟨T, ?_, fun P hp he v => hconn P hp he v (hall v), hpot⟩
  rw [hT, Finset.eq_univ_of_forall hall, Finset.card_univ]



theorem tgGroupSix (Δ : Subgroup (Equiv.Perm (Fin 3))) (D : Subgroup Δ)
    (h6 : Nat.card D = 6) : ¬ IsCyclic D := by
  intro hc
  have hperm : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    rfl
  have hΔ : Δ = ⊤ :=
    Δ.eq_top_of_le_card (by rw [hperm, ← h6]; exact D.card_le_card_group)
  have hD : D = ⊤ := by
    apply D.eq_top_of_le_card
    have hh := Δ.card_le_card_group
    omega
  let f : D →* Equiv.Perm (Fin 3) := Δ.subtype.comp D.subtype
  have hsur : Function.Surjective f := by
    intro g
    have hg : g ∈ Δ := by rw [hΔ]; exact Subgroup.mem_top _
    have hd : (⟨g, hg⟩ : Δ) ∈ D := by rw [hD]; exact Subgroup.mem_top _
    exact ⟨⟨⟨g, hg⟩, hd⟩, rfl⟩
  haveI : IsCyclic (Equiv.Perm (Fin 3)) := isCyclic_of_surjective f hsur
  letI : CommGroup (Equiv.Perm (Fin 3)) := IsCyclic.commGroup
  have heq := mul_comm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
  have heq' := DFunLike.congr_fun heq (0 : Fin 3)
  exact (by decide : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 0 ≠
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 0) heq'

theorem tgGroup (Δ : Subgroup (Equiv.Perm (Fin 3))) (D : Subgroup Δ) (I : Type) [Fintype I] :
    (∃ f : I → Δ, Subgroup.closure (Set.range f) = D) ↔
    (if Nat.card D = 1 then 0 else if Nat.card D = 6 then 2 else 1) ≤ Fintype.card I := by
  classical
  by_cases h1 : Nat.card D = 1
  · rw [if_pos h1, D.eq_bot_of_card_eq h1]
    exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨fun _ => 1,
      Subgroup.closure_eq_bot_iff.mpr Set.range_const_subset⟩⟩
  rw [if_neg h1]
  constructor
  · rintro ⟨f, hf⟩
    have hpos : 0 < Fintype.card I := by
      by_contra! h
      haveI : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
      rw [Set.range_eq_empty, Subgroup.closure_empty] at hf
      exact h1 (D.eq_bot_iff_card.mp hf.symm)
    split
    next h6 =>
      by_contra! h
      obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp (show Fintype.card I = 1 by omega)
      haveI : Nonempty I := ⟨i⟩
      have hr : Set.range f = {f i} := Set.range_eq_singleton (fun j => congrArg f (hi j))
      rw [hr, ← Subgroup.zpowers_eq_closure] at hf
      exact tgGroupSix Δ D h6 (D.isCyclic_iff_exists_zpowers_eq.mpr ⟨_, hf⟩)
    next => omega
  intro hc
  by_cases h6 : Nat.card D = 6
  · rw [if_pos h6] at hc
    obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hc
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := D) 2 (by rw [h6]; decide)
    obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := D) 3 (by rw [h6]; decide)
    let f : I → Δ := fun k => if k = i then a.val else b.val
    let H := Subgroup.closure (Set.range f)
    have hle : H ≤ D := by
      apply (Subgroup.closure_le D).mpr
      rintro _ ⟨k, rfl⟩
      dsimp [f]
      split
      · exact a.property
      · exact b.property
    have ha' : a.val ∈ H := Subgroup.subset_closure ⟨i, by simp [f]⟩
    have hb' : b.val ∈ H := Subgroup.subset_closure ⟨j, by simp [f, hij.symm]⟩
    have h2 := H.orderOf_dvd_natCard ha'
    have h3 := H.orderOf_dvd_natCard hb'
    rw [Subgroup.orderOf_coe, ha] at h2
    rw [Subgroup.orderOf_coe, hb] at h3
    have hp : 0 < Nat.card H := Nat.card_pos
    exact ⟨f, Subgroup.eq_of_le_of_card_ge hle (show Nat.card D ≤ Nat.card H by omega)⟩
  rw [if_neg h6] at hc
  haveI : Nonempty I := Fintype.card_pos_iff.mp hc
  have hd : Nat.card D ∣ 6 := by
    have hp : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
    rw [← hp]
    exact D.card_subgroup_dvd_card.trans Δ.card_subgroup_dvd_card
  have hp : (Nat.card D).Prime := by
    have hle := Nat.le_of_dvd (show 0 < 6 by decide) hd
    have hpr : ∀ n : Fin 7, n.val ∣ 6 → n.val ≠ 1 → n.val ≠ 6 → n.val.Prime := by decide
    exact hpr ⟨Nat.card D, by omega⟩ hd h1 h6
  haveI : Fact (Nat.card D).Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := D.isCyclic_iff_exists_zpowers_eq.mp (isCyclic_of_prime_card rfl)
  exact ⟨fun _ => g, by rw [Set.range_const, ← Subgroup.zpowers_eq_closure, hg]⟩


set_option maxHeartbeats 400000 in

theorem Conjectures.LanglandsBridges.TrialityGraphCriterion : (by
  classical
  exact
    ∀ (V E : Type) [Fintype V] [Fintype E]
        (s t : E → V) (root : V) (Δ : Subgroup (Equiv.Perm (Fin 3))) (D : Subgroup Δ),
      let step := fun (d : E → Δ) (x y : V × Δ) =>
        ∃ e : E, (x.1 = s e ∧ y.1 = t e ∧ y.2 = d e * x.2) ∨
          (x.1 = t e ∧ y.1 = s e ∧ y.2 = (d e)⁻¹ * x.2)
      let reaches := fun (d : E → Δ) (v : V) (g : Δ) =>
        Relation.ReflTransGen (step d) (root, 1) (v, g)
      let cost : ℕ := if Nat.card D = 1 then 0 else if Nat.card D = 6 then 2 else 1
      (∀ v : V, reaches (fun _ => 1) v 1) →
        ((∃ d : E → Δ, ∀ z : Δ, (reaches d root z ↔ z ∈ D)) ↔
          cost ≤ Fintype.card E + 1 - Fintype.card V)) := by
  classical
  intro V E _ _ s t root Δ D step reaches cost hc
  have con : ∀ P : V → Prop, P root → (∀ e, P (s e) ↔ P (t e)) → ∀ v, P v := by
    intro P hP hE v
    have haux (x : V × Δ) (hx : Relation.ReflTransGen (step (fun _ => 1)) (root, 1) x) :
        P x.1 := by
      induction hx with
      | refl => exact hP
      | @tail x y _ hxy ih =>
        obtain ⟨e, h | h⟩ := hxy
        · rw [h.1] at ih
          rw [h.2.1]
          exact (hE e).mp ih
        · rw [h.1] at ih
          rw [h.2.1]
          exact (hE e).mpr ih
    exact haux (v, 1) (hc v)
  obtain ⟨T, ht, hcon, pot⟩ := tgTree s t root con
  let I := {e : E // e ∉ T}
  have card : Fintype.card I = Fintype.card E + 1 - Fintype.card V := by
    have he := Fintype.card_subtype_compl (fun e : E => e ∈ T)
    have hu : Fintype.card {e : E // e ∈ T} = T.card := Fintype.card_coe T
    change Fintype.card I = Fintype.card E - Fintype.card {e : E // e ∈ T} at he
    omega
  rw [← card]
  apply Iff.trans _ (tgGroup Δ D I)
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨p, hp, he⟩ := pot Δ d
    let f : I → Δ := fun e => (p (t e))⁻¹ * (d e * p (s e))
    have hf (e : I) : p (t e) * f e = d e * p (s e) := mul_inv_cancel_left _ _
    have h := tgLoops s t root T hcon d p hp he f hf (step d) (fun _ _ => Iff.rfl)
    refine ⟨f, ?_⟩
    ext z
    exact (h z).symm.trans (hd z)
  · rintro ⟨f, hf⟩
    let d : E → Δ := fun e => if h : e ∈ T then 1 else f ⟨e, h⟩
    have he (e : E) (h : e ∈ T) : (1 : Δ) = d e * 1 := by simp [d,h]
    have hg (e : I) : (1 : Δ) * f e = d e * 1 := by simp [d,e.property]
    refine ⟨d, ?_⟩
    rw [← hf]
    exact tgLoops s t root T hcon d (fun _ => 1) rfl he f hg (step d) (fun _ _ => Iff.rfl)

