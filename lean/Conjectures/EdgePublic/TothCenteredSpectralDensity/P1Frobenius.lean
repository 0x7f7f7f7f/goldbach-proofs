import Mathlib

noncomputable section

open Finset Equiv
open scoped Classical BigOperators

namespace TothP1

/-! ### Part 1: Orbits (cycles including fixed points) of permutations on `Fin n` -/

abbrev G (n : ℕ) := Equiv.Perm (Fin n)

def orbitOf {n : ℕ} (σ : G n) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y => σ.SameCycle x y

def orbits {n : ℕ} (σ : G n) : Finset (Finset (Fin n)) :=
  Finset.univ.image (orbitOf σ)

lemma mem_orbitOf {n : ℕ} {σ : G n} {x y : Fin n} :
    y ∈ orbitOf σ x ↔ σ.SameCycle x y := by
  simp [orbitOf]

lemma self_mem_orbitOf {n : ℕ} (σ : G n) (x : Fin n) : x ∈ orbitOf σ x :=
  mem_orbitOf.mpr Equiv.Perm.SameCycle.rfl

lemma orbitOf_nonempty {n : ℕ} (σ : G n) (x : Fin n) : (orbitOf σ x).Nonempty :=
  ⟨x, self_mem_orbitOf σ x⟩

lemma orbitOf_eq_of_sameCycle {n : ℕ} {σ : G n} {x y : Fin n} (h : σ.SameCycle x y) :
    orbitOf σ x = orbitOf σ y := by
  ext z
  simp only [mem_orbitOf]
  exact ⟨fun hxz => h.symm.trans hxz, fun hyz => h.trans hyz⟩

lemma orbitOf_eq_iff {n : ℕ} {σ : G n} {x y : Fin n} :
    orbitOf σ x = orbitOf σ y ↔ σ.SameCycle x y :=
  ⟨fun h => mem_orbitOf.mp (h ▸ self_mem_orbitOf σ y), orbitOf_eq_of_sameCycle⟩

lemma sameCycle_exists_nat {n : ℕ} {σ : G n} {x y : Fin n} (h : σ.SameCycle x y) :
    ∃ t : ℕ, (σ ^ t) x = y := by
  obtain ⟨z, rfl⟩ := h
  have hord : 0 < orderOf σ := orderOf_pos σ
  let d : ℤ := orderOf σ
  have hd : 0 < d := Int.natCast_pos.mpr hord
  let r : ℕ := (z % d).toNat
  refine ⟨r, ?_⟩
  have hzr : (r : ℤ) = z % d := Int.toNat_of_nonneg (Int.emod_nonneg z hd.ne')
  have hpow : σ ^ (r : ℤ) = σ ^ z := by
    rw [hzr]
    have hdiv : z = d * (z / d) + z % d := by linarith [Int.emod_add_mul_ediv z d]
    conv_rhs => rw [hdiv, zpow_add, zpow_mul]
    have hd1 : σ ^ d = 1 := by simp [d, pow_orderOf_eq_one]
    rw [hd1, one_zpow, one_mul]
  rw [← zpow_natCast, hpow]

lemma orbitOf_disjoint_of_ne {n : ℕ} {σ : G n} {C₁ C₂ : Finset (Fin n)}
    (h1 : C₁ ∈ orbits σ) (h2 : C₂ ∈ orbits σ) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h2
  rw [Finset.disjoint_left]
  intro z hzx hzy
  apply hne
  exact orbitOf_eq_of_sameCycle ((mem_orbitOf.mp hzx).trans (mem_orbitOf.mp hzy).symm)

lemma orbits_biUnion {n : ℕ} (σ : G n) : (orbits σ).biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨orbitOf σ x, Finset.mem_image_of_mem _ (Finset.mem_univ x), self_mem_orbitOf σ x⟩

lemma sum_card_orbits {n : ℕ} (σ : G n) : ∑ C ∈ orbits σ, C.card = n := by
  have hdisj : (orbits σ : Set (Finset (Fin n))).PairwiseDisjoint id :=
    fun C₁ h1 C₂ h2 hne => orbitOf_disjoint_of_ne h1 h2 hne
  have h := Finset.card_biUnion hdisj
  rw [orbits_biUnion, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

lemma orbitOf_card_pos {n : ℕ} (σ : G n) {C : Finset (Fin n)} (hC : C ∈ orbits σ) : 0 < C.card := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
  exact Finset.Nonempty.card_pos (orbitOf_nonempty σ x)

lemma orbits_conj {n : ℕ} (σ τ : G n) :
    orbits (τ * σ * τ⁻¹) = (orbits σ).image (Finset.image τ) := by
  ext S
  simp only [orbits, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨orbitOf σ (τ⁻¹ x), ⟨τ⁻¹ x, rfl⟩, ?_⟩
    ext y
    simp only [Finset.mem_image, mem_orbitOf]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := hz
      refine ⟨k, ?_⟩
      change ((τ * σ * τ⁻¹) ^ k) x = τ z
      rw [conj_zpow]
      change τ ((σ ^ k) (τ⁻¹ x)) = τ z
      exact congrArg τ hk
    · intro hy
      refine ⟨τ⁻¹ y, ?_, by simp⟩
      obtain ⟨k, hk⟩ := hy
      refine ⟨k, ?_⟩
      change (σ ^ k) (τ⁻¹ x) = τ⁻¹ y
      have hk' : ((τ * σ * τ⁻¹) ^ k) x = y := hk
      rw [conj_zpow] at hk'
      change τ ((σ ^ k) (τ⁻¹ x)) = y at hk'
      have := congrArg (fun a => τ⁻¹ a) hk'
      simpa using this
  · rintro ⟨C, ⟨x, rfl⟩, rfl⟩
    refine ⟨τ x, ?_⟩
    ext y
    simp only [Finset.mem_image, mem_orbitOf]
    constructor
    · intro hy
      refine ⟨τ⁻¹ y, ?_, by simp⟩
      obtain ⟨k, hk⟩ := hy
      refine ⟨k, ?_⟩
      change (σ ^ k) x = τ⁻¹ y
      have hk' : ((τ * σ * τ⁻¹) ^ k) (τ x) = y := hk
      rw [conj_zpow] at hk'
      change τ ((σ ^ k) (τ⁻¹ (τ x))) = y at hk'
      rw [show τ⁻¹ (τ x) = x from Equiv.symm_apply_apply τ x] at hk'
      have := congrArg (fun a => τ⁻¹ a) hk'
      simpa using this
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := hz
      refine ⟨k, ?_⟩
      change ((τ * σ * τ⁻¹) ^ k) (τ x) = τ z
      rw [conj_zpow]
      change τ ((σ ^ k) (τ⁻¹ (τ x))) = τ z
      rw [show τ⁻¹ (τ x) = x from Equiv.symm_apply_apply τ x]
      exact congrArg τ hk

/-- Product over all orbits (cycles including fixed points) of `σ` of `g (C.card)`. -/
def orbitProd {n : ℕ} {R : Type*} [CommMonoid R] (g : ℕ → R) (σ : G n) : R :=
  ∏ C ∈ orbits σ, g C.card

lemma orbitProd_conj {n : ℕ} {R : Type*} [CommMonoid R] (g : ℕ → R) (σ τ : G n) :
    orbitProd g (τ * σ * τ⁻¹) = orbitProd g σ := by
  unfold orbitProd
  rw [orbits_conj, Finset.prod_image]
  · refine Finset.prod_congr rfl fun C _ => ?_
    rw [Finset.card_image_of_injective C τ.injective]
  · intro A _ B _ hAB
    ext x
    have := Finset.ext_iff.mp hAB (τ x)
    simpa [τ.injective.eq_iff] using this

/-! ### Cycle-of-0 recurrence for `orbitProd` -/

lemma orbitProd_recurrence {R : Type*} [CommRing R] (g : ℕ → R) (m : ℕ) :
    ∑ σ : G (m + 1), orbitProd g σ =
      ∑ k ∈ Finset.range (m + 1),
        ((m.descFactorial k : ℕ) : R) * g (k + 1) * ∑ τ : G (m - k), orbitProd g τ := by
  have hpart : ∑ σ : G (m + 1), orbitProd g σ =
      ∑ k ∈ Finset.range (m + 1),
        ∑ σ ∈ Finset.univ.filter (fun σ : G (m + 1) => (orbitOf σ 0).card = k + 1), orbitProd g σ := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and, true_iff]
      have hpos : 0 < (orbitOf σ 0).card := Finset.Nonempty.card_pos (orbitOf_nonempty σ 0)
      have hle : (orbitOf σ 0).card ≤ m + 1 := by
        simpa using Finset.card_le_univ (orbitOf σ 0)
      exact ⟨(orbitOf σ 0).card - 1, by omega, by omega⟩
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      omega
  rw [hpart]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  let NonZero := {x : Fin (m + 1) // x ≠ 0}
  let InjTuple := {f : Fin k → NonZero // Function.Injective f}
  have hcard_inj : Fintype.card InjTuple = m.descFactorial k := by
    have h1 : Fintype.card NonZero = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
    rw [show Fintype.card InjTuple = Fintype.card (Fin k ↪ NonZero) from
      Fintype.card_congr ⟨fun f => ⟨f.1, f.2⟩, fun e => ⟨e, e.injective⟩, fun _ => rfl, fun _ => rfl⟩,
      Fintype.card_embedding_eq, Fintype.card_fin, h1]
  let cycSet (f : InjTuple) : Finset (Fin (m + 1)) :=
    insert 0 (Finset.univ.image fun i => (f.1 i).1)
  have hcyc_card (f : InjTuple) : (cycSet f).card = k + 1 := by
    have hinj : Function.Injective (fun i : Fin k => (f.1 i).1) := Subtype.val_injective.comp f.2
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
    intro h0
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h0
    exact (f.1 i).2 hi
  let restEquiv (f : InjTuple) : Fin (m - k) ≃ {x : Fin (m + 1) // x ∉ cycSet f} := by
    have hcard : (Finset.univ \ cycSet f).card = m - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcyc_card f]
      omega
    exact (Finset.orderIsoOfFin _ hcard).toEquiv.trans
      (Equiv.subtypeEquivRight fun x => by simp)
  let mkCycleFun (f : InjTuple) (i : Fin (k + 1)) : Fin (m + 1) :=
    if h : i.1 = 0 then 0 else (f.1 ⟨i.1 - 1, by omega⟩).1
  have hmkCycle_inj (f : InjTuple) : Function.Injective (mkCycleFun f) := by
    intro i j hij
    dsimp [mkCycleFun] at hij
    split_ifs at hij with hi hj
    · ext; omega
    · exact absurd hij.symm (f.1 _).2
    · exact absurd hij (f.1 _).2
    · have h2 := f.2 (Subtype.ext hij)
      have h3 : i.1 - 1 = j.1 - 1 := congrArg Fin.val h2
      ext; omega
  have hmkCycle_range (f : InjTuple) : Finset.univ.image (mkCycleFun f) = cycSet f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, cycSet, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp [mkCycleFun]
      split_ifs with h
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨i.1 - 1, by omega⟩, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, by simp [mkCycleFun]⟩
      · exact ⟨⟨i.1 + 1, by omega⟩, by simp [mkCycleFun]⟩
  -- For any x ∈ cycSet f, find its unique index in Fin (k + 1)
  have hfind (f : InjTuple) (x : Fin (m + 1)) (hx : x ∈ cycSet f) :
      ∃ i : Fin (k + 1), mkCycleFun f i = x := by
    rw [← hmkCycle_range] at hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    exact ⟨i, hi⟩
  let idxOf (f : InjTuple) (x : Fin (m + 1)) (hx : x ∈ cycSet f) : Fin (k + 1) :=
    (hfind f x hx).choose
  have hidxOf_spec (f : InjTuple) (x : Fin (m + 1)) (hx : x ∈ cycSet f) :
      mkCycleFun f (idxOf f x hx) = x := (hfind f x hx).choose_spec
  have hidxOf_mkCycle (f : InjTuple) (i : Fin (k + 1)) (hx : mkCycleFun f i ∈ cycSet f) :
      idxOf f (mkCycleFun f i) hx = i :=
    hmkCycle_inj f (hidxOf_spec f (mkCycleFun f i) hx)
  let buildPerm (f : InjTuple) (τ : G (m - k)) : G (m + 1) :=
    Equiv.ofBijective
      (fun x =>
        if hx : x ∈ cycSet f then
          mkCycleFun f ⟨((idxOf f x hx).1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
        else (restEquiv f (τ ((restEquiv f).symm ⟨x, hx⟩))).1)
      (by
        refine (Finite.injective_iff_bijective).mp fun x y hxy => ?_
        by_cases hx : x ∈ cycSet f <;> by_cases hy : y ∈ cycSet f
        · simp only [dite_eq_left hx, dite_eq_left hy] at hxy
          have hidx := congrArg Fin.val (hmkCycle_inj f hxy)
          have hmod : ∀ a b : Fin (k + 1), (a.1 + 1) % (k + 1) = (b.1 + 1) % (k + 1) → a = b := by
            intro a b hab
            ext
            have ha := a.2; have hb := b.2
            by_cases ha' : a.1 + 1 < k + 1 <;> by_cases hb' : b.1 + 1 < k + 1
            · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hab; omega
            · have : b.1 = k := by omega
              rw [this, Nat.mod_self, Nat.mod_eq_of_lt ha'] at hab; omega
            · have : a.1 = k := by omega
              rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb'] at hab; omega
            · omega
          have heq := hmod (idxOf f x hx) (idxOf f y hy) hidx
          rw [← hidxOf_spec f x hx, ← hidxOf_spec f y hy, heq]
        · simp only [dite_eq_left hx, dite_eq_right hy] at hxy
          have hmem : mkCycleFun f ⟨((idxOf f x hx).1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ ∈ cycSet f := by
            rw [← hmkCycle_range]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          exact absurd (hxy ▸ hmem) (restEquiv f _).2
        · simp only [dite_eq_right hx, dite_eq_left hy] at hxy
          have hmem : mkCycleFun f ⟨((idxOf f y hy).1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ ∈ cycSet f := by
            rw [← hmkCycle_range]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          exact absurd (hxy.symm ▸ hmem) (restEquiv f _).2
        · simp only [dite_eq_right hx, dite_eq_right hy] at hxy
          have h1 := (restEquiv f).symm.injective (τ.injective ((restEquiv f).injective (Subtype.ext hxy)))
          exact congrArg Subtype.val h1)
  have hbuild_cyc (f : InjTuple) (τ : G (m - k)) (i : Fin (k + 1)) :
      buildPerm f τ (mkCycleFun f i) = mkCycleFun f ⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ := by
    have hmem : mkCycleFun f i ∈ cycSet f := by
      rw [← hmkCycle_range]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp only [buildPerm, Equiv.ofBijective_apply, dite_eq_left hmem, hidxOf_mkCycle f i hmem]
  have hbuild_pow (f : InjTuple) (τ : G (m - k)) (t : ℕ) :
      ((buildPerm f τ) ^ t) 0 = mkCycleFun f ⟨t % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ := by
    induction t with
    | zero => simp [mkCycleFun]
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hbuild_cyc]
      congr 1; ext; simp [Nat.add_mod]
  have hbuild_rest (f : InjTuple) (τ : G (m - k)) (u : Fin (m - k)) :
      buildPerm f τ (restEquiv f u).1 = (restEquiv f (τ u)).1 := by
    have hnot : (restEquiv f u).1 ∉ cycSet f := (restEquiv f u).2
    simp only [buildPerm, Equiv.ofBijective_apply, dite_eq_right hnot, Subtype.coe_eta,
      Equiv.symm_apply_apply]
  have hbuild_rest_zpow (f : InjTuple) (τ : G (m - k)) (z : ℤ) (u : Fin (m - k)) :
      ((buildPerm f τ) ^ z) (restEquiv f u).1 = (restEquiv f ((τ ^ z) u)).1 := by
    induction z using Int.induction_on generalizing u with
    | zero => simp
    | succ t ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply, hbuild_rest, ih]
      simp [zpow_add_one]
    | pred t ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply]
      have hinv : (buildPerm f τ)⁻¹ (restEquiv f u).1 = (restEquiv f (τ⁻¹ u)).1 := by
        apply (buildPerm f τ).injective
        rw [hbuild_rest]
        simp
      rw [hinv, ih]
      simp [zpow_sub_one]
  have hbuild_orbit0 (f : InjTuple) (τ : G (m - k)) : orbitOf (buildPerm f τ) 0 = cycSet f := by
    ext x
    rw [mem_orbitOf, ← hmkCycle_range, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := sameCycle_exists_nat h
      refine ⟨⟨t % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩, Finset.mem_univ _, ?_⟩
      rw [← hbuild_pow f τ t, ht]
    · rintro ⟨i, _, rfl⟩
      refine ⟨(i.1 : ℤ), ?_⟩
      change ((buildPerm f τ) ^ (i.1 : ℤ)) 0 = mkCycleFun f i
      rw [zpow_natCast, hbuild_pow]
      congr 1; ext; exact Nat.mod_eq_of_lt i.2
  have hbuild_prod (f : InjTuple) (τ : G (m - k)) :
      orbitProd g (buildPerm f τ) = g (k + 1) * orbitProd g τ := by
    have horb_eq : orbits (buildPerm f τ) =
        insert (cycSet f) ((orbits τ).image (Finset.image (fun u => (restEquiv f u).1))) := by
      ext C
      simp only [orbits, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hx : x ∈ cycSet f
        · left
          rw [← hbuild_orbit0 f τ]
          have hx' : x ∈ orbitOf (buildPerm f τ) 0 := (hbuild_orbit0 f τ).symm ▸ hx
          exact orbitOf_eq_of_sameCycle (mem_orbitOf.mp hx').symm
        · right
          let u := (restEquiv f).symm ⟨x, hx⟩
          refine ⟨orbitOf τ u, ⟨u, rfl⟩, ?_⟩
          ext y
          simp only [Finset.mem_image, mem_orbitOf]
          constructor
          · rintro ⟨v, ⟨z, hz⟩, rfl⟩
            refine ⟨z, ?_⟩
            have hx' : (restEquiv f u).1 = x := by simp [u]
            rw [← hx', hbuild_rest_zpow, hz]
          · rintro ⟨z, hz⟩
            have hx' : (restEquiv f u).1 = x := by simp [u]
            rw [← hx', hbuild_rest_zpow] at hz
            exact ⟨(τ ^ z) u, ⟨z, rfl⟩, hz⟩
      · rintro (rfl | ⟨D, ⟨u, rfl⟩, rfl⟩)
        · exact ⟨0, hbuild_orbit0 f τ⟩
        · refine ⟨(restEquiv f u).1, ?_⟩
          ext y
          simp only [Finset.mem_image, mem_orbitOf]
          constructor
          · rintro ⟨z, hz⟩
            rw [hbuild_rest_zpow] at hz
            exact ⟨(τ ^ z) u, ⟨z, rfl⟩, hz⟩
          · rintro ⟨v, ⟨z, hz⟩, rfl⟩
            exact ⟨z, by rw [hbuild_rest_zpow, hz]⟩
    have hnotmem : cycSet f ∉ (orbits τ).image (Finset.image (fun u => (restEquiv f u).1)) := by
      intro hmem
      obtain ⟨D, _, hD⟩ := Finset.mem_image.mp hmem
      have h0 : (0 : Fin (m + 1)) ∈ cycSet f := Finset.mem_insert_self 0 _
      rw [← hD] at h0
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h0
      exact (restEquiv f u).2 (hu ▸ Finset.mem_insert_self 0 _)
    have hinj : Function.Injective (fun u : Fin (m - k) => (restEquiv f u).1) :=
      Subtype.val_injective.comp (restEquiv f).injective
    unfold orbitProd
    rw [horb_eq, Finset.prod_insert hnotmem, hcyc_card f, Finset.prod_image]
    · congr 1
      refine Finset.prod_congr rfl fun D _ => ?_
      rw [Finset.card_image_of_injective D hinj]
    · intro A _ B _ hAB
      ext u
      have := Finset.ext_iff.mp hAB (restEquiv f u).1
      simpa [hinj.eq_iff] using this
  let target := Finset.univ.filter (fun σ : G (m + 1) => (orbitOf σ 0).card = k + 1)
  have hsum_eq : ∑ σ ∈ target, orbitProd g σ =
      ∑ p : InjTuple × G (m - k), orbitProd g (buildPerm p.1 p.2) := by
    symm
    refine Finset.sum_bij (fun p _ => buildPerm p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨f, τ⟩ _
      simp only [target, Finset.mem_filter, Finset.mem_univ, true_and, hbuild_orbit0, hcyc_card]
    · intro ⟨f₁, τ₁⟩ _ ⟨f₂, τ₂⟩ _ h
      have hf : f₁ = f₂ := by
        apply Subtype.ext; funext i; apply Subtype.ext
        have hi := congrArg (fun σ : G (m + 1) => (σ ^ (i.1 + 1)) 0) h
        dsimp at hi
        rw [hbuild_pow, hbuild_pow] at hi
        have hlt : (i.1 + 1) % (k + 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [mkCycleFun, hlt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel] at hi
        exact hi
      subst hf
      congr 1
      ext u
      have hu := congrArg (fun σ : G (m + 1) => σ (restEquiv f₁ u).1) h
      dsimp at hu
      rw [hbuild_rest, hbuild_rest] at hu
      exact congrArg Fin.val ((restEquiv f₁).injective (Subtype.ext hu))
    · intro σ hσ
      have hcard0 : (orbitOf σ 0).card = k + 1 := (Finset.mem_filter.mp hσ).2
      have hpow_inj : ∀ a b : ℕ, a < k + 1 → b < k + 1 → (σ ^ a) 0 = (σ ^ b) 0 → a = b := by
        intro a b ha hb hab
        by_contra hne
        wlog hlt : a < b generalizing a b
        · exact this b a hb ha hab.symm (Ne.symm hne) (by omega)
        have hper : (σ ^ (b - a)) 0 = 0 := by
          have : (σ ^ a) ((σ ^ (b - a)) 0) = (σ ^ a) 0 := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hab]
          exact (σ ^ a).injective this
        have hsub : orbitOf σ 0 ⊆ (Finset.range (b - a)).image (fun t => (σ ^ t) 0) := by
          intro y hy
          obtain ⟨t, ht⟩ := sameCycle_exists_nat (mem_orbitOf.mp hy)
          refine Finset.mem_image.mpr ⟨t % (b - a), Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
          have hdiv : ∀ q r : ℕ, (σ ^ (q * (b - a) + r)) 0 = (σ ^ r) 0 := by
            intro q r
            induction q with
            | zero => simp
            | succ q ih =>
              rw [Nat.succ_mul, add_assoc, add_comm (b - a) r, ← add_assoc, pow_add,
                Equiv.Perm.mul_apply, hper, ih]
          have := hdiv (t / (b - a)) (t % (b - a))
          rw [mul_comm, Nat.div_add_mod] at this
          rw [← this, ht]
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [hcard0, Finset.card_range] at hle
        omega
      let f : InjTuple :=
        ⟨fun i => ⟨(σ ^ (i.1 + 1)) 0, fun h0 => by
            have := hpow_inj (i.1 + 1) 0 (by omega) (by omega) (by simpa using h0)
            omega⟩,
         fun i j hij => by
            have h1 := hpow_inj (i.1 + 1) (j.1 + 1) (by omega) (by omega) (congrArg Subtype.val hij)
            ext; omega⟩
      have horb_f : cycSet f = orbitOf σ 0 := by
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcyc_card, hcard0])
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact self_mem_orbitOf σ 0
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx'
          exact mem_orbitOf.mpr ⟨((i.1 + 1 : ℕ) : ℤ), by change (σ ^ ((i.1 + 1 : ℕ) : ℤ)) 0 = _; rw [zpow_natCast]⟩
      have hpow_k1 : (σ ^ (k + 1)) 0 = 0 := by
        have hmem : (σ ^ (k + 1)) 0 ∈ orbitOf σ 0 :=
          mem_orbitOf.mpr ⟨((k + 1 : ℕ) : ℤ), by change (σ ^ ((k + 1 : ℕ) : ℤ)) 0 = _; rw [zpow_natCast]⟩
        have hmem' : (σ ^ (k + 1)) 0 ∈ cycSet f := horb_f.symm ▸ hmem
        rcases Finset.mem_insert.mp hmem' with h0 | h'
        · exact h0
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h'
          have hi' : (σ ^ (i.1 + 1)) 0 = (σ ^ (k + 1)) 0 := hi
          have heq : (σ ^ (i.1 + 1)) ((σ ^ (k - i.1)) 0) = (σ ^ (i.1 + 1)) 0 := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, show i.1 + 1 + (k - i.1) = k + 1 by omega, hi']
          have h0' := (σ ^ (i.1 + 1)).injective heq
          have := hpow_inj (k - i.1) 0 (by omega) (by omega) (by simpa using h0')
          omega
      have hmaps : ∀ u : Fin (m - k), σ (restEquiv f u).1 ∉ cycSet f := by
        intro u hmem
        have hmem' : σ (restEquiv f u).1 ∈ orbitOf σ 0 := horb_f ▸ hmem
        rw [mem_orbitOf] at hmem'
        have h1 : σ.SameCycle 0 (restEquiv f u).1 :=
          hmem'.trans ⟨-1, by change σ⁻¹ (σ (restEquiv f u).1) = _; simp⟩
        have h2 : (restEquiv f u).1 ∈ orbitOf σ 0 := mem_orbitOf.mpr h1
        rw [← horb_f] at h2
        exact (restEquiv f u).2 h2
      let τ : G (m - k) :=
        Equiv.ofBijective (fun u => (restEquiv f).symm ⟨σ (restEquiv f u).1, hmaps u⟩)
          ((Finite.injective_iff_bijective).mp fun u v huv =>
            (restEquiv f).injective (Subtype.ext (σ.injective (congrArg Subtype.val ((restEquiv f).symm.injective huv)))))
      refine ⟨(f, τ), Finset.mem_univ _, ?_⟩
      ext x
      by_cases hx : x ∈ cycSet f
      · rw [← hmkCycle_range] at hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rw [hbuild_cyc]
        have hmk : mkCycleFun f i = (σ ^ i.1) 0 := by
          dsimp [mkCycleFun, f]
          split_ifs with h0
          · simp [h0]
          · simp [show i.1 - 1 + 1 = i.1 by omega]
        rw [hmk, ← Equiv.Perm.mul_apply, ← pow_succ']
        by_cases hlast : i.1 + 1 < k + 1
        · have hmod : (i.1 + 1) % (k + 1) = i.1 + 1 := Nat.mod_eq_of_lt hlast
          dsimp [mkCycleFun, f]
          simp [hmod]
        · have heq : i.1 + 1 = k + 1 := by omega
          have hmod : (i.1 + 1) % (k + 1) = 0 := by rw [heq, Nat.mod_self]
          rw [heq, hpow_k1]
          dsimp [mkCycleFun]
          simp
      · let u := (restEquiv f).symm ⟨x, hx⟩
        have hx' : (restEquiv f u).1 = x := by simp [u]
        rw [← hx', hbuild_rest]
        simp [τ]
  rw [hsum_eq, Fintype.sum_prod_type]
  simp_rw [hbuild_prod, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hcard_inj, nsmul_eq_mul]
  ring

end TothP1
