import Mathlib

namespace ForestStalkProof
open scoped Classical

section ForestBasics

variable {n : ℕ}

/-- Connected component equivalence relation of a parent map `F : Fin n → Fin n`. -/
def joined (F : Fin n → Fin n) : Fin n → Fin n → Prop :=
  Relation.EqvGen (fun i j => F i = j)

/-- A parent map is an increasing forest if `F j ≤ j` for all `j`. -/
def IsIncForest (F : Fin n → Fin n) : Prop :=
  ∀ j, F j ≤ j

/-- Root of `i` in an increasing forest `F`: iterate `F` `n` times. -/
def root (F : Fin n → Fin n) (i : Fin n) : Fin n :=
  F^[n] i

lemma iterate_le_of_le (F : Fin n → Fin n) (hF : IsIncForest F) (i : Fin n) :
    ∀ k, F^[k + 1] i ≤ F^[k] i
  | 0 => hF i
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hF _

lemma iterate_antitone (F : Fin n → Fin n) (hF : IsIncForest F) (i : Fin n) :
    Antitone (fun k => (F^[k] i).val) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (iterate_le_of_le F hF i _) ih

lemma exists_fix_iterate (F : Fin n → Fin n) (hF : IsIncForest F) (i : Fin n) :
    ∃ k < n, F^[k + 1] i = F^[k] i := by
  by_contra hall
  push Not at hall
  have hdec : ∀ k ≤ n, (F^[k] i).val + k ≤ i.val := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hne : F^[k + 1] i ≠ F^[k] i := hall k (Nat.lt_of_succ_le hk)
      have hle : (F^[k + 1] i).val ≤ (F^[k] i).val := iterate_le_of_le F hF i k
      have hlt : (F^[k + 1] i).val < (F^[k] i).val := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
      have ih' := ih (Nat.le_of_succ_le hk)
      omega
  have := hdec n le_rfl
  have hi := i.isLt
  omega

lemma iterate_eq_of_fix {F : Fin n → Fin n} {x : Fin n} (hx : F x = x) :
    ∀ k, F^[k] x = x
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, hx, iterate_eq_of_fix hx k]

lemma root_fix (F : Fin n → Fin n) (hF : IsIncForest F) (i : Fin n) :
    F (root F i) = root F i := by
  obtain ⟨k, hk, hfix⟩ := exists_fix_iterate F hF i
  have hiter : ∀ m, F^[k + m] i = F^[k] i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc F^[k + (m + 1)] i = F^[(k + m) + 1] i := by congr 1
        _ = F (F^[k + m] i) := Function.iterate_succ_apply' F (k + m) i
        _ = F (F^[k] i) := by rw [ih]
        _ = F^[k + 1] i := (Function.iterate_succ_apply' F k i).symm
        _ = F^[k] i := hfix
  have hn_eq : n = k + (n - k) := by omega
  have hroot : root F i = F^[k] i := by
    unfold root
    exact (congrArg (fun m => F^[m] i) hn_eq).trans (hiter (n - k))
  calc F (root F i) = F (F^[k] i) := by rw [hroot]
    _ = F^[k + 1] i := (Function.iterate_succ_apply' F k i).symm
    _ = F^[k] i := hfix
    _ = root F i := hroot.symm

lemma root_comp_self (F : Fin n → Fin n) (hF : IsIncForest F) (i : Fin n) :
    root F (F i) = root F i := by
  have h1 : F (root F i) = root F i := root_fix F hF i
  unfold root at h1 ⊢
  calc F^[n] (F i) = F^[n + 1] i := (Function.iterate_succ_apply F n i).symm
    _ = F (F^[n] i) := Function.iterate_succ_apply' F n i
    _ = F^[n] i := h1

lemma root_eq_of_fix {F : Fin n → Fin n} {x : Fin n} (hx : F x = x) :
    root F x = x :=
  iterate_eq_of_fix hx n

lemma joined_iterate (F : Fin n → Fin n) (i : Fin n) :
    ∀ k, joined F i (F^[k] i)
  | 0 => Relation.EqvGen.refl i
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact Relation.EqvGen.trans _ _ _ (joined_iterate F i k)
      (Relation.EqvGen.rel _ _ rfl)

lemma joined_iff_root_eq (F : Fin n → Fin n) (hF : IsIncForest F) (i j : Fin n) :
    joined F i j ↔ root F i = root F j := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      subst hab
      exact (root_comp_self F hF a).symm
    | refl a => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    have hi : joined F i (root F i) := joined_iterate F i n
    have hj : joined F j (root F j) := joined_iterate F j n
    rw [h] at hi
    exact Relation.EqvGen.trans _ _ _ hi (Relation.EqvGen.symm _ _ hj)

/-- The set of roots of `F`. -/
def roots (F : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => F i = i)

/-- The connected component of `ρ` in `F`. -/
def comp (F : Fin n → Fin n) (ρ : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => root F i = ρ)

lemma root_mem_roots (F : Fin n → Fin n) (hF : IsIncForest F) (i : Fin n) :
    root F i ∈ roots F := by
  simp [roots, root_fix F hF i]

lemma mem_comp_self_of_root {F : Fin n → Fin n} {ρ : Fin n} (hρ : ρ ∈ roots F) :
    ρ ∈ comp F ρ := by
  simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
  simp [comp, root_eq_of_fix hρ]

lemma comp_nonempty_of_root {F : Fin n → Fin n} {ρ : Fin n} (hρ : ρ ∈ roots F) :
    (comp F ρ).Nonempty :=
  ⟨ρ, mem_comp_self_of_root hρ⟩

lemma comp_disjoint (F : Fin n → Fin n) :
    Set.PairwiseDisjoint (roots F : Set (Fin n)) (comp F) := by
  intro ρ₁ _ ρ₂ _ hne
  change Disjoint (comp F ρ₁) (comp F ρ₂)
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
  exact hne (hi1.symm.trans hi2)

lemma biUnion_comp (F : Fin n → Fin n) (hF : IsIncForest F) :
    (roots F).biUnion (comp F) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, comp, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact ⟨root F i, root_mem_roots F hF i, rfl⟩

lemma sum_comp_card (F : Fin n → Fin n) (hF : IsIncForest F) :
    ∑ ρ ∈ roots F, (comp F ρ).card = n := by
  have h := Finset.card_biUnion (comp_disjoint F)
  rw [biUnion_comp F hF, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

lemma roots_card_eq (F : Fin n → Fin n) (r : ℕ)
    (hr : (Finset.univ.filter (fun j => F j ≠ j)).card = r) :
    (roots F).card = n - r := by
  have hsum : (roots F).card + (Finset.univ.filter (fun j => F j ≠ j)).card =
      (Finset.univ : Finset (Fin n)).card := by
    unfold roots
    exact Finset.card_filter_add_card_filter_not (fun j => F j = j)
  rw [hr, Finset.card_univ, Fintype.card_fin] at hsum
  omega

lemma root_eq_min_comp (F : Fin n → Fin n) (hF : IsIncForest F) {ρ : Fin n} (hρ : ρ ∈ roots F) :
    ρ = (comp F ρ).min' (comp_nonempty_of_root hρ) := by
  apply le_antisymm
  · apply Finset.le_min'
    intro i hi
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [← hi]
    exact iterate_antitone F hF i (Nat.zero_le n)
  · exact Finset.min'_le _ _ (mem_comp_self_of_root hρ)

lemma mem_comp_root (F : Fin n → Fin n) (i : Fin n) : i ∈ comp F (root F i) := by
  simp [comp]

end ForestBasics

section SignedSubmodule

variable {k : Type} [Field k] [CharZero k] {n b w : ℕ}

/-- Alternating condition on `H = Fin w → (Fin n → Fin b) → k`. -/
def isSigned (F : Fin n → Fin n) (x : Fin w → (Fin n → Fin b) → k) : Prop :=
  ∀ i j, i ≠ j → joined F i j → ∀ u a, x u (a ∘ Equiv.swap i j) = -x u a

def signedSubmodule (F : Fin n → Fin n) : Submodule k (Fin w → (Fin n → Fin b) → k) :=
  ⟨⟨⟨{x | isSigned F x}, fun hx hy i j hne hj u a => by
      simp only [Pi.add_apply]
      rw [hx i j hne hj u a, hy i j hne hj u a]
      ring⟩, fun i j _ _ u a => by simp⟩,
    fun c x hx i j hne hj u a => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hx i j hne hj u a]
      ring⟩

/-- A coloring is `good` if it is injective on every connected component of `F`. -/
def goodColor (F : Fin n → Fin n) (a : Fin n → Fin b) : Prop :=
  ∀ i j, i ≠ j → joined F i j → a i ≠ a j

/-- A coloring is `canon` if it is strictly increasing on every connected component of `F`. -/
def canonColor (F : Fin n → Fin n) (a : Fin n → Fin b) : Prop :=
  ∀ i j, i < j → joined F i j → a i < a j

lemma canon_imp_good {F : Fin n → Fin n} {a : Fin n → Fin b} (ha : canonColor F a) :
    goodColor F a := by
  intro i j hne hj heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (ne_of_lt (ha i j hlt hj)) heq
  · exact (ne_of_gt (ha j i hgt (Relation.EqvGen.symm _ _ hj))) heq

lemma signed_eq_zero_of_not_good {F : Fin n → Fin n} {x : Fin w → (Fin n → Fin b) → k}
    (hx : isSigned F x) {a : Fin n → Fin b} (hna : ¬ goodColor F a) (u : Fin w) :
    x u a = 0 := by
  unfold goodColor at hna
  push Not at hna
  obtain ⟨i, j, hne, hj, heq⟩ := hna
  have hcomp : a ∘ Equiv.swap i j = a := by
    funext t
    simp only [Function.comp_apply]
    by_cases hti : t = i
    · subst hti; simp [heq]
    · by_cases htj : t = j
      · subst htj; simp [heq]
      · simp [Equiv.swap_apply_of_ne_of_ne hti htj]
  have hneg := hx i j hne hj u a
  rw [hcomp] at hneg
  have h2 : (2 : k) * x u a = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- A permutation preserves every connected component of `F`. -/
def preservesComp (F : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, joined F (σ i) i

lemma preservesComp_one (F : Fin n → Fin n) : preservesComp F 1 := fun i => Relation.EqvGen.refl i

lemma preservesComp_mul {F : Fin n → Fin n} {σ τ : Equiv.Perm (Fin n)}
    (hσ : preservesComp F σ) (hτ : preservesComp F τ) : preservesComp F (σ * τ) :=
  fun i => Relation.EqvGen.trans _ _ _ (hσ (τ i)) (hτ i)

lemma preservesComp_inv {F : Fin n → Fin n} {σ : Equiv.Perm (Fin n)}
    (hσ : preservesComp F σ) : preservesComp F σ⁻¹ := by
  intro i
  have h := hσ (σ⁻¹ i)
  have h' : joined F i (σ⁻¹ i) := by simpa [Equiv.apply_symm_apply] using h
  exact Relation.EqvGen.symm _ _ h'

lemma preservesComp_swap {F : Fin n → Fin n} {i j : Fin n} (hj : joined F i j) :
    preservesComp F (Equiv.swap i j) := by
  intro t
  by_cases hti : t = i
  · subst hti
    rw [Equiv.swap_apply_left]
    exact Relation.EqvGen.symm _ _ hj
  · by_cases htj : t = j
    · subst htj
      rw [Equiv.swap_apply_right]
      exact hj
    · rw [Equiv.swap_apply_of_ne_of_ne hti htj]
      exact Relation.EqvGen.refl t

/-- Every permutation preserving connected components is generated by swaps within components,
so a signed tensor transforms by `Equiv.Perm.sign σ`. -/
lemma signed_comp_perm {F : Fin n → Fin n} {x : Fin w → (Fin n → Fin b) → k}
    (hx : isSigned F x) (σ : Equiv.Perm (Fin n)) (hσ : preservesComp F σ) (u : Fin w)
    (a : Fin n → Fin b) :
    x u (a ∘ σ) = (Equiv.Perm.sign σ : k) * x u a := by
  have hind : ∀ (s : Finset (Fin n)) (τ : Equiv.Perm (Fin n)),
      τ.support ⊆ s → preservesComp F τ →
      ∀ b, x u (b ∘ τ) = (Equiv.Perm.sign τ : k) * x u b := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro τ hsupp _ b
      have hτ1 : τ = 1 := by
        ext t
        by_contra hne
        exact (Finset.notMem_empty t) (hsupp (Equiv.Perm.mem_support.mpr (fun h => hne (congrArg Fin.val h))))
      subst hτ1
      simp
    | @insert t s hts ih =>
      intro τ hsupp hτ b
      by_cases ht : τ t = t
      · apply ih τ _ hτ b
        intro y hy
        have hmem := hsupp hy
        rw [Finset.mem_insert] at hmem
        rcases hmem with rfl | hys
        · exact (Equiv.Perm.mem_support.mp hy ht).elim
        · exact hys
      · let τ' : Equiv.Perm (Fin n) := Equiv.swap t (τ t) * τ
        have hswap_p : preservesComp F (Equiv.swap t (τ t)) :=
          preservesComp_swap (Relation.EqvGen.symm _ _ (hτ t))
        have hτ'_p : preservesComp F τ' := preservesComp_mul hswap_p hτ
        have hτ'_supp : τ'.support ⊆ s := by
          intro y hy
          have hne_y : τ' y ≠ y := Equiv.Perm.mem_support.mp hy
          have hyt : y ≠ t := by
            intro rfl
            apply hne_y
            simp [τ', Equiv.swap_apply_right]
          have hys : τ y ≠ y := by
            intro hfix
            apply hne_y
            change Equiv.swap t (τ t) (τ y) = y
            rw [hfix]
            apply Equiv.swap_apply_of_ne_of_ne hyt
            intro hyeq
            rw [hyeq] at hfix; exact ht (τ.injective hfix)
          have hmem := hsupp (Equiv.Perm.mem_support.mpr hys)
          rw [Finset.mem_insert] at hmem
          exact hmem.resolve_left hyt
        have hτ_eq : τ = Equiv.swap t (τ t) * τ' := by
          simp [τ', ← mul_assoc]
        have hcomp_eq : b ∘ τ = (b ∘ Equiv.swap t (τ t)) ∘ τ' := by
          funext y
          change b (τ y) = b (Equiv.swap t (τ t) (τ' y))
          conv_lhs => rw [hτ_eq]
          rfl
        rw [hcomp_eq, ih τ' hτ'_supp hτ'_p (b ∘ Equiv.swap t (τ t))]
        rw [hx t (τ t) (Ne.symm ht) (Relation.EqvGen.symm _ _ (hτ t)) u b]
        have hsign : Equiv.Perm.sign τ = -Equiv.Perm.sign τ' := by
          conv_lhs => rw [hτ_eq]
          rw [map_mul, Equiv.Perm.sign_swap (Ne.symm ht)]
          simp
        rw [hsign]
        push_cast
        ring
  exact hind Finset.univ σ (Finset.subset_univ _) hσ a

/-- For any `goodColor F a`, there exists a component-preserving permutation `σ` such that
`canonColor F (a ∘ σ)`. -/
lemma exists_canon_perm (F : Fin n → Fin n) (hF : IsIncForest F)
    {a : Fin n → Fin b} (ha : goodColor F a) :
    ∃ σ : Equiv.Perm (Fin n), preservesComp F σ ∧ canonColor F (a ∘ σ) := by
  classical
  have hcomp_bij : ∀ ρ : Fin n, ∃ f : {i : Fin n // i ∈ comp F ρ} → {i : Fin n // i ∈ comp F ρ},
      Function.Bijective f ∧ ∀ x y, x.1 < y.1 → a (f x).1 < a (f y).1 := by
    intro ρ
    let C := comp F ρ
    let img := C.image a
    have hinj : Set.InjOn a (C : Set (Fin n)) := by
      intro x hx y hy hxy
      by_contra hne
      simp only [C, Finset.mem_coe, comp, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hj : joined F x y := (joined_iff_root_eq F hF x y).mpr (hx.trans hy.symm)
      exact ha x y hne hj hxy
    have hcard : img.card = C.card := Finset.card_image_of_injOn hinj
    let eC : Fin C.card ≃o C := C.orderIsoOfFin rfl
    let eI : Fin C.card ≃o img := img.orderIsoOfFin hcard
    have hpre : ∀ t : Fin C.card, ∃ x : C, a x.1 = (eI t).1 := by
      intro t
      have hm : (eI t).1 ∈ C.image a := (eI t).2
      rw [Finset.mem_image] at hm
      obtain ⟨x, hxC, hax⟩ := hm
      exact ⟨⟨x, hxC⟩, hax⟩
    choose g hg using hpre
    let f : C → C := fun x => g (eC.symm x)
    have hf_val : ∀ x : C, a (f x).1 = (eI (eC.symm x)).1 := fun x => hg (eC.symm x)
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hv : a (f x).1 = a (f y).1 := congrArg (fun z => a z.1) hxy
      rw [hf_val, hf_val] at hv
      have h1 : eI (eC.symm x) = eI (eC.symm y) := Subtype.ext hv
      exact eC.symm.injective (eI.injective h1)
    have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
    refine ⟨f, hf_bij, ?_⟩
    intro x y hlt
    rw [hf_val, hf_val]
    exact eI.strictMono (eC.symm.strictMono hlt)
  choose f hf_bij hf_mono using hcomp_bij
  let σ_fun : Fin n → Fin n := fun i => (f (root F i) ⟨i, mem_comp_root F i⟩).1
  have hσ_root : ∀ i, root F (σ_fun i) = root F i := by
    intro i
    have hm := (f (root F i) ⟨i, mem_comp_root F i⟩).2
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm
  have hσ_inj : Function.Injective σ_fun := by
    intro i j hij
    have hr : root F i = root F j := by
      rw [← hσ_root i, ← hσ_root j, hij]
    have haux : ∀ {ρ₁ ρ₂ : Fin n} (hρ : ρ₁ = ρ₂) (hi : i ∈ comp F ρ₁) (hj : j ∈ comp F ρ₂),
        (f ρ₁ ⟨i, hi⟩).1 = (f ρ₂ ⟨j, hj⟩).1 → i = j := by
      rintro ρ₁ _ rfl hi hj heq
      have := (hf_bij ρ₁).1 (Subtype.ext heq)
      exact congrArg Subtype.val this
    exact haux hr (mem_comp_root F i) (mem_comp_root F j) hij
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective σ_fun ((Fintype.bijective_iff_injective_and_card σ_fun).mpr ⟨hσ_inj, rfl⟩)
  refine ⟨σ, ?_, ?_⟩
  · intro i
    exact (joined_iff_root_eq F hF (σ i) i).mpr (hσ_root i)
  · intro i j hlt hj
    have hr : root F i = root F j := (joined_iff_root_eq F hF i j).mp hj
    have haux : ∀ {ρ₁ ρ₂ : Fin n} (hρ : ρ₁ = ρ₂) (hi : i ∈ comp F ρ₁) (hj' : j ∈ comp F ρ₂),
        a (f ρ₁ ⟨i, hi⟩).1 < a (f ρ₂ ⟨j, hj'⟩).1 := by
      rintro ρ₁ _ rfl hi hj'
      exact hf_mono ρ₁ ⟨i, hi⟩ ⟨j, hj'⟩ hlt
    exact haux hr (mem_comp_root F i) (mem_comp_root F j)

/-- Uniqueness of the canonicalizing permutation for a `goodColor`. -/
lemma canon_perm_unique (F : Fin n → Fin n) (hF : IsIncForest F)
    {a : Fin n → Fin b} (ha : goodColor F a)
    {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (hσ₁ : preservesComp F σ₁) (hc₁ : canonColor F (a ∘ σ₁))
    (hσ₂ : preservesComp F σ₂) (hc₂ : canonColor F (a ∘ σ₂)) :
    σ₁ = σ₂ := by
  have hρ_eq : ∀ ρ : Fin n, ∀ x ∈ comp F ρ, σ₁ x = σ₂ x := by
    intro ρ
    let C := comp F ρ
    have himg : ∀ τ : Equiv.Perm (Fin n), preservesComp F τ →
        C.image (a ∘ τ) = C.image a := by
      intro τ hτ
      ext v
      simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨τ x, ?_, rfl⟩
        simp only [C, comp, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [(joined_iff_root_eq F hF (τ x) x).mp (hτ x), hx]
      · rintro ⟨y, hy, rfl⟩
        refine ⟨τ⁻¹ y, ?_, by simp⟩
        simp only [C, comp, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [(joined_iff_root_eq F hF (τ⁻¹ y) y).mp (preservesComp_inv hτ y), hy]
    have heq_on : ∀ x ∈ C, a (σ₁ x) = a (σ₂ x) := by
      let S := C.image a
      let eC : Fin C.card ≃o C := C.orderIsoOfFin rfl
      have hcard1 : S.card = C.card := by
        show (C.image a).card = C.card
        rw [← himg σ₁ hσ₁]
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        by_contra hne
        simp only [C, Finset.mem_coe, comp, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have hj : joined F x y := (joined_iff_root_eq F hF x y).mpr (hx.trans hy.symm)
        exact canon_imp_good hc₁ x y hne hj hxy
      have hmem_of : ∀ τ : Equiv.Perm (Fin n), preservesComp F τ →
          ∀ t : Fin C.card, a (τ (eC t).1) ∈ S := by
        intro τ hτ t
        change a (τ (eC t).1) ∈ C.image a
        rw [← himg τ hτ]
        exact Finset.mem_image_of_mem (a ∘ τ) (eC t).2
      have hmono_of : ∀ τ : Equiv.Perm (Fin n), canonColor F (a ∘ τ) →
          StrictMono (fun t : Fin C.card => a (τ (eC t).1)) := by
        intro τ hc t₁ t₂ hlt
        have h1 := (eC t₁).2
        have h2 := (eC t₂).2
        simp only [C, comp, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hc (eC t₁).1 (eC t₂).1 (eC.strictMono hlt)
          ((joined_iff_root_eq F hF _ _).mpr (h1.trans h2.symm))
      have he1 := Finset.orderEmbOfFin_unique hcard1 (hmem_of σ₁ hσ₁) (hmono_of σ₁ hc₁)
      have he2 := Finset.orderEmbOfFin_unique hcard1 (hmem_of σ₂ hσ₂) (hmono_of σ₂ hc₂)
      have hfun : (fun t : Fin C.card => a (σ₁ (eC t).1)) = (fun t : Fin C.card => a (σ₂ (eC t).1)) :=
        he1.trans he2.symm
      intro x hx
      have := congrFun hfun (eC.symm ⟨x, hx⟩)
      simpa using this
    intro x hx
    by_contra hne
    have hj : joined F (σ₁ x) (σ₂ x) :=
      Relation.EqvGen.trans _ _ _ (hσ₁ x) (Relation.EqvGen.symm _ _ (hσ₂ x))
    exact ha (σ₁ x) (σ₂ x) hne hj (heq_on x hx)
  ext x
  exact congrArg Fin.val (hρ_eq (root F x) x (mem_comp_root F x))

/-- The cardinality of canonical colorings of `F` is `∏ ρ ∈ roots F, C(b, |comp F ρ|)`. -/
lemma card_canonColor (F : Fin n → Fin n) (hF : IsIncForest F) :
    letI : DecidablePred (canonColor F : (Fin n → Fin b) → Prop) := Classical.decPred _
    (Finset.univ.filter (canonColor F : (Fin n → Fin b) → Prop)).card =
      ∏ ρ ∈ roots F, Nat.choose b (comp F ρ).card := by
  classical
  let Canon := Finset.univ.filter (canonColor F : (Fin n → Fin b) → Prop)
  let Choices := (ρ : roots F) → Finset.powersetCard (comp F ρ.1).card (Finset.univ : Finset (Fin b))
  have hcard_choices : Fintype.card Choices = ∏ ρ ∈ roots F, Nat.choose b (comp F ρ).card := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Finset.prod_coe_sort (roots F) (fun ρ => Nat.choose b (comp F ρ).card)
  rw [← hcard_choices, ← Fintype.card_coe Canon]
  apply Fintype.card_congr
  refine
    { toFun := fun a ρ => ⟨(comp F ρ.1).image a.1, by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        apply Finset.card_image_of_injOn
        have ha : canonColor F a.1 := (Finset.mem_filter.mp a.2).2
        intro x hx y hy hxy
        simp only [Finset.mem_coe, comp, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact by_contra fun hne => canon_imp_good ha x y hne
          ((joined_iff_root_eq F hF x y).mpr (hx.trans hy.symm)) hxy⟩
      invFun := fun S => ⟨fun i =>
        let ρ : roots F := ⟨root F i, root_mem_roots F hF i⟩
        let eC : Fin (comp F ρ.1).card ≃o comp F ρ.1 := (comp F ρ.1).orderIsoOfFin rfl
        let eS : Fin (comp F ρ.1).card ≃o (S ρ).1 :=
          (S ρ).1.orderIsoOfFin (Finset.mem_powersetCard.mp (S ρ).2).2
        (eS (eC.symm ⟨i, mem_comp_root F i⟩)).1, by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro i j hlt hj
        have hr : root F i = root F j := (joined_iff_root_eq F hF i j).mp hj
        have haux : ∀ {ρ₁ ρ₂ : roots F} (hρ : ρ₁ = ρ₂)
            (hi : i ∈ comp F ρ₁.1) (hj' : j ∈ comp F ρ₂.1),
            ((S ρ₁).1.orderIsoOfFin (Finset.mem_powersetCard.mp (S ρ₁).2).2
              (((comp F ρ₁.1).orderIsoOfFin rfl).symm ⟨i, hi⟩)).1 <
            ((S ρ₂).1.orderIsoOfFin (Finset.mem_powersetCard.mp (S ρ₂).2).2
              (((comp F ρ₂.1).orderIsoOfFin rfl).symm ⟨j, hj'⟩)).1 := by
          rintro ρ₁ _ rfl hi hj'
          exact ((S ρ₁).1.orderIsoOfFin _).strictMono
            (((comp F ρ₁.1).orderIsoOfFin rfl).symm.strictMono hlt)
        exact haux (Subtype.ext hr) (mem_comp_root F i) (mem_comp_root F j)⟩
      left_inv := by
        intro a
        ext i
        dsimp
        have ha : canonColor F a.1 := (Finset.mem_filter.mp a.2).2
        let ρ : roots F := ⟨root F i, root_mem_roots F hF i⟩
        let C := comp F ρ.1
        let eC : Fin C.card ≃o C := C.orderIsoOfFin rfl
        let S := C.image a.1
        have hinj : Set.InjOn a.1 (C : Set (Fin n)) := by
          intro x hx y hy hxy
          simp only [C, Finset.mem_coe, comp, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          exact by_contra fun hne => canon_imp_good ha x y hne
            ((joined_iff_root_eq F hF x y).mpr (hx.trans hy.symm)) hxy
        have hcard : S.card = C.card := Finset.card_image_of_injOn hinj
        have hmono : StrictMono (fun t : Fin C.card => a.1 (eC t).1) := by
          intro t1 t2 hlt
          have h1 := (eC t1).2
          have h2 := (eC t2).2
          simp only [C, comp, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact ha _ _ (eC.strictMono hlt) ((joined_iff_root_eq F hF _ _).mpr (h1.trans h2.symm))
        have hfeq := Finset.orderEmbOfFin_unique hcard (fun t => Finset.mem_image_of_mem _ (eC t).2) hmono
        have := congrFun hfeq (eC.symm ⟨i, mem_comp_root F i⟩)
        have hval : a.1 i = (S.orderEmbOfFin hcard (eC.symm ⟨i, mem_comp_root F i⟩)) := by
          simpa using this
        exact congrArg Fin.val hval.symm
      right_inv := by
        intro S
        funext ρ
        apply Subtype.ext
        ext v
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨i, hi, rfl⟩
          dsimp
          have hr : root F i = ρ.1 := (Finset.mem_filter.mp hi).2
          have haux : ∀ {ρ₁ ρ₂ : roots F} (hρ : ρ₁ = ρ₂) (hi' : i ∈ comp F ρ₁.1),
              ((S ρ₁).1.orderIsoOfFin (Finset.mem_powersetCard.mp (S ρ₁).2).2
                (((comp F ρ₁.1).orderIsoOfFin rfl).symm ⟨i, hi'⟩)).1 ∈ (S ρ₂).1 := by
            rintro ρ₁ _ rfl hi'
            exact ((S ρ₁).1.orderIsoOfFin _ _).2
          exact haux (Subtype.ext hr) (mem_comp_root F i)
        · intro hv
          let eC : Fin (comp F ρ.1).card ≃o comp F ρ.1 := (comp F ρ.1).orderIsoOfFin rfl
          let eS : Fin (comp F ρ.1).card ≃o (S ρ).1 :=
            (S ρ).1.orderIsoOfFin (Finset.mem_powersetCard.mp (S ρ).2).2
          let t := eS.symm ⟨v, hv⟩
          let i := eC t
          refine ⟨i.1, i.2, ?_⟩
          dsimp
          have hr : root F i.1 = ρ.1 := (Finset.mem_filter.mp i.2).2
          have haux : ∀ {ρ₁ ρ₂ : roots F} (hρ : ρ₁ = ρ₂) (hi' : i.1 ∈ comp F ρ₁.1) (hi2 : i.1 ∈ comp F ρ₂.1),
              ((S ρ₁).1.orderIsoOfFin (Finset.mem_powersetCard.mp (S ρ₁).2).2
                (((comp F ρ₁.1).orderIsoOfFin rfl).symm ⟨i.1, hi'⟩)).1 =
              ((S ρ₂).1.orderIsoOfFin (Finset.mem_powersetCard.mp (S ρ₂).2).2
                (((comp F ρ₂.1).orderIsoOfFin rfl).symm ⟨i.1, hi2⟩)).1 := by
            rintro ρ₁ _ rfl hi' hi2
            rfl
          have h1 := haux (ρ₁ := ⟨root F i.1, root_mem_roots F hF i.1⟩) (ρ₂ := ρ)
            (Subtype.ext hr) (mem_comp_root F i.1) i.2
          exact h1.trans (by change (eS (eC.symm i)).1 = v; simp [i, t]) }

/-- Dimension of `signedSubmodule F` is `w * ∏ ρ ∈ roots F, C(b, |comp F ρ|)`. -/
lemma finrank_signedSubmodule (F : Fin n → Fin n) (hF : IsIncForest F) :
    Module.finrank k (signedSubmodule (k := k) (b := b) (w := w) F) =
      w * ∏ ρ ∈ roots F, Nat.choose b (comp F ρ).card := by
  classical
  let Canon := Finset.univ.filter (canonColor F : (Fin n → Fin b) → Prop)
  let e : signedSubmodule (k := k) (b := b) (w := w) F ≃ₗ[k] (Fin w → Canon → k) :=
    { toFun := fun x u a => x.1 u a.1
      invFun := fun f => ⟨fun u a =>
        if h : goodColor F a then
          let σ := Classical.choose (exists_canon_perm F hF h)
          let hσ := Classical.choose_spec (exists_canon_perm F hF h)
          (Equiv.Perm.sign σ : k) * f u ⟨a ∘ σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.2⟩⟩
        else 0, by
        intro i j hne hj u a
        have hgood_iff : goodColor F (a ∘ Equiv.swap i j) ↔ goodColor F a := by
          constructor
          · intro h x y hxy hjxy heq
            have h1 := h (Equiv.swap i j x) (Equiv.swap i j y)
              (Equiv.swap i j |>.injective.ne hxy)
              (Relation.EqvGen.trans _ _ _ (preservesComp_swap hj x)
                (Relation.EqvGen.trans _ _ _ hjxy (Relation.EqvGen.symm _ _ (preservesComp_swap hj y))))
            simp only [Function.comp_apply, Equiv.swap_apply_self] at h1
            exact h1 heq
          · intro h x y hxy hjxy heq
            have h1 := h (Equiv.swap i j x) (Equiv.swap i j y)
              (Equiv.swap i j |>.injective.ne hxy)
              (Relation.EqvGen.trans _ _ _ (preservesComp_swap hj x)
                (Relation.EqvGen.trans _ _ _ hjxy (Relation.EqvGen.symm _ _ (preservesComp_swap hj y))))
            exact h1 heq
        by_cases h : goodColor F a
        · have h' : goodColor F (a ∘ Equiv.swap i j) := hgood_iff.mpr h
          dsimp
          rw [dite_eq_left h', dite_eq_left h]
          let σ := Classical.choose (exists_canon_perm F hF h)
          let hσ := Classical.choose_spec (exists_canon_perm F hF h)
          let σ' := Classical.choose (exists_canon_perm F hF h')
          let hσ' := Classical.choose_spec (exists_canon_perm F hF h')
          have huniq : Equiv.swap i j * σ' = σ := by
            apply canon_perm_unique F hF h
            · exact preservesComp_mul (preservesComp_swap hj) hσ'.1
            · exact hσ'.2
            · exact hσ.1
            · exact hσ.2
          have hcomp : (a ∘ Equiv.swap i j) ∘ σ' = a ∘ σ := by
            funext y
            change a (Equiv.swap i j (σ' y)) = a (σ y)
            rw [← huniq]; rfl
          have hsign : (Equiv.Perm.sign σ' : ℤ) = -(Equiv.Perm.sign σ : ℤ) := by
            have := congrArg Equiv.Perm.sign huniq
            rw [map_mul, Equiv.Perm.sign_swap hne] at this
            have h1 := congrArg (fun u : ℤˣ => (u : ℤ)) this
            simp only [Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul] at h1
            linarith
          have hsign_k : (Equiv.Perm.sign σ' : k) = -(Equiv.Perm.sign σ : k) := by
            have := congrArg (fun z : ℤ => (z : k)) hsign
            simpa using this
          have hsub_eq : (⟨(a ∘ Equiv.swap i j) ∘ σ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ'.2⟩⟩ : Canon) =
              ⟨a ∘ σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.2⟩⟩ :=
            Subtype.ext hcomp
          rw [hsub_eq, hsign_k]
          ring
        · have h' : ¬ goodColor F (a ∘ Equiv.swap i j) := fun hc => h (hgood_iff.mp hc)
          dsimp
          rw [dite_eq_right h', dite_eq_right h]
          ring⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := by
        intro x
        apply Subtype.ext
        funext u a
        dsimp
        by_cases h : goodColor F a
        · rw [dite_eq_left h]
          let σ := Classical.choose (exists_canon_perm F hF h)
          let hσ := Classical.choose_spec (exists_canon_perm F hF h)
          rw [signed_comp_perm x.2 σ hσ.1 u a, ← mul_assoc]
          have hs : (Equiv.Perm.sign σ : k) * (Equiv.Perm.sign σ : k) = 1 := by
            have h1 : ((Equiv.Perm.sign σ * Equiv.Perm.sign σ : ℤˣ) : ℤ) = 1 := by
              rw [Int.units_mul_self]; rfl
            rw [Units.val_mul] at h1
            exact_mod_cast h1
          rw [hs, one_mul]
        · rw [dite_eq_right h]
          exact (signed_eq_zero_of_not_good x.2 h u).symm
      right_inv := by
        intro f
        funext u a
        have ha : canonColor F a.1 := (Finset.mem_filter.mp a.2).2
        have h : goodColor F a.1 := canon_imp_good ha
        dsimp
        rw [dite_eq_left h]
        let σ := Classical.choose (exists_canon_perm F hF h)
        let hσ := Classical.choose_spec (exists_canon_perm F hF h)
        have hσ1 : σ = 1 := canon_perm_unique F hF h hσ.1 hσ.2 (preservesComp_one F) ha
        have hsub : (⟨a.1 ∘ σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.2⟩⟩ : Canon) = a :=
          Subtype.ext (by change a.1 ∘ σ = a.1; rw [hσ1]; rfl)
        rw [hsub]
        change (Equiv.Perm.sign σ : k) * f u a = f u a
        rw [hσ1]
        simp }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_coe, smul_eq_mul, mul_one]
  exact congrArg (w * ·) (card_canonColor F hF)

end SignedSubmodule

section Counting

lemma mem_foldr_union {α : Type*} [DecidableEq α] (Bs : List (Finset α)) (x : α) :
    x ∈ Bs.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ Bs, x ∈ B := by
  induction Bs with
  | nil => simp
  | cons B Cs ih => simp [ih]

lemma list_sum_flatMap_fin {b : ℕ} (f : Fin b → List ℕ) :
    ((List.finRange b).flatMap f).sum = ∑ j : Fin b, (f j).sum := by
  have : ∀ (L : List (Fin b)), (L.flatMap f).sum = (L.map (fun j => (f j).sum)).sum := by
    intro L; induction L with
    | nil => simp
    | cons a as ih => simp [ih]
  rw [this, Fin.sum_univ_def]

lemma list_length_flatMap_fin {b : ℕ} (f : Fin b → List ℕ) :
    ((List.finRange b).flatMap f).length = ∑ j : Fin b, (f j).length := by
  have : ∀ (L : List (Fin b)), (L.flatMap f).length = (L.map (fun j => (f j).length)).sum := by
    intro L; induction L with
    | nil => simp
    | cons a as ih => simp [ih]
  rw [this, Fin.sum_univ_def]

lemma list_prod_flatMap_fin {b : ℕ} (f : Fin b → List ℕ) :
    ((List.finRange b).flatMap f).prod = ∏ j : Fin b, (f j).prod := by
  have : ∀ (L : List (Fin b)), (L.flatMap f).prod = (L.map (fun j => (f j).prod)).prod := by
    intro L; induction L with
    | nil => simp
    | cons a as ih => simp [ih]
  rw [this, Fin.prod_univ_def]

lemma list_count_flatMap_fin {b : ℕ} (c : ℕ) (f : Fin b → List ℕ) :
    ((List.finRange b).flatMap f).count c = ∑ j : Fin b, (f j).count c := by
  have : ∀ (L : List (Fin b)), (L.flatMap f).count c = (L.map (fun j => (f j).count c)).sum := by
    intro L; induction L with
    | nil => simp
    | cons a as ih => simp [ih, List.count_append]
  rw [this, Fin.sum_univ_def]

lemma list_count_map_eq_length_filter {α β : Type*} [BEq β] (L : List α) (f : α → β) (c : β) :
    (L.map f).count c = (L.filter (fun x => f x == c)).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.count_cons, List.filter_cons, ih]
    by_cases h : f a == c
    · simp [h, Nat.add_comm]
    · simp [h]


/-- Ordered partitions of a finset `s` with specified block sizes `cs`. -/
def ordParts {α : Type*} [DecidableEq α] (s : Finset α) : List ℕ → Finset (List (Finset α))
  | [] => if s = ∅ then {[]} else ∅
  | c :: cs => (s.powersetCard c).biUnion fun B =>
      (ordParts (s \ B) cs).image (B :: ·)

lemma card_ordParts {α : Type*} [DecidableEq α] (s : Finset α) (cs : List ℕ)
    (hsum : cs.sum = s.card) :
    (ordParts s cs).card * (cs.map Nat.factorial).prod = Nat.factorial s.card := by
  induction cs generalizing s with
  | nil =>
    simp only [List.sum_nil] at hsum
    have hs : s = ∅ := Finset.card_eq_zero.mp hsum.symm
    subst hs
    simp [ordParts]
  | cons c cs ih =>
    simp only [List.sum_cons] at hsum
    have hle : c ≤ s.card := by omega
    unfold ordParts
    rw [Finset.card_biUnion]
    · have hterm : ∀ B ∈ s.powersetCard c,
          ((ordParts (s \ B) cs).image (B :: ·)).card * (cs.map Nat.factorial).prod =
            Nat.factorial (s.card - c) := by
        intro B hB
        rw [Finset.mem_powersetCard] at hB
        rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
        have hc : (s \ B).card = s.card - c := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB.1, hB.2]
        rw [← hc]
        exact ih (s \ B) (by omega)
      simp only [List.map_cons, List.prod_cons]
      rw [Finset.sum_mul]
      have hsc : ∑ B ∈ s.powersetCard c,
          ((ordParts (s \ B) cs).image (B :: ·)).card * (c.factorial * (cs.map Nat.factorial).prod) =
        ∑ _B ∈ s.powersetCard c, c.factorial * (s.card - c).factorial := by
        apply Finset.sum_congr rfl
        intro B hB
        rw [show ((ordParts (s \ B) cs).image (B :: ·)).card * (c.factorial * (cs.map Nat.factorial).prod) =
          c.factorial * (((ordParts (s \ B) cs).image (B :: ·)).card * (cs.map Nat.factorial).prod) by ring]
        rw [hterm B hB]
      rw [hsc, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      rw [show Nat.choose s.card c * (c.factorial * (s.card - c).factorial) =
        Nat.choose s.card c * c.factorial * (s.card - c).factorial by ring]
      exact Nat.choose_mul_factorial_mul_factorial hle
    · intro B₁ _ B₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro L h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, heq⟩ := h2
      exact hne (List.cons.inj heq).1.symm

lemma mem_ordParts_iff {α : Type*} [DecidableEq α] (s : Finset α) (cs : List ℕ)
    (Bs : List (Finset α)) :
    Bs ∈ ordParts s cs ↔
      Bs.map Finset.card = cs ∧
      Bs.Pairwise Disjoint ∧
      Bs.foldr (· ∪ ·) ∅ = s := by
  induction cs generalizing s Bs with
  | nil =>
    cases Bs with
    | nil =>
      unfold ordParts
      by_cases hs : s = ∅ <;> simp [hs, eq_comm]
    | cons B Bs =>
      unfold ordParts
      by_cases hs : s = ∅ <;> simp [hs]
  | cons c cs ih =>
    cases Bs with
    | nil =>
      simp [ordParts]
    | cons B Bs =>
      simp only [ordParts, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image,
        List.map_cons, List.cons.injEq, List.pairwise_cons, List.foldr_cons]
      constructor
      · rintro ⟨B', ⟨hB'sub, hB'card⟩, Bs', hBs', hcons⟩
        obtain ⟨rfl, rfl⟩ := hcons
        rw [ih] at hBs'
        obtain ⟨hmap, hpw, hunion⟩ := hBs'
        refine ⟨⟨hB'card, hmap⟩, ⟨?_, hpw⟩, ?_⟩
        · intro B₂ hB₂
          have hsub : B₂ ⊆ s \ B' := by
            rw [← hunion]
            intro x hx
            exact (mem_foldr_union Bs' x).mpr ⟨B₂, hB₂, hx⟩
          exact Finset.disjoint_left.mpr fun x hxB hxB₂ =>
            (Finset.mem_sdiff.mp (hsub hxB₂)).2 hxB
        · rw [hunion, Finset.union_sdiff_of_subset hB'sub]
      · rintro ⟨⟨hBcard, hmap⟩, ⟨hdisj, hpw⟩, hunion⟩
        have hBsub : B ⊆ s := by
          rw [← hunion]; exact Finset.subset_union_left
        refine ⟨B, ⟨hBsub, hBcard⟩, Bs, ?_, rfl, rfl⟩
        rw [ih]
        refine ⟨hmap, hpw, ?_⟩
        have hdisj_union : Disjoint B (Bs.foldr (· ∪ ·) ∅) := by
          rw [Finset.disjoint_left]
          intro x hxB hxU
          obtain ⟨B₂, hB₂, hxB₂⟩ := (mem_foldr_union Bs x).mp hxU
          exact Finset.disjoint_left.mp (hdisj B₂ hB₂) hxB hxB₂
        rw [← hunion, Finset.union_sdiff_cancel_left hdisj_union]

/-- Increasing trees on a nonempty finset `B ⊆ Fin n` have cardinality `(|B| - 1)!`. -/
lemma card_incTrees_fin (q : ℕ) (hq : 0 < q) :
    let T := {f : Fin q → Fin q // (∀ i, f i ≤ i) ∧ ∀ i, 0 < i.val → f i < i}
    Fintype.card T = Nat.factorial (q - 1) := by
  classical
  cases q with
  | zero => omega
  | succ m =>
    let T := {f : Fin (m + 1) → Fin (m + 1) // (∀ i, f i ≤ i) ∧ ∀ i, 0 < i.val → f i < i}
    let P := ∀ i : Fin (m + 1), {j : Fin (m + 1) // j ≤ i ∧ (0 < i.val → j < i)}
    have heq : T ≃ P :=
      { toFun := fun f i => ⟨f.1 i, f.2.1 i, f.2.2 i⟩
        invFun := fun g => ⟨fun i => (g i).1, fun i => (g i).2.1, fun i => (g i).2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine (Fintype.card_congr heq).trans ?_
    rw [Fintype.card_pi]
    have hfib : ∀ i : Fin (m + 1),
        Fintype.card {j : Fin (m + 1) // j ≤ i ∧ (0 < i.val → j < i)} =
          if i.val = 0 then 1 else i.val := by
      intro i
      split_ifs with h0
      · have hc_eq : Fintype.card {j : Fin (m + 1) // j ≤ i ∧ (0 < i.val → j < i)} =
            Fintype.card {j : Fin (m + 1) // j = i} := by
          apply Fintype.card_congr
          refine Equiv.subtypeEquivRight fun j => ?_
          constructor
          · intro hj
            apply Fin.ext
            have : j.val ≤ i.val := hj.1
            omega
          · rintro rfl
            exact ⟨le_rfl, fun h => by omega⟩
        rw [hc_eq]
        exact Fintype.card_subtype_eq i
      · have hpos : 0 < i.val := Nat.pos_of_ne_zero h0
        have : Fintype.card {j : Fin (m + 1) // j ≤ i ∧ (0 < i.val → j < i)} =
            Fintype.card (Fin i.val) := by
          apply Fintype.card_congr
          refine
            { toFun := fun j => ⟨j.1.val, j.2.2 hpos⟩
              invFun := fun t => ⟨⟨t.val, lt_trans t.isLt i.isLt⟩, le_of_lt t.isLt, fun _ => t.isLt⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [this, Fintype.card_fin]
    simp_rw [hfib, Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, one_mul, Fin.val_succ, Nat.succ_ne_zero]
    have hpf : ∀ k : ℕ, ∏ i : Fin k, (i.val + 1) = Nat.factorial k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.factorial_succ, mul_comm]
    rw [hpf]
    simp

/-- Forests compatible with an ordered partition `Bs` of `Finset.univ`:
increasing parent map staying inside each block `B ∈ Bs`, with a unique fixed point in each `B`. -/
noncomputable def compatForests {n : ℕ} (Bs : List (Finset (Fin n))) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun F =>
    (∀ j, F j ≤ j) ∧
    ∀ B ∈ Bs, (∀ x ∈ B, F x ∈ B) ∧ ∀ x ∈ B, F x = x → ∀ y ∈ B, x ≤ y


lemma mem_compatForests_iff {n : ℕ} {Bs : List (Finset (Fin n))} {F : Fin n → Fin n} :
    F ∈ compatForests Bs ↔
      (∀ j, F j ≤ j) ∧
      ∀ B ∈ Bs, (∀ x ∈ B, F x ∈ B) ∧ ∀ x ∈ B, F x = x → ∀ y ∈ B, x ≤ y := by
  unfold compatForests
  simp

set_option maxHeartbeats 800000 in
lemma card_compatForests {n : ℕ} (Bs : List (Finset (Fin n)))
    (hpw : Bs.Pairwise Disjoint)
    (hcov : Bs.foldr (· ∪ ·) ∅ = Finset.univ)
    (hne : ∀ B ∈ Bs, B.Nonempty) :
    (compatForests Bs).card = (Bs.map (fun B => Nat.factorial (B.card - 1))).prod := by
  classical
  -- Bijection between `compatForests Bs` and choosing an increasing tree on each block `B ∈ Bs`.
  let Tree (B : Finset (Fin n)) :=
    {f : Fin B.card → Fin B.card // (∀ i, f i ≤ i) ∧ ∀ i, 0 < i.val → f i < i}
  have htree_card : ∀ B ∈ Bs, Fintype.card (Tree B) = Nat.factorial (B.card - 1) :=
    fun B hB => card_incTrees_fin B.card (Finset.card_pos.mpr (hne B hB))
  have hmem_uniq : ∀ x : Fin n, ∃! i : Fin Bs.length, x ∈ Bs[i] := by
    intro x
    have hx : x ∈ Bs.foldr (· ∪ ·) ∅ := by rw [hcov]; exact Finset.mem_univ x
    obtain ⟨B, hB, hxB⟩ := (mem_foldr_union Bs x).mp hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB
    have hex : ∃ i : Fin Bs.length, x ∈ Bs[i] := ⟨⟨k, hk⟩, hxB⟩
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hji
    have hdisj : Disjoint Bs[i] Bs[j] := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hpw j.val i.val j.isLt i.isLt hlt).symm
      · exact List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hgt
    exact Finset.disjoint_left.mp hdisj hi hj
  let e : compatForests Bs ≃ (∀ i : Fin Bs.length, Tree Bs[i]) :=
    { toFun := fun F i =>
        let B := Bs[i]
        let eB : Fin B.card ≃o B := B.orderIsoOfFin rfl
        have hF := mem_compatForests_iff.mp F.2
        have hBmem : B ∈ Bs := List.getElem_mem i.isLt
        ⟨fun t => eB.symm ⟨F.1 (eB t).1, (hF.2 B hBmem).1 _ (eB t).2⟩, by
          intro t
          apply eB.le_iff_le.mp
          change (eB (eB.symm ⟨F.1 (eB t).1, (hF.2 B hBmem).1 _ (eB t).2⟩)).1 ≤ (eB t).1
          rw [eB.apply_symm_apply]
          exact hF.1 (eB t).1, by
          intro t ht
          apply eB.lt_iff_lt.mp
          change (eB (eB.symm ⟨F.1 (eB t).1, (hF.2 B hBmem).1 _ (eB t).2⟩)).1 < (eB t).1
          rw [eB.apply_symm_apply]
          have hle : F.1 (eB t).1 ≤ (eB t).1 := hF.1 (eB t).1
          apply lt_of_le_of_ne hle
          intro heq
          have hmin := (hF.2 B hBmem).2 (eB t).1 (eB t).2 heq (eB ⟨0, lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩).1 (eB _).2
          have := eB.le_iff_le.mp hmin
          change t.val ≤ 0 at this
          omega⟩
      invFun := fun g =>
        ⟨fun x =>
          let i := Classical.choose (hmem_uniq x)
          let hi := (Classical.choose_spec (hmem_uniq x)).1
          let eB : Fin Bs[i].card ≃o Bs[i] := Bs[i].orderIsoOfFin rfl
          (eB ((g i).1 (eB.symm ⟨x, hi⟩))).1, by
        rw [mem_compatForests_iff]
        refine ⟨?_, ?_⟩
        · intro x
          dsimp
          let i := Classical.choose (hmem_uniq x)
          let hi := (Classical.choose_spec (hmem_uniq x)).1
          let eB : Fin Bs[i].card ≃o Bs[i] := Bs[i].orderIsoOfFin rfl
          have hle := (g i).2.1 (eB.symm ⟨x, hi⟩)
          have hmono : eB ((g i).1 (eB.symm ⟨x, hi⟩)) ≤ eB (eB.symm ⟨x, hi⟩) := eB.monotone hle
          rw [eB.apply_symm_apply] at hmono
          exact hmono
        · intro B hB
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB
          let i : Fin Bs.length := ⟨k, hk⟩
          have hchoose_eq : ∀ x (hx : x ∈ Bs[i]), Classical.choose (hmem_uniq x) = i := fun x hx =>
            ((Classical.choose_spec (hmem_uniq x)).2 i hx).symm
          constructor
          · intro x hx
            dsimp
            have hi := hchoose_eq x hx
            have haux : ∀ (j : Fin Bs.length) (hji : j = i) (hxj : x ∈ Bs[j]),
                ((Bs[j].orderIsoOfFin rfl) ((g j).1 ((Bs[j].orderIsoOfFin rfl).symm ⟨x, hxj⟩))).1 ∈ Bs[i] := by
              rintro _ rfl hxj
              exact ((Bs[i].orderIsoOfFin rfl) _).2
            exact haux (Classical.choose (hmem_uniq x)) hi (Classical.choose_spec (hmem_uniq x)).1
          · intro x hx hfix y hy
            dsimp at hfix
            have hi := hchoose_eq x hx
            have haux : ∀ (j : Fin Bs.length) (hji : j = i) (hxj : x ∈ Bs[j]),
                ((Bs[j].orderIsoOfFin rfl) ((g j).1 ((Bs[j].orderIsoOfFin rfl).symm ⟨x, hxj⟩))).1 = x →
                x ≤ y := by
              rintro _ rfl hxj hf
              let eB : Fin Bs[i].card ≃o Bs[i] := Bs[i].orderIsoOfFin rfl
              let t := eB.symm ⟨x, hxj⟩
              have ht0 : t.val = 0 := by
                by_contra hne0
                have hlt := (g i).2.2 t (Nat.pos_of_ne_zero hne0)
                have hlt' := eB.strictMono hlt
                change ((eB ((g i).1 t)).1 : Fin n) < (eB t).1 at hlt'
                simp [t] at hlt'
                exact (ne_of_lt hlt') hf
              have hle : t ≤ eB.symm ⟨y, hy⟩ := by
                change t.val ≤ _; omega
              have := eB.monotone hle
              simpa [t] using this
            exact haux (Classical.choose (hmem_uniq x)) hi (Classical.choose_spec (hmem_uniq x)).1 hfix⟩
      left_inv := by
        intro F
        apply Subtype.ext
        funext x
        dsimp
        let i := Classical.choose (hmem_uniq x)
        let hi := (Classical.choose_spec (hmem_uniq x)).1
        let eB : Fin Bs[i].card ≃o Bs[i] := Bs[i].orderIsoOfFin rfl
        simp [Finset.orderEmbOfFin]
      right_inv := by
        intro g
        funext i
        apply Subtype.ext
        funext t
        dsimp
        let eB : Fin Bs[i].card ≃o Bs[i] := Bs[i].orderIsoOfFin rfl
        let x := (eB t).1
        have hx : x ∈ Bs[i] := (eB t).2
        have hi : Classical.choose (hmem_uniq x) = i :=
          ((Classical.choose_spec (hmem_uniq x)).2 i hx).symm
        have haux : ∀ (j : Fin Bs.length) (hji : j = i) (hxj : x ∈ Bs[j]),
            eB.symm ⟨((Bs[j].orderIsoOfFin rfl) ((g j).1 ((Bs[j].orderIsoOfFin rfl).symm ⟨x, hxj⟩))).1, by
              cases hji; exact ((Bs[i].orderIsoOfFin rfl) _).2⟩ = (g i).1 t := by
          rintro j rfl hxj
          change eB.symm (eB ((g j).1 (eB.symm (eB t)))) = (g j).1 t
          simp
        exact haux (Classical.choose (hmem_uniq x)) hi (Classical.choose_spec (hmem_uniq x)).1 }
  rw [← Fintype.card_coe (compatForests Bs), Fintype.card_congr e, Fintype.card_pi]
  have hpc : ∏ i : Fin Bs.length, Fintype.card (Tree Bs[i]) =
      ∏ i : Fin Bs.length, Nat.factorial (Bs[i].card - 1) :=
    Finset.prod_congr rfl (fun i _ => htree_card Bs[i] (List.getElem_mem i.isLt))
  rw [hpc]
  have hlp : ∀ (L : List ℕ), ∏ i : Fin L.length, L[i] = L.prod := by
    intro L; induction L with
    | nil => simp
    | cons a as ih => simp [Fin.prod_univ_succ, ih]
  have hmap_len : (Bs.map (fun B => Nat.factorial (B.card - 1))).length = Bs.length := List.length_map _
  rw [← hlp (Bs.map (fun B => Nat.factorial (B.card - 1)))]
  exact Fintype.prod_equiv (finCongr hmap_len.symm) _ _ (fun j => by simp)

/-- Count duplicate-free lists of elements of `s` with sizes matching `cs`. -/
def ordLists {α : Type*} [DecidableEq α] (s : Finset α) (sz : α → ℕ) : List ℕ → Finset (List α)
  | [] => if s = ∅ then {[]} else ∅
  | c :: cs => (s.filter (fun x => sz x = c)).biUnion fun x =>
      (ordLists (s.erase x) sz cs).image (x :: ·)

lemma card_ordLists_of_counts {α : Type*} [DecidableEq α] (s : Finset α) (sz : α → ℕ)
    (cs : List ℕ) (h : ∀ c, cs.count c = (s.filter (fun x => sz x = c)).card) :
    (ordLists s sz cs).card = ∏ c ∈ cs.toFinset, Nat.factorial (cs.count c) := by
  induction cs generalizing s with
  | nil =>
    have hs : s = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have := h (sz x)
      simp only [List.count_nil] at this
      have hpos : 0 < (s.filter (fun y => sz y = sz x)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      omega
    subst hs
    simp [ordLists]
  | cons c₀ cs ih =>
    unfold ordLists
    rw [Finset.card_biUnion]
    · have hT : (s.filter (fun x => sz x = c₀)).card = cs.count c₀ + 1 := by
        have := h c₀
        simp only [List.count_cons_self] at this
        omega
      have hterm : ∀ x ∈ s.filter (fun x => sz x = c₀),
          ((ordLists (s.erase x) sz cs).image (x :: ·)).card =
            ∏ c ∈ cs.toFinset, Nat.factorial (cs.count c) := by
        intro x hx
        rw [Finset.card_image_of_injective _ (fun _ _ heq => (List.cons.inj heq).2)]
        apply ih (s.erase x)
        intro c
        have hx' := Finset.mem_filter.mp hx
        have hc := h c
        by_cases hcc : c = c₀
        · subst hcc
          simp only [List.count_cons_self] at hc
          have hfilt : (s.erase x).filter (fun y => sz y = c) =
              (s.filter (fun y => sz y = c)).erase x := by
            ext y; simp [and_comm, and_left_comm]
          rw [hfilt, Finset.card_erase_of_mem hx]
          omega
        · simp only [List.count_cons_of_ne (Ne.symm hcc)] at hc
          have hfilt : (s.erase x).filter (fun y => sz y = c) =
              s.filter (fun y => sz y = c) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hy⟩, hsz⟩; exact ⟨hy, hsz⟩
            · rintro ⟨hy, hsz⟩
              refine ⟨⟨?_, hy⟩, hsz⟩
              intro rfl; exact hcc (hsz.symm.trans hx'.2)
          rw [hfilt, hc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hT]
      rw [List.toFinset_cons]
      by_cases hmem : c₀ ∈ cs.toFinset
      · rw [Finset.insert_eq_of_mem hmem]
        rw [← Finset.mul_prod_erase cs.toFinset (fun c => Nat.factorial ((c₀ :: cs).count c)) hmem]
        rw [← Finset.mul_prod_erase cs.toFinset (fun c => Nat.factorial (cs.count c)) hmem]
        simp only [List.count_cons_self, Nat.factorial_succ]
        have hrest : ∏ c ∈ cs.toFinset.erase c₀, Nat.factorial ((c₀ :: cs).count c) =
            ∏ c ∈ cs.toFinset.erase c₀, Nat.factorial (cs.count c) :=
          Finset.prod_congr rfl fun c hc => by
            rw [List.count_cons_of_ne (Ne.symm (Finset.ne_of_mem_erase hc))]
        rw [hrest]
        ring
      · rw [Finset.prod_insert hmem]
        have hcnt0 : cs.count c₀ = 0 := List.count_eq_zero.mpr (by simpa using hmem)
        simp only [List.count_cons_self, hcnt0, zero_add, Nat.factorial_one, one_mul]
        exact Finset.prod_congr rfl fun c hc => by
          rw [List.count_cons_of_ne (Ne.symm (fun heq => hmem (by rwa [← heq])))]
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro L h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, heq⟩ := h2
      exact hne (List.cons.inj heq).1.symm

lemma mem_ordLists_iff {α : Type*} [DecidableEq α] (s : Finset α) (sz : α → ℕ)
    (cs : List ℕ) (L : List α) :
    L ∈ ordLists s sz cs ↔ L.map sz = cs ∧ L.Nodup ∧ L.toFinset = s := by
  induction cs generalizing s L with
  | nil =>
    cases L with
    | nil =>
      unfold ordLists
      by_cases hs : s = ∅ <;> simp [hs, eq_comm]
    | cons x xs =>
      unfold ordLists
      by_cases hs : s = ∅ <;> simp [hs]
  | cons c cs ih =>
    cases L with
    | nil => simp [ordLists]
    | cons x xs =>
      simp only [ordLists, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
        List.map_cons, List.cons.injEq, List.nodup_cons, List.toFinset_cons]
      constructor
      · rintro ⟨x', ⟨hx's, hsz⟩, xs', hxs', hcons⟩
        obtain ⟨rfl, rfl⟩ := hcons
        rw [ih] at hxs'
        obtain ⟨hmap, hnd, hfin⟩ := hxs'
        refine ⟨⟨hsz, hmap⟩, ⟨?_, hnd⟩, ?_⟩
        · intro hxmem
          have : x' ∈ s.erase x' := by rw [← hfin]; simpa using hxmem
          exact (Finset.notMem_erase x' s) this
        · rw [hfin, Finset.insert_erase hx's]
      · rintro ⟨⟨hsz, hmap⟩, ⟨hxnot, hnd⟩, hfin⟩
        have hxs : x ∈ s := by rw [← hfin]; simp
        refine ⟨x, ⟨hxs, hsz⟩, xs, ?_, rfl, rfl⟩
        rw [ih]
        refine ⟨hmap, hnd, ?_⟩
        rw [← hfin, Finset.erase_insert (by simpa using hxnot)]

/-- For a fixed increasing forest `F` with `roots F` having component sizes matching `cs`,
the number of ordered partitions `Bs ∈ ordParts Finset.univ cs` compatible with `F` is
`∏ c ∈ cs.toFinset, (cs.count c)!`. -/
lemma card_compat_ordParts_of_forest {n : ℕ} (F : Fin n → Fin n) (hF : IsIncForest F)
    (cs : List ℕ)
    (hcnt : ∀ c, cs.count c = ((roots F).filter (fun ρ => (comp F ρ).card = c)).card) :
    ((ordParts (Finset.univ : Finset (Fin n)) cs).filter (fun Bs => F ∈ compatForests Bs)).card =
      ∏ c ∈ cs.toFinset, Nat.factorial (cs.count c) := by
  classical
  rw [← card_ordLists_of_counts (roots F) (fun ρ => (comp F ρ).card) cs hcnt]
  symm
  apply Finset.card_bij (fun (L : List (Fin n)) _ => L.map (comp F))
  · intro L hL
    rw [mem_ordLists_iff] at hL
    obtain ⟨hmap, hnd, hfin⟩ := hL
    rw [Finset.mem_filter, mem_ordParts_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [List.map_map]; exact hmap
    · have hpw : (L.map (comp F)).Pairwise Disjoint :=
        List.pairwise_map.mpr (hnd.imp_of_mem fun {ρ₁ ρ₂} h1 h2 hne =>
          comp_disjoint F (by rw [← hfin]; simpa using h1) (by rw [← hfin]; simpa using h2) hne)
      exact hpw
    · have : (L.map (comp F)).foldr (· ∪ ·) ∅ = (roots F).biUnion (comp F) := by
        ext x
        simp only [Finset.mem_biUnion, ← hfin, List.mem_toFinset]
        clear hmap hnd hfin hcnt
        induction L with
        | nil => simp
        | cons ρ ρs ih =>
          simp only [List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons]
          rw [ih]
          constructor
          · rintro (h | ⟨r, hr, hx⟩)
            · exact ⟨ρ, Or.inl rfl, h⟩
            · exact ⟨r, Or.inr hr, hx⟩
          · rintro ⟨r, rfl | hr, hx⟩
            · exact Or.inl hx
            · exact Or.inr ⟨r, hr, hx⟩
      rw [this, biUnion_comp F hF]
    · rw [mem_compatForests_iff]
      refine ⟨hF, ?_⟩
      intro B hB
      obtain ⟨ρ, hρL, rfl⟩ := List.mem_map.mp hB
      have hρ : ρ ∈ roots F := by rw [← hfin]; simpa using hρL
      constructor
      · intro x hx
        simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [root_comp_self F hF x, hx]
      · intro x hx hfix y hy
        simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have hxρ : x = ρ := by rw [← hx, root_eq_of_fix hfix]
        subst hxρ
        rw [root_eq_min_comp F hF hρ]
        exact Finset.min'_le _ y (by simpa [comp] using hy)
  · intro L₁ hL₁ L₂ hL₂ heq
    rw [mem_ordLists_iff] at hL₁ hL₂
    have hcomp_inj : ∀ {ρ₁ ρ₂ : Fin n}, ρ₁ ∈ roots F → ρ₂ ∈ roots F →
        comp F ρ₁ = comp F ρ₂ → ρ₁ = ρ₂ := by
      intro ρ₁ ρ₂ h1 h2 hc
      rw [root_eq_min_comp F hF h1, root_eq_min_comp F hF h2]
      apply le_antisymm
      · exact Finset.min'_le _ _ (by rw [hc]; exact Finset.min'_mem _ (comp_nonempty_of_root h2))
      · exact Finset.min'_le _ _ (by rw [← hc]; exact Finset.min'_mem _ (comp_nonempty_of_root h1))
    have : ∀ (A B : List (Fin n)),
        (∀ x ∈ A, x ∈ roots F) → (∀ x ∈ B, x ∈ roots F) →
        A.map (comp F) = B.map (comp F) → A = B := by
      intro A B
      induction A generalizing B with
      | nil =>
        intro _ _ h
        cases B <;> simp at h ⊢
      | cons a as ih =>
        intro hA hB h
        cases B with
        | nil => simp at h
        | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at h
          have hab : a = b := hcomp_inj (hA a List.mem_cons_self) (hB b List.mem_cons_self) h.1
          rw [hab, ih bs (fun x hx => hA x (List.mem_cons_of_mem a hx))
            (fun x hx => hB x (List.mem_cons_of_mem b hx)) h.2]
    exact this L₁ L₂
      (fun x hx => by rw [← hL₁.2.2]; simpa using hx)
      (fun x hx => by rw [← hL₂.2.2]; simpa using hx)
      heq
  · intro Bs hBs
    rw [Finset.mem_filter, mem_ordParts_iff] at hBs
    obtain ⟨⟨hmap, hpw, hunion⟩, hcompF⟩ := hBs
    rw [mem_compatForests_iff] at hcompF
    have hblocks : ∀ B ∈ Bs, ∃ ρ ∈ roots F, comp F ρ = B := by
      intro B hB
      have hne : B.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        have : 0 ∈ cs := by rw [← hmap]; exact List.mem_map.mpr ⟨B, hB, by simp [he]⟩
        have h0 := hcnt 0
        have hpos : 0 < cs.count 0 := List.count_pos_iff.mpr this
        rw [h0] at hpos
        obtain ⟨ρ, hρ⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter] at hρ
        exact (comp_nonempty_of_root hρ.1).ne_empty (Finset.card_eq_zero.mp hρ.2)
      let ρ := B.min' hne
      have hρB : ρ ∈ B := Finset.min'_mem B hne
      have hρfix : F ρ = ρ := le_antisymm (hcompF.1 ρ)
        (Finset.min'_le B (F ρ) ((hcompF.2 B hB).1 ρ hρB))
      have hρroot : ρ ∈ roots F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρfix⟩
      have hB_sub : B ⊆ comp F ρ := by
        intro x hx
        simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
        have hiter_mem : ∀ m, F^[m] x ∈ B := by
          intro m
          induction m with
          | zero => exact hx
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            exact (hcompF.2 B hB).1 _ ih
        have hroot_mem : root F x ∈ B := hiter_mem n
        have hroot_fix : F (root F x) = root F x := root_fix F hF x
        exact le_antisymm
          ((hcompF.2 B hB).2 _ hroot_mem hroot_fix ρ hρB)
          ((hcompF.2 B hB).2 ρ hρB hρfix _ hroot_mem)
      have hcomp_sub : comp F ρ ⊆ B := by
        intro x hx
        simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxU : x ∈ Bs.foldr (· ∪ ·) ∅ := by rw [hunion]; exact Finset.mem_univ x
        obtain ⟨B', hB', hxB'⟩ := (mem_foldr_union Bs x).mp hxU
        have hiter_mem : ∀ m, F^[m] x ∈ B' := by
          intro m
          induction m with
          | zero => exact hxB'
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            exact (hcompF.2 B' hB').1 _ ih
        have hρB' : ρ ∈ B' := by rw [← hx]; exact hiter_mem n
        by_cases hBB' : B = B'
        · rwa [hBB']
        · exfalso
          have hdisj : Disjoint B B' := by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB'
            have hij : i ≠ j := fun heq => hBB' (by subst heq; rfl)
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt
            · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hgt).symm
          exact Finset.disjoint_left.mp hdisj hρB hρB'
      exact ⟨ρ, hρroot, Finset.Subset.antisymm hcomp_sub hB_sub⟩
    have hBs_ne : ∀ B ∈ Bs, B.Nonempty := by
      intro B hB
      obtain ⟨ρ, hρ, rfl⟩ := hblocks B hB
      exact comp_nonempty_of_root hρ
    let L : List (Fin n) := Bs.pmap (fun B hB => B.min' hB) hBs_ne
    have hL_map : L.map (comp F) = Bs := by
      have haux : ∀ (M : List (Finset (Fin n))) (hM : ∀ B ∈ M, B.Nonempty),
          (∀ B ∈ M, ∃ ρ ∈ roots F, comp F ρ = B) →
          (M.pmap (fun B hB => B.min' hB) hM).map (comp F) = M := by
        intro M hM hbl
        induction M with
        | nil => simp
        | cons B Ms ihM =>
          simp only [List.pmap_cons, List.map_cons]
          obtain ⟨ρ, hρ, hBρ⟩ := hbl B List.mem_cons_self
          congr 1
          · have hmin : B.min' (hM B List.mem_cons_self) = ρ := by
              apply le_antisymm
              · exact Finset.min'_le _ _ (by rw [← hBρ]; exact mem_comp_self_of_root hρ)
              · apply Finset.le_min'
                intro y hy
                rw [← hBρ] at hy
                rw [root_eq_min_comp F hF hρ]
                exact Finset.min'_le _ _ hy
            rw [hmin, hBρ]
          · exact ihM (fun C hC => hM C (List.mem_cons_of_mem B hC))
              (fun C hC => hbl C (List.mem_cons_of_mem B hC))
      exact haux Bs hBs_ne hblocks
    refine ⟨L, ?_, hL_map⟩
    rw [mem_ordLists_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hmap, ← hL_map]; simp [List.map_map]
    · have hnd_Bs : Bs.Nodup :=
        hpw.imp_of_mem fun {B₁ B₂} h1 _ hdisj heq => by
          subst heq
          exact (hBs_ne B₁ h1).ne_empty (Disjoint.eq_bot_of_self hdisj)
      have : (L.map (comp F)).Nodup := by rwa [hL_map]
      exact List.Nodup.of_map (comp F) this
    · ext ρ
      simp only [List.mem_toFinset]
      constructor
      · intro hρL
        rw [List.mem_pmap] at hρL
        obtain ⟨B, hB, rfl⟩ := hρL
        obtain ⟨ρ', hρ', rfl⟩ := hblocks B hB
        rw [← root_eq_min_comp F hF hρ']
        exact hρ'
      · intro hρ
        have hρU : ρ ∈ Bs.foldr (· ∪ ·) ∅ := by rw [hunion]; exact Finset.mem_univ ρ
        obtain ⟨B, hB, hρB⟩ := (mem_foldr_union Bs ρ).mp hρU
        obtain ⟨ρ', hρ', rfl⟩ := hblocks B hB
        have hrr : ρ = ρ' := by
          simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hρB
          rw [← hρB, root_eq_of_fix (Finset.mem_filter.mp hρ).2]
        subst hrr
        rw [List.mem_pmap]
        refine ⟨comp F ρ, hB, ?_⟩
        exact (root_eq_min_comp F hF hρ).symm

/-- Exact counting formula for increasing forests with component-size profile `m`. -/
lemma card_forests_of_profile (n b r : ℕ) (m : Fin b → Fin (n + 1))
    (hsum : ∑ j, (j.val + 1) * (m j).val = n)
    (hcnt : ∑ j, (m j).val = n - r) (hr : r < n) :
    letI : DecidablePred (fun F : Fin n → Fin n =>
      IsIncForest F ∧ (Finset.univ.filter (fun j => F j ≠ j)).card = r ∧
      (∀ ρ ∈ roots F, (comp F ρ).card ≤ b) ∧
      (∀ j : Fin b, ((roots F).filter (fun ρ => (comp F ρ).card = j.val + 1)).card = (m j).val)) :=
      Classical.decPred _
    (Finset.univ.filter (fun F : Fin n → Fin n =>
      IsIncForest F ∧ (Finset.univ.filter (fun j => F j ≠ j)).card = r ∧
      (∀ ρ ∈ roots F, (comp F ρ).card ≤ b) ∧
      (∀ j : Fin b, ((roots F).filter (fun ρ => (comp F ρ).card = j.val + 1)).card = (m j).val))).card *
      ∏ j : Fin b, (j.val + 1) ^ (m j).val * Nat.factorial (m j).val = Nat.factorial n := by
  classical
  let cs : List ℕ := (List.finRange b).flatMap (fun j => List.replicate (m j).val (j.val + 1))
  have hcs_pos : ∀ c ∈ cs, 0 < c := by
    intro c hc
    rw [List.mem_flatMap] at hc
    obtain ⟨j, _, hj⟩ := hc
    rw [List.eq_of_mem_replicate hj]
    exact Nat.succ_pos j.val
  have hcs_sum : cs.sum = n := by
    change ((List.finRange b).flatMap (fun j => List.replicate (m j).val (j.val + 1))).sum = n
    rw [list_sum_flatMap_fin]
    simpa [List.sum_replicate, smul_eq_mul, mul_comm] using hsum
  have hcs_len : cs.length = n - r := by
    change ((List.finRange b).flatMap (fun j => List.replicate (m j).val (j.val + 1))).length = n - r
    rw [list_length_flatMap_fin]
    simpa [List.length_replicate] using hcnt
  have hcs_count : ∀ j : Fin b, cs.count (j.val + 1) = (m j).val := by
    intro j
    change ((List.finRange b).flatMap (fun t => List.replicate (m t).val (t.val + 1))).count (j.val + 1) = (m j).val
    rw [list_count_flatMap_fin]
    have hsimp : (∑ t : Fin b, (List.replicate (m t).val (t.val + 1)).count (j.val + 1)) =
        ∑ t : Fin b, if t = j then (m t).val else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : t = j
      · subst h; simp
      · have : t.val + 1 ≠ j.val + 1 := fun heq => h (Fin.ext (by omega))
        rw [if_neg h, List.count_replicate, if_neg (by simpa using this)]
    rw [hsimp]; simp
  have hcs_count_out : ∀ c, (c = 0 ∨ b < c) → cs.count c = 0 := by
    intro c hc
    apply List.count_eq_zero.mpr
    intro hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨j, _, hj⟩ := hmem
    have heq := List.eq_of_mem_replicate hj
    have hlt := j.isLt
    omega
  have hcs_prod_sizes : cs.prod = ∏ j : Fin b, (j.val + 1) ^ (m j).val := by
    change ((List.finRange b).flatMap (fun j => List.replicate (m j).val (j.val + 1))).prod = _
    rw [list_prod_flatMap_fin]
    simp [List.prod_replicate]
  have hcs_prod_fact : (cs.map Nat.factorial).prod =
      (cs.map (fun c => Nat.factorial (c - 1))).prod * cs.prod := by
    have haux : ∀ (L : List ℕ), (∀ c ∈ L, 0 < c) →
        (L.map Nat.factorial).prod = (L.map (fun c => Nat.factorial (c - 1))).prod * L.prod := by
      intro L hL
      induction L with
      | nil => simp
      | cons c L ih =>
        have hc : 0 < c := hL c List.mem_cons_self
        simp only [List.map_cons, List.prod_cons]
        rw [ih (fun x hx => hL x (List.mem_cons_of_mem c hx))]
        have hfac : Nat.factorial c = Nat.factorial (c - 1) * c := by
          cases c with
          | zero => omega
          | succ k => simp [Nat.factorial_succ, mul_comm]
        rw [hfac]; ring
    exact haux cs hcs_pos
  let Forests := Finset.univ.filter (fun F : Fin n → Fin n =>
    IsIncForest F ∧ (Finset.univ.filter (fun j => F j ≠ j)).card = r ∧
    (∀ ρ ∈ roots F, (comp F ρ).card ≤ b) ∧
    (∀ j : Fin b, ((roots F).filter (fun ρ => (comp F ρ).card = j.val + 1)).card = (m j).val))
  -- Step 1: Total count of pairs `(Bs, F)` with `Bs ∈ ordParts univ cs` and `F ∈ compatForests Bs`
  have hdouble :
      (∑ Bs ∈ ordParts (Finset.univ : Finset (Fin n)) cs, (compatForests Bs).card) * cs.prod =
        Nat.factorial n := by
    have hsum_eq : ∀ Bs ∈ ordParts (Finset.univ : Finset (Fin n)) cs,
        (compatForests Bs).card = (cs.map (fun c => Nat.factorial (c - 1))).prod := by
      intro Bs hBs
      rw [mem_ordParts_iff] at hBs
      rw [card_compatForests Bs hBs.2.1 hBs.2.2 (fun B hB => by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have : 0 ∈ cs := by rw [← hBs.1]; exact List.mem_map.mpr ⟨B, hB, by simp [he]⟩
        exact (Nat.lt_irrefl 0) (hcs_pos 0 this))]
      rw [← hBs.1, List.map_map]
      rfl
    rw [Finset.sum_congr rfl hsum_eq, Finset.sum_const, smul_eq_mul, mul_assoc, ← hcs_prod_fact]
    have := card_ordParts (Finset.univ : Finset (Fin n)) cs (by simpa using hcs_sum)
    simpa using this
  -- Step 2: Swap the double sum over `(Bs, F)`
  have hswap :
      ∑ Bs ∈ ordParts (Finset.univ : Finset (Fin n)) cs, (compatForests Bs).card =
        ∑ F ∈ Forests,
          ((ordParts (Finset.univ : Finset (Fin n)) cs).filter (fun Bs => F ∈ compatForests Bs)).card := by
    have hlhs : ∑ Bs ∈ ordParts (Finset.univ : Finset (Fin n)) cs, (compatForests Bs).card =
        ∑ Bs ∈ ordParts (Finset.univ : Finset (Fin n)) cs,
          ∑ F ∈ Finset.univ, if F ∈ compatForests Bs then 1 else 0 :=
      Finset.sum_congr rfl fun Bs _ => by
        simp
    rw [hlhs, Finset.sum_comm]
    have hzero : ∀ F : Fin n → Fin n,
        (∃ Bs ∈ ordParts (Finset.univ : Finset (Fin n)) cs, F ∈ compatForests Bs) →
        F ∈ Forests := by
      rintro F ⟨Bs, hBs, hF⟩
      rw [mem_ordParts_iff] at hBs
      have hF' := mem_compatForests_iff.mp hF
      have hinc : IsIncForest F := hF'.1
      have hBs_ne : ∀ B ∈ Bs, B.Nonempty := by
        intro B hB
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have : 0 ∈ cs := by rw [← hBs.1]; exact List.mem_map.mpr ⟨B, hB, by simp [he]⟩
        exact (Nat.lt_irrefl 0) (hcs_pos 0 this)
      have hblocks_eq : ∀ B ∈ Bs, ∃ ρ ∈ roots F, comp F ρ = B := by
        intro B hB
        let ρ := B.min' (hBs_ne B hB)
        have hρB : ρ ∈ B := Finset.min'_mem B (hBs_ne B hB)
        have hρfix : F ρ = ρ := le_antisymm (hinc ρ)
          (Finset.min'_le B (F ρ) ((hF'.2 B hB).1 ρ hρB))
        have hρroot : ρ ∈ roots F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρfix⟩
        have hsub1 : B ⊆ comp F ρ := by
          intro x hx
          simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
          have hiter : ∀ k, F^[k] x ∈ B := by
            intro k; induction k with
            | zero => exact hx
            | succ k ih => rw [Function.iterate_succ_apply']; exact (hF'.2 B hB).1 _ ih
          exact le_antisymm
            ((hF'.2 B hB).2 _ (hiter n) (root_fix F hinc x) ρ hρB)
            ((hF'.2 B hB).2 ρ hρB hρfix _ (hiter n))
        have hsub2 : comp F ρ ⊆ B := by
          intro x hx
          simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hxU : x ∈ Bs.foldr (· ∪ ·) ∅ := by rw [hBs.2.2]; exact Finset.mem_univ x
          obtain ⟨B', hB', hxB'⟩ := (mem_foldr_union Bs x).mp hxU
          have hiter : ∀ k, F^[k] x ∈ B' := by
            intro k; induction k with
            | zero => exact hxB'
            | succ k ih => rw [Function.iterate_succ_apply']; exact (hF'.2 B' hB').1 _ ih
          have hρB' : ρ ∈ B' := by rw [← hx]; exact hiter n
          by_cases hBB' : B = B'
          · rwa [hBB']
          · exfalso
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB'
            have hij : i ≠ j := fun heq => hBB' (by subst heq; rfl)
            have hdisj : Disjoint Bs[i] Bs[j] := by
              rcases lt_or_gt_of_ne hij with hlt | hgt
              · exact List.pairwise_iff_getElem.mp hBs.2.1 i j hi hj hlt
              · exact (List.pairwise_iff_getElem.mp hBs.2.1 j i hj hi hgt).symm
            exact Finset.disjoint_left.mp hdisj hρB hρB'
        exact ⟨ρ, hρroot, Finset.Subset.antisymm hsub2 hsub1⟩
      have hroots_eq_map : (roots F).image (comp F) = Bs.toFinset := by
        ext B
        simp only [Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨ρ, hρ, rfl⟩
          have hρU : ρ ∈ Bs.foldr (· ∪ ·) ∅ := by rw [hBs.2.2]; exact Finset.mem_univ ρ
          obtain ⟨B', hB', hρB'⟩ := (mem_foldr_union Bs ρ).mp hρU
          obtain ⟨ρ', hρ', rfl⟩ := hblocks_eq B' hB'
          have : ρ = ρ' := by
            simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hρB'
            rw [← hρB', root_eq_of_fix (Finset.mem_filter.mp hρ).2]
          subst this; exact hB'
        · intro hB
          exact hblocks_eq B hB
      have hnd_Bs : Bs.Nodup :=
        hBs.2.1.imp_of_mem fun {B₁ B₂} h1 _ hdisj heq => by
          subst heq
          exact (hBs_ne B₁ h1).ne_empty (Disjoint.eq_bot_of_self hdisj)
      have hroots_card : (roots F).card = n - r := by
        have hinj : Set.InjOn (comp F) (roots F : Set (Fin n)) := by
          intro ρ₁ h1 ρ₂ h2 heq
          rw [root_eq_min_comp F hinc h1, root_eq_min_comp F hinc h2]
          apply le_antisymm
          · exact Finset.min'_le _ _ (by rw [heq]; exact Finset.min'_mem _ (comp_nonempty_of_root h2))
          · exact Finset.min'_le _ _ (by rw [← heq]; exact Finset.min'_mem _ (comp_nonempty_of_root h1))
        rw [← Finset.card_image_of_injOn hinj, hroots_eq_map, List.toFinset_card_of_nodup hnd_Bs]
        have := congrArg List.length hBs.1
        simpa [hcs_len] using this
      have hnr_card : (Finset.univ.filter (fun j => F j ≠ j)).card = r := by
        have htot : (roots F).card + (Finset.univ.filter (fun j => F j ≠ j)).card = n := by
          have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun j => F j = j)
          unfold roots; simpa using h1
        omega
      have hroots_sz : ∀ c, ((roots F).filter (fun ρ => (comp F ρ).card = c)).card = cs.count c := by
        intro c
        have hinj : Set.InjOn (comp F) ((roots F).filter (fun ρ => (comp F ρ).card = c) : Set (Fin n)) := by
          intro ρ₁ h1 ρ₂ h2 heq
          have h1r := (Finset.mem_filter.mp h1).1
          rw [root_eq_min_comp F hinc h1r, root_eq_min_comp F hinc (Finset.mem_filter.mp h2).1]
          apply le_antisymm
          · exact Finset.min'_le _ _ (by rw [heq]; exact Finset.min'_mem _ (comp_nonempty_of_root (Finset.mem_filter.mp h2).1))
          · exact Finset.min'_le _ _ (by rw [← heq]; exact Finset.min'_mem _ (comp_nonempty_of_root h1r))
        rw [← Finset.card_image_of_injOn hinj]
        have himg_eq : ((roots F).filter (fun ρ => (comp F ρ).card = c)).image (comp F) =
            (Bs.filter (fun B => B.card = c)).toFinset := by
          ext B
          simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
            decide_eq_true_eq]
          constructor
          · rintro ⟨ρ, ⟨hρ, hsz⟩, rfl⟩
            refine ⟨?_, hsz⟩
            have : comp F ρ ∈ Bs.toFinset := by rw [← hroots_eq_map]; exact Finset.mem_image_of_mem _ hρ
            exact List.mem_toFinset.mp this
          · rintro ⟨hB, hsz⟩
            obtain ⟨ρ, hρ, rfl⟩ := hblocks_eq B hB
            exact ⟨ρ, ⟨hρ, hsz⟩, rfl⟩
        rw [himg_eq, List.toFinset_card_of_nodup (hnd_Bs.filter _)]
        rw [← hBs.1, list_count_map_eq_length_filter]
        congr 1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hinc, hnr_card, ?_, ?_⟩
      · intro ρ hρ
        by_contra hgt
        push Not at hgt
        have hpos : 0 < ((roots F).filter (fun r' => (comp F r').card = (comp F ρ).card)).card :=
          Finset.card_pos.mpr ⟨ρ, Finset.mem_filter.mpr ⟨hρ, rfl⟩⟩
        rw [hroots_sz, hcs_count_out _ (Or.inr hgt)] at hpos
        omega
      · intro j
        rw [hroots_sz, hcs_count j]
    have hrhs_eq : ∑ F ∈ Finset.univ, ∑ Bs ∈ ordParts (Finset.univ : Finset (Fin n)) cs,
          (if F ∈ compatForests Bs then 1 else 0) =
        ∑ F ∈ Forests, ∑ Bs ∈ ordParts (Finset.univ : Finset (Fin n)) cs,
          (if F ∈ compatForests Bs then 1 else 0) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro F _ hFnot
      apply Finset.sum_eq_zero
      intro Bs hBs
      rw [if_neg]
      intro hmem
      exact hFnot (hzero F ⟨Bs, hBs, hmem⟩)
    rw [hrhs_eq]
    apply Finset.sum_congr rfl
    intro F _
    simp
  -- Step 3: Evaluate each fiber over `F ∈ Forests`
  have hfiber : ∀ F ∈ Forests,
      ((ordParts (Finset.univ : Finset (Fin n)) cs).filter (fun Bs => F ∈ compatForests Bs)).card =
        ∏ j : Fin b, Nat.factorial (m j).val := by
    intro F hF
    rw [Finset.mem_filter] at hF
    obtain ⟨_, hinc, _, hle_b, hmj⟩ := hF
    have hcp := card_compat_ordParts_of_forest F hinc cs (by
      intro c
      by_cases h0 : c = 0
      · subst h0
        rw [hcs_count_out 0 (Or.inl rfl)]
        symm
        apply Finset.card_eq_zero.mpr
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ρ hρ
        have := Finset.mem_filter.mp hρ
        exact (comp_nonempty_of_root this.1).ne_empty (Finset.card_eq_zero.mp this.2)
      · by_cases hcb : c ≤ b
        · let j : Fin b := ⟨c - 1, by omega⟩
          have hjval : j.val + 1 = c := by dsimp [j]; omega
          rw [← hjval, hcs_count j, hmj j]
        · push Not at hcb
          rw [hcs_count_out c (Or.inr hcb)]
          symm
          apply Finset.card_eq_zero.mpr
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ρ hρ
          have := Finset.mem_filter.mp hρ
          have := hle_b ρ this.1
          omega)
    rw [hcp]
    have hprod_eq : ∏ c ∈ cs.toFinset, Nat.factorial (cs.count c) =
        ∏ j : Fin b, Nat.factorial (m j).val := by
      have hsub : cs.toFinset ⊆ Finset.univ.image (fun j : Fin b => j.val + 1) := by
        intro c hc
        have hc' := List.mem_toFinset.mp hc
        rw [List.mem_flatMap] at hc'
        obtain ⟨j, _, hj⟩ := hc'
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (List.eq_of_mem_replicate hj).symm⟩
      rw [Finset.prod_subset hsub (fun c _ hc => by
        have : cs.count c = 0 := List.count_eq_zero.mpr (by simpa using hc)
        simp [this])]
      rw [Finset.prod_image (fun j1 _ j2 _ heq => Fin.ext (by omega))]
      exact Finset.prod_congr rfl fun j _ => by rw [hcs_count j]
    exact hprod_eq
  rw [hswap] at hdouble
  have hsum_f : (∑ F ∈ Forests,
      ((ordParts (Finset.univ : Finset (Fin n)) cs).filter (fun Bs => F ∈ compatForests Bs)).card) =
      Forests.card * ∏ j : Fin b, Nat.factorial (m j).val := by
    rw [Finset.sum_congr rfl (fun F hF => by convert hfiber F hF), Finset.sum_const, smul_eq_mul]
  rw [hsum_f, hcs_prod_sizes] at hdouble
  have hprod_combine : (∏ j : Fin b, (j.val + 1) ^ (m j).val * Nat.factorial (m j).val) =
      (∏ j : Fin b, Nat.factorial (m j).val) * (∏ j : Fin b, (j.val + 1) ^ (m j).val) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => mul_comm _ _
  rw [hprod_combine, ← mul_assoc]
  convert hdouble

end Counting

end ForestStalkProof

theorem Conjectures.LanglandsBridges.ForestStalkFactorialGrowth : (by
  classical
  exact
    let special := fun m : ℕ =>
      (Nat.factorial (27 * m) : ℝ) / (27 ^ m * (Nat.factorial m : ℝ))
    (∀ (k : Type) [Field k] [CharZero k]
        (n b w r : ℕ) (A : Type) [AddCommGroup A] [Module k A]
        [FiniteDimensional k A],
      2 ≤ n → r < n →
      let I := Fin n
      let T := I → I
      let H := Fin w → (I → Fin b) → k
      let forest := fun F : T =>
        (∀ j, F j ≤ j) ∧ (Finset.univ.filter (fun j => F j ≠ j)).card = r
      let joined := fun F : T => Relation.EqvGen (fun i j : I => F i = j)
      let signed := fun (F : T) (x : H) =>
        ∀ i j, (i ≠ j → joined F i j → ∀ u a, x u (a ∘ Equiv.swap i j) = -x u a)
      let profiles := (Finset.univ : Finset (Fin b → Fin (n+1))).filter fun m =>
        (∑ j, (j.val + 1) * (m j).val) = n ∧ (∑ j, (m j).val) = n - r
      let term := fun m : Fin b → Fin (n+1) =>
        (Nat.factorial n : ℚ) *
          ∏ j, (Nat.choose b (j.val + 1) : ℚ) ^ (m j).val /
            (((j.val + 1 : ℕ) : ℚ) ^ (m j).val * (Nat.factorial (m j).val : ℚ))
      ∀ L : A →ₗ[k] (T → H),
        (∀ F, (forest F → ∀ x, (signed F x → ∃ a, L a = Pi.single F x))) →
        (w : ℚ) * (∑ m ∈ profiles, term m) ≤ (Module.finrank k A : ℚ) ∧
        (∀ m : ℕ, (b = 27 → n = 27 * m → r = 26 * m →
          (w : ℝ) * special m ≤ (Module.finrank k A : ℝ)))) ∧
    (∀ C : ℝ, (0 < C → ∃ N : ℕ, ∀ m : ℕ, (N ≤ m → C ^ (27 * m) < special m)))) := by
  classical
  refine ⟨?_, ?_⟩
  · intro k _ _ n b w r A _ _ _ hn hr _ _ _ _ _ _ _ _ L hL
    have hmain : (w : ℚ) *
        (∑ m ∈ (Finset.univ : Finset (Fin b → Fin (n+1))).filter (fun m =>
          (∑ j, (j.val + 1) * (m j).val) = n ∧ (∑ j, (m j).val) = n - r),
          (Nat.factorial n : ℚ) *
            ∏ j, (Nat.choose b (j.val + 1) : ℚ) ^ (m j).val /
              (((j.val + 1 : ℕ) : ℚ) ^ (m j).val * (Nat.factorial (m j).val : ℚ))) ≤
        (Module.finrank k A : ℚ) := by
      let forestPred : (Fin n → Fin n) → Prop :=
        fun F => ForestStalkProof.IsIncForest F ∧ (Finset.univ.filter (fun j => F j ≠ j)).card = r
      let allForests : Finset (Fin n → Fin n) := Finset.univ.filter forestPred
      let profiles : Finset (Fin b → Fin (n + 1)) :=
        (Finset.univ : Finset (Fin b → Fin (n+1))).filter fun m =>
          (∑ j, (j.val + 1) * (m j).val) = n ∧ (∑ j, (m j).val) = n - r
      -- Step 1: Lower bound `Module.finrank k A` by sum of signed submodule dimensions.
      let S : Submodule k ((Fin n → Fin n) → (Fin w → (Fin n → Fin b) → k)) :=
        ⟨⟨⟨{y | ∀ F, (forestPred F → ForestStalkProof.isSigned F (y F)) ∧
                     (¬ forestPred F → y F = 0)},
          fun hx hy F => ⟨
            fun hF i j hne hj u a => by
              simp only [Pi.add_apply]
              rw [(hx F).1 hF i j hne hj u a, (hy F).1 hF i j hne hj u a]; ring,
            fun hF => by simp [(hx F).2 hF, (hy F).2 hF]⟩⟩,
          fun F => ⟨fun _ i j _ _ u a => by simp, fun _ => rfl⟩⟩,
          fun c x hx F => ⟨
            fun hF i j hne hj u a => by
              simp only [Pi.smul_apply, smul_eq_mul]
              rw [(hx F).1 hF i j hne hj u a]; ring,
            fun hF => by simp [(hx F).2 hF]⟩⟩
      have hS_le : S ≤ LinearMap.range L := by
        intro y hy
        have hlift : ∀ F : Fin n → Fin n, ∃ a : A, L a = Pi.single F (y F) := by
          intro F
          by_cases hF : forestPred F
          · exact hL F hF (y F) ((hy F).1 hF)
          · refine ⟨0, ?_⟩
            simp [(hy F).2 hF]
        choose a ha using hlift
        refine ⟨∑ F ∈ allForests, a F, ?_⟩
        rw [map_sum]
        funext G
        rw [Finset.sum_apply]
        by_cases hG : forestPred G
        · rw [Finset.sum_eq_single G]
          · rw [ha G, Pi.single_eq_same]
          · intro F _ hFG; rw [ha F, Pi.single_eq_of_ne (Ne.symm hFG)]
          · intro hGnot; exact (hGnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩)).elim
        · rw [(hy G).2 hG]
          apply Finset.sum_eq_zero
          intro F hF
          have hFG : F ≠ G := fun heq => hG (heq ▸ (Finset.mem_filter.mp hF).2)
          rw [ha F, Pi.single_eq_of_ne (Ne.symm hFG)]
      have hrank_S_le : Module.finrank k S ≤ Module.finrank k A := by
        have h1 : Module.finrank k S ≤ Module.finrank k (LinearMap.range L) :=
          Submodule.finrank_mono hS_le
        have h2 : Module.finrank k (LinearMap.range L) ≤ Module.finrank k A :=
          LinearMap.finrank_range_le L
        exact le_trans h1 h2
      let eS : S ≃ₗ[k] (∀ F : allForests,
          ForestStalkProof.signedSubmodule (k := k) (b := b) (w := w) F.1) :=
        { toFun := fun y F => ⟨y.1 F.1, (y.2 F.1).1 (Finset.mem_filter.mp F.2).2⟩
          invFun := fun z => ⟨fun F =>
            if h : F ∈ allForests then (z ⟨F, h⟩).1 else 0, by
            intro F
            constructor
            · intro hF
              have hm : F ∈ allForests := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩
              exact by
                dsimp
                rw [dif_pos hm]
                exact (z ⟨F, hm⟩).2
            · intro hF
              have hm : F ∉ allForests := by simp [allForests, hF]
              exact by
                dsimp
                rw [dif_neg hm]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun y => by
            apply Subtype.ext; funext F; dsimp
            split_ifs with h
            · rfl
            · exact ((y.2 F).2 (by simpa [allForests] using h)).symm
          right_inv := fun z => by
            funext F; apply Subtype.ext; dsimp
            split_ifs with h
            · rfl
            · exact (h F.2).elim }
      have hrank_eq : Module.finrank k S =
          ∑ F ∈ allForests, w * ∏ ρ ∈ ForestStalkProof.roots F,
            Nat.choose b (ForestStalkProof.comp F ρ).card := by
        rw [LinearEquiv.finrank_eq eS, Module.finrank_pi_fintype]
        rw [← Finset.sum_coe_sort allForests]
        apply Finset.sum_congr rfl
        intro F _
        exact ForestStalkProof.finrank_signedSubmodule F.1 (Finset.mem_filter.mp F.2).2.1
      -- Step 2: Restrict sum to forests whose components all have size ≤ b, group by profile `m`.
      let profileForests (m : Fin b → Fin (n + 1)) : Finset (Fin n → Fin n) :=
        Finset.univ.filter fun F =>
          ForestStalkProof.IsIncForest F ∧ (Finset.univ.filter (fun j => F j ≠ j)).card = r ∧
          (∀ ρ ∈ ForestStalkProof.roots F, (ForestStalkProof.comp F ρ).card ≤ b) ∧
          (∀ j : Fin b, ((ForestStalkProof.roots F).filter
            (fun ρ => (ForestStalkProof.comp F ρ).card = j.val + 1)).card = (m j).val)
      have hpw_disj : Set.PairwiseDisjoint (profiles : Set (Fin b → Fin (n + 1))) profileForests := by
        intro m₁ _ m₂ _ hne
        change Disjoint (profileForests m₁) (profileForests m₂)
        rw [Finset.disjoint_left]
        intro F h1 h2
        rw [Finset.mem_filter] at h1 h2
        apply hne
        funext j
        apply Fin.ext
        rw [← h1.2.2.2.2 j, h2.2.2.2.2 j]
      have hsub_all : profiles.biUnion profileForests ⊆ allForests := by
        intro F hF
        rw [Finset.mem_biUnion] at hF
        obtain ⟨m, _, hm⟩ := hF
        rw [Finset.mem_filter] at hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2.1, hm.2.2.1⟩
      have hnat_bound :
          ∑ m ∈ profiles, ∑ F ∈ profileForests m,
            w * ∏ ρ ∈ ForestStalkProof.roots F, Nat.choose b (ForestStalkProof.comp F ρ).card ≤
          Module.finrank k A := by
        rw [← Finset.sum_biUnion hpw_disj]
        calc ∑ F ∈ profiles.biUnion profileForests,
              w * ∏ ρ ∈ ForestStalkProof.roots F, Nat.choose b (ForestStalkProof.comp F ρ).card
            ≤ ∑ F ∈ allForests,
              w * ∏ ρ ∈ ForestStalkProof.roots F, Nat.choose b (ForestStalkProof.comp F ρ).card :=
              Finset.sum_le_sum_of_subset hsub_all
          _ = Module.finrank k S := hrank_eq.symm
          _ ≤ Module.finrank k A := hrank_S_le
      -- Step 3: Evaluate each inner sum in `ℚ` using `card_forests_of_profile`.
      have hq_bound : (∑ m ∈ profiles,
            (∑ F ∈ profileForests m,
              w * ∏ ρ ∈ ForestStalkProof.roots F, Nat.choose b (ForestStalkProof.comp F ρ).card : ℕ) : ℚ) ≤
          (Module.finrank k A : ℚ) := by
        exact_mod_cast hnat_bound
      refine le_trans ?_ hq_bound
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m hm
      rw [Finset.mem_filter] at hm
      obtain ⟨_, hsum_m, hcnt_m⟩ := hm
      have hprod_const : ∀ F ∈ profileForests m,
          (∏ ρ ∈ ForestStalkProof.roots F, Nat.choose b (ForestStalkProof.comp F ρ).card) =
            ∏ j : Fin b, (Nat.choose b (j.val + 1)) ^ (m j).val := by
        intro F hF
        rw [Finset.mem_filter] at hF
        obtain ⟨_, hinc, _, hleb, hmj⟩ := hF
        have hpart : (ForestStalkProof.roots F) =
            (Finset.univ : Finset (Fin b)).biUnion (fun j =>
              (ForestStalkProof.roots F).filter (fun ρ => (ForestStalkProof.comp F ρ).card = j.val + 1)) := by
          ext ρ
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          constructor
          · intro hρ
            have hpos : 0 < (ForestStalkProof.comp F ρ).card :=
              Finset.card_pos.mpr (ForestStalkProof.comp_nonempty_of_root hρ)
            have hle : (ForestStalkProof.comp F ρ).card ≤ b := hleb ρ hρ
            exact ⟨⟨(ForestStalkProof.comp F ρ).card - 1, by omega⟩, hρ, by dsimp; omega⟩
          · rintro ⟨_, hρ, _⟩; exact hρ
        conv_lhs => rw [hpart]
        rw [Finset.prod_biUnion]
        · apply Finset.prod_congr rfl
          intro j _
          rw [Finset.prod_congr rfl (fun ρ hρ => by rw [(Finset.mem_filter.mp hρ).2])]
          rw [Finset.prod_const, hmj j]
        · intro j₁ _ j₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro ρ h1 h2
          exact hne (Fin.ext (by
            have e1 := (Finset.mem_filter.mp h1).2
            have e2 := (Finset.mem_filter.mp h2).2
            omega))
      rw [Finset.sum_congr rfl (fun F hF => by rw [hprod_const F hF])]
      rw [Finset.sum_const, smul_eq_mul]
      push_cast
      have hcard_nat := ForestStalkProof.card_forests_of_profile n b r m hsum_m hcnt_m hr
      have hcard_q : ((profileForests m).card : ℚ) *
          (∏ j : Fin b, (((j.val + 1 : ℕ) : ℚ) ^ (m j).val * (Nat.factorial (m j).val : ℚ))) =
          (Nat.factorial n : ℚ) := by
        exact_mod_cast hcard_nat
      have hden_ne : (∏ j : Fin b, (((j.val + 1 : ℕ) : ℚ) ^ (m j).val * (Nat.factorial (m j).val : ℚ))) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j _
        apply mul_ne_zero
        · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j.val))
        · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hcard_div : ((profileForests m).card : ℚ) =
          (Nat.factorial n : ℚ) /
            ∏ j : Fin b, (((j.val + 1 : ℕ) : ℚ) ^ (m j).val * (Nat.factorial (m j).val : ℚ)) := by
        rw [eq_div_iff hden_ne]; exact hcard_q
      rw [hcard_div, Finset.prod_div_distrib]
      apply le_of_eq
      ring_nf
      exact congrArg (fun (d : ℚ) => ((w : ℚ) * (Nat.factorial n : ℚ) * ∏ x : Fin b, (Nat.choose b (1 + x.val) : ℚ) ^ (m x).val) * d⁻¹)
        (Finset.prod_congr rfl fun j _ => by push_cast; ring)
    refine ⟨hmain, ?_⟩
    intro m hb hn_eq hr_eq
    have hm_pos : 0 < m := by omega
    let m₀ : Fin b → Fin (n + 1) := fun j =>
      if j.val = 26 then ⟨m, by omega⟩ else 0
    have hm₀_mem : m₀ ∈ (Finset.univ : Finset (Fin b → Fin (n+1))).filter (fun p =>
        (∑ j, (j.val + 1) * (p j).val) = n ∧ (∑ j, (p j).val) = n - r) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · have : (∑ j : Fin b, (j.val + 1) * (m₀ j).val) =
            (26 + 1) * m := by
          let j₀ : Fin b := ⟨26, by omega⟩
          rw [Finset.sum_eq_single j₀]
          · simp [m₀, j₀]
          · intro j _ hne
            have : j.val ≠ 26 := fun h => hne (Fin.ext h)
            simp [m₀, this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [this]; omega
      · let j₀ : Fin b := ⟨26, by omega⟩
        rw [Finset.sum_eq_single j₀]
        · simp [m₀, j₀]; omega
        · intro j _ hne
          have : j.val ≠ 26 := fun h => hne (Fin.ext h)
          simp [m₀, this]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hterm_nn : ∀ p : Fin b → Fin (n + 1),
        (0 : ℚ) ≤ (Nat.factorial n : ℚ) *
          ∏ j, (Nat.choose b (j.val + 1) : ℚ) ^ (p j).val /
            (((j.val + 1 : ℕ) : ℚ) ^ (p j).val * (Nat.factorial (p j).val : ℚ)) := by
      intro p
      apply mul_nonneg (Nat.cast_nonneg _)
      apply Finset.prod_nonneg
      intro j _
      apply div_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
    have hsingle : (Nat.factorial n : ℚ) *
        ∏ j, (Nat.choose b (j.val + 1) : ℚ) ^ (m₀ j).val /
          (((j.val + 1 : ℕ) : ℚ) ^ (m₀ j).val * (Nat.factorial (m₀ j).val : ℚ)) ≤
        ∑ p ∈ (Finset.univ : Finset (Fin b → Fin (n+1))).filter (fun p =>
          (∑ j, (j.val + 1) * (p j).val) = n ∧ (∑ j, (p j).val) = n - r),
          (Nat.factorial n : ℚ) *
            ∏ j, (Nat.choose b (j.val + 1) : ℚ) ^ (p j).val /
              (((j.val + 1 : ℕ) : ℚ) ^ (p j).val * (Nat.factorial (p j).val : ℚ)) :=
      Finset.single_le_sum (fun p _ => hterm_nn p) hm₀_mem
    have hval_m₀ : (Nat.factorial n : ℚ) *
        ∏ j, (Nat.choose b (j.val + 1) : ℚ) ^ (m₀ j).val /
          (((j.val + 1 : ℕ) : ℚ) ^ (m₀ j).val * (Nat.factorial (m₀ j).val : ℚ)) =
        (Nat.factorial (27 * m) : ℚ) / (27 ^ m * (Nat.factorial m : ℚ)) := by
      let j₀ : Fin b := ⟨26, by omega⟩
      rw [Finset.prod_eq_single j₀]
      · simp only [m₀, j₀, ↓reduceIte, hb, hn_eq]
        norm_num
        ring
      · intro j _ hne
        have : j.val ≠ 26 := fun h => hne (Fin.ext h)
        simp [m₀, this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hq_spec : (w : ℚ) * ((Nat.factorial (27 * m) : ℚ) / (27 ^ m * (Nat.factorial m : ℚ))) ≤
        (Module.finrank k A : ℚ) := by
      calc (w : ℚ) * ((Nat.factorial (27 * m) : ℚ) / (27 ^ m * (Nat.factorial m : ℚ)))
          = (w : ℚ) * ((Nat.factorial n : ℚ) *
              ∏ j, (Nat.choose b (j.val + 1) : ℚ) ^ (m₀ j).val /
                (((j.val + 1 : ℕ) : ℚ) ^ (m₀ j).val * (Nat.factorial (m₀ j).val : ℚ))) := by
            rw [hval_m₀]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg _)
        _ ≤ (Module.finrank k A : ℚ) := hmain
    dsimp; have hreal := (Rat.cast_le (K := ℝ)).mpr hq_spec; simpa using hreal
  · intro C hC
    refine ⟨Nat.ceil (27 * C ^ 27) + 1, ?_⟩
    intro m hm
    have hm_pos : 1 ≤ m := by omega
    have hm_gt : 27 * C ^ 27 < (m : ℝ) := by
      have h1 : 27 * C ^ 27 ≤ (Nat.ceil (27 * C ^ 27) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (27 * C ^ 27) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : Nat.ceil (27 * C ^ 27) < m)
      exact lt_of_le_of_lt h1 h2
    have hfac_lb : m ^ (26 * m) * Nat.factorial m ≤ Nat.factorial (27 * m) := by
      have hstep : ∀ t : ℕ, m ^ t * Nat.factorial m ≤ Nat.factorial (m + t) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [show m + (t + 1) = (m + t) + 1 by omega, Nat.factorial_succ, pow_succ]
          calc m ^ t * m * Nat.factorial m
              = m * (m ^ t * Nat.factorial m) := by ring
            _ ≤ (m + t + 1) * Nat.factorial (m + t) := Nat.mul_le_mul (by omega) ih
      have := hstep (26 * m)
      rwa [show m + 26 * m = 27 * m by omega] at this
    have hspec_lb : ((m : ℝ) ^ 26 / 27) ^ m ≤
        (Nat.factorial (27 * m) : ℝ) / (27 ^ m * (Nat.factorial m : ℝ)) := by
      have hden_pos : (0 : ℝ) < 27 ^ m * (Nat.factorial m : ℝ) :=
        mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos m))
      rw [div_pow, div_le_div_iff₀ (by positivity) hden_pos]
      have hfac_r : (m : ℝ) ^ (26 * m) * (Nat.factorial m : ℝ) ≤ (Nat.factorial (27 * m) : ℝ) := by
        exact_mod_cast hfac_lb
      rw [← pow_mul]
      calc (m : ℝ) ^ (26 * m) * (27 ^ m * (Nat.factorial m : ℝ))
          = ((m : ℝ) ^ (26 * m) * (Nat.factorial m : ℝ)) * 27 ^ m := by ring
        _ ≤ (Nat.factorial (27 * m) : ℝ) * 27 ^ m :=
            mul_le_mul_of_nonneg_right hfac_r (by positivity)
    have hbase_lt : C ^ 27 < (m : ℝ) ^ 26 / 27 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hm_le_pow : (m : ℝ) ≤ (m : ℝ) ^ 26 := by
        simpa using pow_le_pow_right₀ hm1 (by norm_num : 1 ≤ 26)
      linarith
    calc C ^ (27 * m) = (C ^ 27) ^ m := by rw [pow_mul]
      _ < ((m : ℝ) ^ 26 / 27) ^ m :=
          pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)
      _ ≤ (Nat.factorial (27 * m) : ℝ) / (27 ^ m * (Nat.factorial m : ℝ)) := hspec_lb
