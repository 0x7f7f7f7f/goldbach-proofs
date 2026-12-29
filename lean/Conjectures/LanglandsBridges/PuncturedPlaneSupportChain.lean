import Mathlib

namespace PunctureSeat

theorem chain : (by
  classical
  exact
    ∀ (E X : Type) [Field E] [CharZero E] [TopologicalSpace X] [T1Space X]
      (r : ℕ) (z : X) (u a b : ℕ → X → ℕ) (D : ℕ → Set X),
      let V := fun n => Fin n → E
      let S := fun i => closure {x : X | 0 < u i x}
      (∀ A : Set X, ∃ L : Finset (Set X), (⋃ Y ∈ L, Y) = closure A ∧
        ∀ Y ∈ L, IsClosed Y ∧ IsIrreducible Y ∧ (Y ∩ A).Nonempty) →
      ∀ (atZero : ∀ i x, V (u i x) →ₗ[E] V (a i x))
        (punct : ∀ i x, V (u i x) →ₗ[E] V (b i x)),
        (∀ i : ℕ, (i < r → IsClosed (D i) ∧ S i ⊆ D i ∧
          ∀ x : X, Function.Injective (atZero i x) ∧ Function.Injective (punct i x))) →
        (∀ i : ℕ, (i < r → ∀ x ∈ D i, (x ∉ closure (S (i+1) \ D i) →
          ∀ v : V (u i x), ∃ y w, v = y + w ∧ atZero i x y = 0 ∧ punct i x w = 0))) →
        ∀ M : Set X, IsClosed M → S r ⊆ M →
        (0 < u 0 z →
          (∃ C : Fin (r+1) → Set X, StrictMono C ∧
            ∀ i, IsClosed (C i) ∧ IsIrreducible (C i) ∧ z ∈ C i ∧ C i ⊆ M))) := by
  classical
  intro E X _ _ _ _ r z u a b D V S cover atZero punct hh hs M _ hm hz
  have support (i : ℕ) (hi : i < r) : S i ⊆ closure (S (i+1) \ D i) := by
    apply closure_minimal _ isClosed_closure
    intro x hu
    change 0 < u i x at hu
    by_contra hn
    have hx : x ∈ S i := subset_closure (s := {t : X | 0 < u i t}) hu
    obtain ⟨y,w,he,hy,hw⟩ := hs i hi x ((hh i hi).2.1 hx) hn (fun _ => (1:E))
    obtain ⟨hy',hw'⟩ := (hh i hi).2.2 x
    have yy : y = 0 := hy' (hy.trans (map_zero _).symm)
    have ww : w = 0 := hw' (hw.trans (map_zero _).symm)
    rw [yy, ww, add_zero] at he
    exact one_ne_zero (congrFun he (⟨0,hu⟩ : Fin (u i x)))
  let Q (i : ℕ) := {Y : Set X // i ≤ r → IsClosed Y ∧ IsIrreducible Y ∧ z ∈ Y ∧ Y ⊆ S i}
  have step (i : ℕ) (c : Q i) : ∃ t : Q (i+1), i < r → c.val < t.val := by
    by_cases hi : i < r
    · obtain ⟨_,hir,hz',hsub⟩ := c.property hi.le
      obtain ⟨L,hL,hdesc⟩ := cover (S (i+1) \ D i)
      have hcov : ⋃₀ (↑L : Set (Set X)) = closure (S (i+1) \ D i) := by
        rw [Set.sUnion_eq_biUnion]
        exact hL
      have hm' : c.val ⊆ ⋃₀ (↑L : Set (Set X)) := by
        rw [hcov]
        exact hsub.trans (support i hi)
      obtain ⟨Y,hy,hyc⟩ := isIrreducible_iff_sUnion_isClosed.mp hir L
        (fun Y hY => (hdesc Y hY).1) hm'
      obtain ⟨hclosed, hri, ⟨x,hxy,_,hxd⟩⟩ := hdesc Y hy
      have hyS : Y ⊆ S (i+1) := by
        have hs1 : Y ⊆ ⋃₀ (↑L : Set (Set X)) := fun _ hx => Set.mem_sUnion.mpr ⟨Y,hy,hx⟩
        rw [hcov] at hs1
        exact hs1.trans (closure_minimal Set.sdiff_subset isClosed_closure)
      refine ⟨⟨Y, fun _ => ⟨hclosed,hri,hyc hz',hyS⟩⟩, fun _ => ?_⟩
      exact lt_of_le_not_ge hyc (fun hback => hxd ((hh i hi).2.1 (hsub (hback hxy))))
    · exact ⟨⟨∅, fun h => (hi h).elim⟩, fun h => (hi h).elim⟩
  choose nxt hnxt using step
  have zmem : z ∈ S 0 := subset_closure (s := {t : X | 0 < u 0 t}) hz
  let init : Q 0 := ⟨{z}, fun _ =>
    ⟨isClosed_singleton,isIrreducible_singleton,rfl,Set.singleton_subset_iff.mpr zmem⟩⟩
  let seq : ∀ i : ℕ, Q i := fun i => Nat.rec (motive := Q) init nxt i
  let C : Fin (r+1) → Set X := fun i => (seq i.val).val
  have sm : StrictMono C := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact hnxt i.val (seq i.val) i.isLt
  refine ⟨C,sm,?_⟩
  intro i
  obtain ⟨hcl,hir,hzc,_⟩ := (seq i.val).property (Nat.le_of_lt_succ i.isLt)
  have hlast : C (Fin.last r) ⊆ S r := ((seq r).property le_rfl).2.2.2
  exact ⟨hcl,hir,hzc,(sm.monotone (Fin.le_last i)).trans (hlast.trans hm)⟩

end PunctureSeat

namespace PunctureSeat

theorem meet {X : Type} [TopologicalSpace X] [T1Space X] {z : X} {M : Set X}
    (C : Fin 2 → Set X) (h : StrictMono C)
    (hC : ∀ i, IsClosed (C i) ∧ IsIrreducible (C i) ∧ z ∈ C i ∧ C i ⊆ M) :
    ∀ (Y : Type) [TopologicalSpace Y] (f : X → Y) (L B : Set Y),
      Continuous f → Function.Injective f → IsClosed L → f '' M ⊆ L →
      (∀ A : Set Y, (IsClosed A → A ⊆ L → Disjoint A B → A.Finite)) →
      (connectedComponentIn L (f z) ∩ B).Nonempty := by
  intro Y _ f L B hf hi hL hm hfin
  obtain ⟨_,hir,hz,hsub⟩ := hC 1
  have hcl : closure (f '' C 1) ⊆ L := closure_minimal ((Set.image_mono hsub).trans hm) hL
  have hconn := (hir.isConnected.isPreconnected.image f hf.continuousOn).closure
  have hin : closure (f '' C 1) ⊆ connectedComponentIn L (f z) :=
    hconn.subset_connectedComponentIn (subset_closure ⟨z, hz, rfl⟩) hcl
  by_contra hn
  have hd : Disjoint (closure (f '' C 1)) B :=
    Set.disjoint_left.mpr (fun _ hx hb => hn ⟨_, hin hx, hb⟩)
  have hfi : (f '' C 1).Finite :=
    (hfin _ isClosed_closure hcl hd).subset subset_closure
  have hc : (C 1).Finite := hfi.of_finite_image hi.injOn
  have hcov : C 1 ⊆ C 0 ∪ (C 1 \ C 0) := by
    intro x hx
    by_cases he : x ∈ C 0
    · exact Or.inl he
    · exact Or.inr ⟨hx, he⟩
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp hir.isPreirreducible
    (C 0) (C 1 \ C 0) (hC 0).1 hc.sdiff.isClosed hcov with he | he
  · exact (h (show (0 : Fin 2) < 1 by decide)).not_ge he
  · exact (he hz).2 (hC 0).2.2.1

end PunctureSeat

namespace PunctureSeat

theorem pairs (d : ℕ) : Fintype.card {p : Fin d × Fin d // p.1 < p.2} = Nat.choose d 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
  calc
    _ = ∑ j : Fin d, j.val := by
      refine Finset.sum_congr rfl ?_
      intro j _
      change (∑ i : Fin d, if i.val < j.val then 1 else 0) = j.val
      rw [← Finset.card_filter, Fin.card_filter_val_lt, min_eq_right j.isLt.le]
    _ = ∑ i ∈ Finset.range d, i := Fin.sum_univ_eq_sum_range (fun i => i) d
    _ = _ := by rw [Finset.sum_range_id, Nat.choose_two_right]

end PunctureSeat

namespace PunctureSeat

abbrev IncPair (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

def coeff (E : Type) [Field E] {d : ℕ} (p : IncPair d) (v : Fin d × Fin d) : E :=
  (if p.val = v then 1 else 0) - (if p.val = v.swap then 1 else 0)

theorem flip (E : Type) [Field E] {d : ℕ} (p : IncPair d) (v : Fin d × Fin d) :
    coeff E p v.swap = -coeff E p v := by
  simp only [coeff, Prod.swap_swap, neg_sub]

theorem onInc (E : Type) [Field E] {d : ℕ} (p v : IncPair d) :
    coeff E p v.val = if p = v then 1 else 0 := by
  have h : p.val ≠ v.val.swap := by
    intro he
    have hp := p.property
    rw [he] at hp
    exact not_lt_of_gt v.property hp
  simp only [coeff, ite_eq_right h, sub_zero, Subtype.val_inj]

theorem dim (E : Type) [Field E] [CharZero E] (r t d : ℕ)
    (hp : Fintype.card (IncPair d) = d.choose 2) :
    let J := Fin r → Fin d × Fin d
    let H := Fin t → J → E
    let A := Submodule.span E {x : H | ∀ i (w : J) j,
      x i (Function.update w j (w j).swap) = -x i w}
    Module.finrank E ↥A = t * (d.choose 2)^r := by
  classical
  intro J H A
  have alt (x : H) (hx : x ∈ A) (i : Fin t) (w : J) (j : Fin r) :
      x i (Function.update w j (w j).swap) = -x i w := by
    induction hx using Submodule.span_induction with
    | mem v hv => exact hv i w j
    | zero => exact (neg_zero : -(0 : E) = 0).symm
    | add v u _ _ hv hu =>
      change v i _ + u i _ = -(v i w + u i w)
      rw [hv, hu, neg_add]
    | smul c v _ hv =>
      change c • v i _ = -(c • v i w)
      rw [hv, smul_neg]
  let D := Fin r → IncPair d
  let rep := fun z : D => fun j => (z j).val
  let ev : ↥A →ₗ[E] (Fin t → D → E) :=
    { toFun := fun x i z => x.val i (rep z)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    funext i
    have hzero (s : Finset (Fin r)) (w : J)
        (hs : ∀ j ∉ s, (w j).1 < (w j).2) : x.val i w = 0 := by
      induction s using Finset.induction_on generalizing w with
      | empty =>
        let z : D := fun j => ⟨w j, hs j (Finset.notMem_empty _)⟩
        exact congrFun (congrFun hx i) z
      | @insert j s _ ih =>
        have hxj : x.val i (Function.update w j (w j).swap) = -x.val i w :=
          alt x.val x.property i w j
        rcases lt_trichotomy (w j).1 (w j).2 with h | h | h
        · apply ih w
          intro k hk
          by_cases he : k = j
          · exact he.symm ▸ h
          · exact hs k (by simp [he, hk])
        · have heq : (w j).swap = w j := Prod.ext h.symm h
          rw [heq, Function.update_eq_self] at hxj
          have hz : (2 : E) * x.val i w = 0 := by
            rw [two_mul]
            exact eq_neg_iff_add_eq_zero.mp hxj
          exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
        · have hz : x.val i (Function.update w j (w j).swap) = 0 := by
            apply ih
            intro k hk
            by_cases he : k = j
            · subst k
              simpa using h
            · rw [Function.update_of_ne he]
              exact hs k (by simp [he,hk])
          exact neg_eq_zero.mp (hxj.symm.trans hz)
    funext w
    exact hzero Finset.univ w (by simp)
  have hs : Function.Surjective ev := by
    intro y
    let x : H := fun i w => ∑ z : D, y i z * ∏ j, coeff E (z j) (w j)
    have hx : x ∈ A := by
      apply Submodule.subset_span
      intro i w j
      dsimp only [x]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun k => coeff E (z k) (w k)) (Finset.mem_univ j)]
      have he : (∏ k ∈ Finset.univ.erase j,
          coeff E (z k) (Function.update w j (w j).swap k)) =
          ∏ k ∈ Finset.univ.erase j, coeff E (z k) (w k) := by
        apply Finset.prod_congr rfl
        intro k hk
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      rw [he, Function.update_self, flip, neg_mul, mul_neg]
    refine ⟨⟨x, hx⟩, ?_⟩
    funext i z
    change (∑ u : D, y i u * ∏ j, coeff E (u j) (z j).val) = y i z
    rw [Finset.sum_eq_single z]
    · simp [onInc]
    · intro u _ hu
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [onInc, ite_eq_right hj]), mul_zero]
    · simp
  rw [(LinearEquiv.ofBijective ev ⟨hi,hs⟩).finrank_eq]
  simp [Module.finrank_pi_fintype, D, hp]

end PunctureSeat

theorem Conjectures.LanglandsBridges.PuncturedPlaneSupportChain : (by
  classical
  exact
    ∀ (E X : Type) [Field E] [CharZero E] [TopologicalSpace X] [T1Space X]
      (r : ℕ) (z : X) (u a b : ℕ → X → ℕ) (D : ℕ → Set X),
      let V := fun n => Fin n → E
      let S := fun i => closure {x : X | 0 < u i x}
      (∀ A : Set X, ∃ L : Finset (Set X), (⋃ Y ∈ L, Y) = closure A ∧
        ∀ Y ∈ L, IsClosed Y ∧ IsIrreducible Y ∧ (Y ∩ A).Nonempty) →
      ∀ (atZero : ∀ i x, V (u i x) →ₗ[E] V (a i x))
        (punct : ∀ i x, V (u i x) →ₗ[E] V (b i x)),
        (∀ i : ℕ, (i < r → IsClosed (D i) ∧ S i ⊆ D i ∧
          ∀ x : X, Function.Injective (atZero i x) ∧ Function.Injective (punct i x))) →
        (∀ i : ℕ, (i < r → ∀ x ∈ D i, (x ∉ closure (S (i+1) \ D i) →
          ∀ v : V (u i x), ∃ y w, v = y + w ∧ atZero i x y = 0 ∧ punct i x w = 0))) →
        ∀ M : Set X, IsClosed M → S r ⊆ M →
        (0 < u 0 z →
          (∃ C : Fin (r+1) → Set X, StrictMono C ∧
            ∀ i, IsClosed (C i) ∧ IsIrreducible (C i) ∧ z ∈ C i ∧ C i ⊆ M) ∧
          (r = 1 →
            ∀ (Y : Type) [TopologicalSpace Y] (f : X → Y) (L B : Set Y),
              Continuous f → Function.Injective f → IsClosed L → f '' M ⊆ L →
              (∀ A : Set Y, (IsClosed A → A ⊆ L → Disjoint A B → A.Finite)) →
              (connectedComponentIn L (f z) ∩ B).Nonempty)) ∧
        ∀ (t d m n : ℕ),
          let J := Fin r → Fin d × Fin d
          let H := Fin t → J → E
          let A := Submodule.span E {x : H | ∀ i (w : J) j,
            x i (Function.update w j (w j).swap) = -x i w}
          ∀ (star : ↥A →ₗ[E] V m) (bd : ↥A →ₗ[E] V n),
            Function.Injective star → Function.Injective bd →
            Module.finrank E ↥A = t * (Nat.choose d 2)^r ∧
            t * (Nat.choose d 2)^r ≤ m ∧ t * (Nat.choose d 2)^r ≤ n ∧
            (d = 27 → t * 351^r ≤ m ∧ t * 351^r ≤ n)) := by
  classical
  intro E X _ _ _ _ r z u a b D V S hcov atZero punct hD hsep M hM hSM
  constructor
  · intro hz
    obtain ⟨C,hC,hc⟩ := PunctureSeat.chain E X r z u a b D hcov atZero punct hD hsep M hM hSM hz
    refine ⟨⟨C,hC,hc⟩, ?_⟩
    intro h1
    subst r
    exact PunctureSeat.meet C hC hc
  · intro t d m n J H A star bd hs hb
    have hd : Module.finrank E ↥A = t * (d.choose 2)^r :=
      PunctureSeat.dim E r t d (PunctureSeat.pairs d)
    have hm : t * (d.choose 2)^r ≤ m := by
      rw [← hd]
      simpa [V] using LinearMap.finrank_le_finrank_of_injective hs
    have hn : t * (d.choose 2)^r ≤ n := by
      rw [← hd]
      simpa [V] using LinearMap.finrank_le_finrank_of_injective hb
    refine ⟨hd,hm,hn,?_⟩
    intro h27
    rw [h27, show Nat.choose 27 2 = 351 by decide] at hm hn
    exact ⟨hm,hn⟩
